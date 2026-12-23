"""Replay data and bounded search for the last 5,808 partial 18-state tables.

With no library argument this only checks data lineage. Build search.c locally
and pass your own shared library for a bounded search. No network access.
"""
import argparse
import csv
import ctypes as ct
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
I = ct.c_int
U = ct.c_ulonglong


def require(ok, what):
    if not ok:
        raise ValueError(what)


def read_rows(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        lines = csv.reader(f)
        next(lines)
        return [tuple(map(int, row)) for row in lines]


def load():
    tables = read_rows(ROOT / "inputs.csv")
    tests = read_rows(ROOT / "tests.csv")
    rounds = json.loads((ROOT / "rounds.json").read_text(encoding="utf-8"))
    require(len(tables) == 5808 and len(tests) == 28 and len(rounds) == 4, "dataset size")
    for i, row in enumerate(tables):
        require(len(row) == 41 and row[0] == i and 0 <= row[4] <= 10, "table header")
        require(all(-2 <= v < 72 for v in row[5:]), "instruction range")
    for p, q, h, s, y, u, limit, width, v, w in tests:
        require(2 <= p and 2 <= q and 1 <= width <= 31, "window width")
        require(0 <= h < width and 0 <= y < width, "head position")
        require(0 <= s < 18 and 0 <= u < 18 and 1 <= limit <= 1024, "state or limit")
        require(0 <= v < 1 << width and 0 <= w < 1 << width, "tape bits")
    ids = list(range(len(tables)))
    for i, record in enumerate(rounds):
        require(record["round"] == i + 1 and record["hits"] == 0, "round number or hits")
        require(record["cap"] == [36000, 520000, 5500000, 34000000][i], "node cap")
        new_ids = record["capped_ids"]
        require(len(ids) == record["inputs"] and len(new_ids) == [4333, 2184, 816, 150][i], "count")
        require(new_ids == sorted(set(new_ids)) and set(new_ids) <= set(ids), "source indices")
        ids = new_ids
    pending = read_rows(ROOT.parent / "stage" / "pending150.csv")
    require([tables[i] for i in ids] == pending, "pending tables differ from input records")
    return tables, tests, rounds


class Test(ct.Structure):
    _fields_ = [(n, I) for n in ("x", "t", "y", "u", "limit", "width", "init", "end")]


def searcher(library, tests, cap):
    require(ct.sizeof(I) == 4 and ct.sizeof(U) == 8 and ct.sizeof(Test) == 32, "ABI")
    require(1 <= cap < 1 << 63, "node limit")
    chip = ct.CDLL(str(library.resolve(strict=True))).chip
    chip.argtypes = [ct.POINTER(I), ct.POINTER(Test), ct.POINTER(I), U, ct.POINTER(I), ct.POINTER(U)]
    chip.restype = I
    goals = (Test * len(tests))(*(Test(*r[2:]) for r in tests))

    def one(row):
        cells = (I * 36)(*row[5:])
        config = (I * 11)(18, len(tests), row[4], 1421, 8, (1 << 18) - 1, 0, 1, 0, 1, 0)
        out, stats = (I * (36 * 8))(), (U * 32)()
        n = chip(cells, goals, config, cap, out, stats)
        require(0 <= n <= 8 and stats[0] in (0, 1, 2), "native search returned an error")
        matches = [out[36 * j:36 * (j + 1)] for j in range(n)]
        return dict(row=row[0], nodes=stats[1], capped=stats[0] == 1,
                    match_limit=stats[0] == 2, matches=matches)

    return one


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, help="path to a locally compiled search library")
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--round", type=int, choices=range(1, 5))
    kind.add_argument("--row", type=int, help="zero-based ID in inputs.csv")
    parser.add_argument("--cap", type=int, help="per-row node cap for --row")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    tables, tests, rounds = load()
    if args.round is None and args.row is None:
        if args.library or args.cap is not None:
            parser.error("choose --round or --row for a search")
        print("5808 -> 4333 -> 2184 -> 816 -> 150, all 150 source rows match")
        return
    if not args.library or not 1 <= args.workers <= 64:
        parser.error("provide --library and from 1 to 64 workers")
    if args.row is not None:
        if not 0 <= args.row < len(tables):
            parser.error("row ID out of range")
        cap = args.cap if args.cap is not None else 36000
        print(json.dumps(searcher(args.library, tests, cap)(tables[args.row])))
        return
    if args.cap is not None:
        parser.error("--cap only applies to --row")
    r = rounds[args.round - 1]
    ids = rounds[args.round - 2]["capped_ids"] if args.round > 1 else range(len(tables))
    run = searcher(args.library, tests, r["cap"])
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = list(pool.map(run, (tables[i] for i in ids)))
    capped = [x["row"] for x in results if x["capped"]]
    nodes = sum(x["nodes"] for x in results)
    hits = sum(len(x["matches"]) for x in results)
    print(json.dumps(dict(inputs=len(results), hits=hits, capped=len(capped), nodes=nodes)))
    require(capped == r["capped_ids"] and nodes == r["nodes"] and hits == r["hits"],
            "does not reproduce saved round")


if __name__ == "__main__":
    main()
