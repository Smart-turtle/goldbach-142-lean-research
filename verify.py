"""Check the public snapshot and replay witnesses. Add --lean for Lean 4.36.0."""
import argparse
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STAGE = ROOT / "stage"


def check_archive():
    lines = (STAGE / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = (STAGE / name).resolve()
        if not path.is_relative_to(STAGE) or path in seen:
            raise ValueError("Invalid manifest path: " + name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("Snapshot file differs: " + name)
        seen.add(path)
    if len(seen) != 97:
        raise ValueError("Unexpected manifest length")
    print("Snapshot matches all 97 entries in SHA256SUMS.txt", flush=True)


def check_lean():
    cmd = ["lake", "env", "lean", "-j4", "--trust=0", "-M9000", "--tstack=131072",
           "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
           "stage/Cores142.lean"]
    print(" ".join(cmd), flush=True)
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE)
    text = result.stdout.decode("utf-8")
    print(text, end="")
    result.check_returncode()
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    wanted = {"TwoWitnesses.separate", "TwoWitnesses.fullFamily", "SmallTM.countedExclusion",
              "SmallTM.exitCounts", "SmallTM.necessaryExit"}
    if len(found) != 21 or not wanted.issubset({name for name, _ in found}):
        raise ValueError("Unexpected set of axiom reports")
    for name, axioms in found:
        if set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axiom dependency for " + name)
    print("Lean and all 21 axiom reports checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="requires Lake and Mathlib")
    options = parser.parse_args()
    check_archive()
    for args in [["stage/Replay142.py"], ["stage/CheckMasks142.py"],
                 ["stage/Screen142.py", "--compare"], ["last_search/replay.py"]]:
        subprocess.run([sys.executable, "-B", *args], check=True, cwd=ROOT)
    if options.lean:
        check_lean()


if __name__ == "__main__":
    main()
