# 从最后 150 项继续

这是一次有限窗口下的回写程序搜索。所有记录使用最初 5,808 个输入中的行号，从 0 开始。完整命题还要求覆盖任意合法输入及指定的空带启动。本目录只检验 28 个局部窗口。

## 找到候选

```sh
python last_search/replay.py
```

该命令核对四轮触限清单的包含关系，并将最终 150 项逐一与 [pending150.csv](../stage/pending150.csv) 的整行数据比对。仅运行这一步不会重算搜索树。

- [inputs.csv](inputs.csv) 收录最初的 5,808 张局部表。首列是稳定编号，其后四列是搜索元数据。前三列保留源记录标签，第四列 `meta_3` 是该行的填表深度预算。最后 36 列按 `2 × 状态号 + 读入位` 编号。
- **−2 是待填位置，−1 是停机。** 其余值为 `4 × 后继状态 + 2 × 是否右移 + 写入位`。不要将未填指令和停机混用。
- [tests.csv](tests.csv) 给出每对输入对应的局部起点和要求到达的终点。窗口最左格的位权为 1，读头坐标从 0 开始。每个测试有独立的宽度与步数限制。
- [rounds.json](rounds.json) 的 `capped_ids` 列出每轮达到上限的原始行号。各轮结果是嵌套子集，不能把四个输入数相加。
- [search.c](search.c) 保留实际局部搜索的单表计算过程，移除了原批处理入口，并为 Windows 与 Unix 区分导出声明。[replay.py](replay.py) 提供跨平台数据校验及调用接口。C 函数只应配合这里校验过的输入和参数使用。

| 轮次 | 每项节点预算 | 输入 | 命中 | 触限 |
|---|---:|---:|---:|---:|
| 1 | 36,000 | 5,808 | 0 | 4,333 |
| 2 | 520,000 | 4,333 | 0 | 2,184 |
| 3 | 5,500,000 | 2,184 | 0 | 816 |
| 4 | 34,000,000 | 816 | 0 | 150 |

## 可选的本地复算

使用本地编译的库。以下示例在仓库根目录执行。Linux 上使用 GCC 或 Clang，可用下列命令构建。

```sh
cc -O3 -std=c11 -fPIC -shared last_search/search.c -o search.so
python last_search/replay.py --library ./search.so --row 497 --cap 36000
python last_search/replay.py --library ./search.so --round 1 --workers 8
```

使用带有 LLD 的 Clang 时，Windows 命令为

```powershell
clang -std=c11 -O3 -shared -fuse-ld=lld last_search/search.c -o search.dll
python last_search/replay.py --library ./search.dll --row 497 --cap 36000
python last_search/replay.py --library ./search.dll --round 1 --workers 8
```

在本次发布复核中，首轮重算得到 170,710,761 次节点访问，4,333 个触限编号与存档完全相同。第 497 行在预算 36,000 下输出 `nodes=36001` 和 `capped=true`，因为检查上限前会将访问计数加 1。第 2 至 4 轮保留原实测结果，发布复核只检查了它们的来源与编号映射。

## 接手的两种方式

1. 在 [pending150.csv](../stage/pending150.csv) 选择一行，沿用 `--row` 并将 `--cap` 设为大于 34,000,000 的整数。每次从所选局部表重新搜索，文件没有保存递归调用栈。无需重跑其余 5,807 个输入。
2. 若要修改窗口条件或搜索次序，请保留原输入和一份结果，另行记录新参数。每次重放历史轮次会比对命中数、节点总数和整份触限名单。不同条件下的结果应分开解释。

`matches` 只表示在这些局部测试下存在匹配。候选可能仍含未读取的待填位置。若找到匹配，请从真实数对入口和空带重新验证，最后另行证明全部量词。搜索上限、局部窗口和剪枝都不能替代 Lean 证明。
