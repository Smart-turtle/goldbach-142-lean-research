# Goldbach 142 · 18 态图灵机

**阶段成果，原题仍开放。** 第 142 题要求同一台 18 态、二符号图灵机在指定输入上实现全部行为。这里给出两个局部构造和一组必要条件。这项工作没有证明哥德巴赫猜想，也没有获得整题验收。

[单文件 Lean 证明](stage/Cores142.lean) · [中文研究报告](stage/README.md) · [出口清单](stage/exits.csv) · [仍需检查的 150 项](stage/pending150.csv) · [来源与署名](SOURCES.md)

## 已经证明了什么

| 要求 | 甲表 A | 乙表 B |
|---|---|---|
| 从指定空带到 (2,2) | 成立 | 自循环 |
| 两个素数输入时到 (p+q,2) | 成立 | 本证书未主张 |
| 至少一个合数时到 (p−1,q+1) | 有反例 | 成立 |
| 首数为 1 时输出并停机 | 成立 | 成立 |

两台机器用的是不同指令表。要解决[原题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)，还要在一张表上同时证明全部性质。题号为主台的 `L-goldbach-tm-goldbach18-behavior-challenge`。

- `TwoWitnesses.separate` 给出两张表和各自的缺口。`TwoWitnesses.fullFamily` 排除了四组参数、每组 73 种合数出口填法。
- `SmallTM.necessaryExit` 和 `SmallTM.exitCounts` 只固定 22 条试除指令。在原编号、入口 14 下，四组参数的 73 个出口分别排除 27、28、26、26 种。其中 19 种四组通用，其余 13 个指令位置可以同时任意改写。
- `SmallTM.countedExclusion` 给出的 292 个不相交集合共有 180,015,117,275,700,993,231,097,852 张带编号的指令表。这个数字按指令表计数，保留状态重命名可能造成的算法等价。

## 快速复核

用一条命令复核原始文件的 SHA-256、两组证据、筛选结果和 150 个候选的来源。

```sh
python verify.py
```

已有 Lean 和 Mathlib 缓存时，执行 `python verify.py --lean` 还会重新编译主文件并检查 21 项公理报告。

使用 Python 3.10 或更高版本即可重放有限证据，脚本只依赖标准库。请在仓库根目录执行。

```sh
python stage/Replay142.py
python stage/CheckMasks142.py
python stage/Screen142.py --compare
```

形式证明使用 Lean 4.36.0，Mathlib 版本由本仓库锁定。安装 elan 后，在仓库根目录下载依赖和缓存，然后运行以下命令。

```sh
lake exe cache get
lake env lean -j4 --trust=0 -M9000 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true stage/Cores142.lean
```

[内核日志](stage/core-kernel.log)记录了隔离运行的结果及 21 项声明所依赖的公理。主证明只导入 Mathlib。`stage/Family142.lean` 是原始 292 项版本，内容已包含在加强版中。历史文件应单独核查，部分依赖上游项目。

## 接手研究

[最后一批搜索的复现和接手指南](last_search/README.md)提供 5,808 张局部表、28 个测试窗口、四轮触限编号与可编译的单表搜索代码。[过程记录](research/README.md)保留各条尝试路线的研究笔记、实验表格和复核脚本。

请先看 [22 条固定指令的位置与 19 种共同排除的出口](stage/README.md#进一步缩小可选出口)。`exits.csv` 中 0 表示这个判据没有排除该项。最后 150 项是在有限搜索中用完节点预算的局部表，含有待填指令。没有找到候选不能证明候选不存在。

完整的 98 个阶段文件收录在 [stage/](stage/)，对应[文件校验清单](stage/SHA256SUMS.txt)和[历史证明索引](stage/archive/index.csv)。[交流记录](stage/exchange.json)是打包时的三条公开摘要。文档中的“未上传”指完整证明尚未提交官方判题。

## English summary

This is a partial research record for task 142 on the Goldbach desk. The challenge asks for **one** 18-state binary Turing machine satisfying all specified behaviors. The two examples cover different requirements. The Lean file proves their properties and excludes a restricted family at a specified entry state. The original existence question remains open. Run the commands above at the repository root. The [handoff guide](last_search/README.md) includes a bounded search and stable IDs for the 150 unfinished cases. A screening result of `unknown` requires further work.
