# 研究来源与核验范围

Smart-turtle 整理并发布本研究，使用 GPT-6 和 Codex 辅助形式化、检验与搜索。仓库内的阶段证明在本地运行 Lean 内核检查。这里只发布部分数学结果，没有官方整题裁决。

## 使用的研究和代码

- [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1db1ffc620063ccab41db6fd0bfdd37a07f5f555) 的固定版本提供研究背景和 Lean 环境。
- Alkaid910 的 [TmShiftedTrialCore](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1db1ffc620063ccab41db6fd0bfdd37a07f5f555/lean/Conjectures/Goldbach/TmShiftedTrialCore) 提供七个基础模块。单文件版本按依赖顺序合入 Base、Steps、Round、Descent、Entry、Realize、Tape，删除项目内部导入，调整了 Lean 4.36.0 中已弃用的写法和少量化简步骤。保留原始注释与上游 [Apache 2.0 许可文本](LICENSE-Goldbach.txt)。[源文件校验表](upstream-sha256.txt)按整合前的字节计算。
- 递减试除借鉴 skayla2007 和 cyanseek 的[第 9250 号讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)。相关研究包括[第 10349 号提案](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10349)及 skayla2007 的[第 13168 号提案](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/13168)。乙表采用后者的 S5 回写思路。上述提案属于各自的原作者。
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 与 Lean 工具链由 Lake 管理。本仓库不包含任何预编译的 Mathlib 模块。

## 怎样引用

请标注 Smart-turtle、仓库名、使用的版本或提交号，并在使用上述基础模块或研究思路时保留原作者署名。结论以 Lean 声明的量词、状态编号和假设为准。
