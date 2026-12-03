# 验证记录

2026-12-03 在原 Ubuntu 工作区完成。研究分支保留分模块证明，同时提供符合平台单文件格式的 `R2.H1`。

| 检查 | 结果 |
| --- | --- |
| 从源代码重建，再单独导入 `CheckedNormalization` | `python3 normalization/reproduce.py` 退出 0。新建对象目录，使用原工程锁定的 Lean 4.33.1 与 Mathlib。实际目标和十项传递公理列表见 [独立导入记录](clean-audit.txt)。 |
| 官方格式的 `R2.H1` | 平台原版 `tools/check.sh` 在隔离副本、原始题目陈述和逐字节相同的 R2 前置归约上返回 `accepted`。检查器核对 `OMA.solution : OMA.R_oeis_a401163_R2.H1` 及其传递公理。单文件 SHA-256 为 `2bb92da73bedb951b78c17192232c2ddc4f85c5881699530b1109b1fc01ca5dc`。[单文件](official-step/proofs/oeis-a401163.R2.H1.lean) · [官方检查回执](official-step/check-verdict.json) |
| R2 归约与原始猜想 | `tools/oma.sh check oeis-a401163.R2` 接受原归约。`tools/oma.sh check oeis-a401163` 退出 1，理由是原始待证骨架中已有的占位符。H3 仍未解决。[归约输出](reduction-official.log) · [原题输出](official.log) |
| 一至三步计数 | `three_step_endpoint_count` 直接作用于原始 `Step` 的终点有限集，内核给出上界 (60(36/5)^L)。第四轮素数计数与此上界的渐近比较保留为纸面论证。[Lean 计数](H3InverseCount.lean) · [数学论证](H3Inverse-results.md) |
| 研究记录 | 平台已接收关于形式化和逆向结论的笔记，编号 1081909、1081918。[第一份回执](note-receipt.log) · [第二份回执](inverse-receipt.log) |

同系列模型的独立审阅核对了原题正步数的量词、素数片段原样保留的分支、长尾下降和末端冻结的假设，并另用精确算术复核了全部 26 个短例外和模 6561 的常数。完整证明的信任依据见官方回执和内核导入记录。没有重跑初始素数范围实验。

核对上游 `main` 的提交 `2ffd6533beae76a78aff3fd1f639e14a638ab2cb` 时，原始陈述已合入，R2 前置归约尚未合入。按平台规则，H1 的单文件证明先保存在研究分支，待该归约合入后才提交子命题。[平台规则](https://lefttosolve.com/join.txt)

[归约提交、平台租约与 GitHub 回执](Publication.md)
