# R2.H1 单文件证明

`proofs/oeis-a401163.R2.H1.lean` 的入口为 `OMA.solution : OMA.R_oeis_a401163_R2.H1`。对每个有合法第一步的素数，证明给出一条正长度路径，终点是素数，或者是至少五个 3 组成的纯串。它只导入 R2 的官方模块。历史证明中的战术宏已展开为明确的 Lean 引理应用。

## 核验

2026-12-03 在独立目录运行官方 `tools/check.sh`，退出码为 0。完整结果保存在 `check-verdict.json`。目标类型由检查器以根命名空间再次校验。`OMA.solution` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

| 项 | 值 |
| --- | --- |
| 证明文件 SHA-256 | `2bb92da73bedb951b78c17192232c2ddc4f85c5881699530b1109b1fc01ca5dc` |
| R2 源文件 SHA-256 | `93f7879b46d6f350e1c86abf7d45218e20e926df5f3e2dfb7450ba80931411f1` |
| 检查工具仓库提交 | `993325e50c682765c0c2ca08c920dfc8b4052065` |
| formal-conjectures 提交 | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

核验目录使用本题原始陈述和已归档的 R2 原文。R2 当时在工作区是未跟踪文件。此次核验属于本地单步证明检查，平台收录和外部提交状态需分别确认。

在有对应 R2 与本题陈述的题库检出中，将证明置于上述相对路径，运行以下命令：

```sh
tools/oma.sh check oeis-a401163.R2.H1
```

在完整 Ubuntu 研究树中，`python3 normalization/official-step/assemble.py` 会从历史模块重新生成同一证明文件。
