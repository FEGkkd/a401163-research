# 核验与提交状态

在 Ubuntu 原工作区 `/home/ubuntu/math/a401163/interior` 使用项目固定的 Lean 4.33.1。七个新模块均导入原项目的 Step，复用已有的分组、纯段增长与吸收证明。

| 检查 | 结果 |
| --- | --- |
| 空对象目录，从源代码构建 | 31 个模块（含本轮的 7 个新模块）编译通过。构建时也核验了具体的 101 证书。该次运行启动时独立导入清单有 18 项。[完整日志](rebuild.log) |
| 独立导入复验 | 从空对象目录重建本轮 7 个模块，复用上一轮已核验的依赖对象。把 101 证书也列入清单后，全部 19 个名字与传递公理检查通过，只使用 `propext`、`Classical.choice`、`Quot.sound`。[核验日志](checked.log) |
| 官方原题检查 | `tools/oma.sh check oeis-a401163` 退出 1。原始证明骨架仍有占位符，本轮未修改或提交原题证明。[官方输出](official.log) |
| 平台 | 笔记 1091062 已接收，本题租约以 `missing_lemma` 释放。[接收回执](note-receipt.json) · [释放回执](release.log) |

在研究分支根目录执行 `python3 interior/verify.py` 会从源码重建并检查最终版本的 19 项清单。若在原 Ubuntu 工作区复用旧对象，执行 `python3 interior/verify.py --prior-objects /home/ubuntu/math/a401163`。可通过 `OMA_FC` 和 `LEAN_BIN` 指定同版本的 formal-conjectures 与 Lean 工具链。

任意精度的末端素数使用第五轮的纸面定理。有关整素数簇的应用、带标记素数的反复传递、重数判据和较长零串的可选切口是纸面证明。Lean 核验涵盖尾串可见性与暴露的等价、原子障碍、单步整段转移、受保护块的内部切口与复制，以及这些结论的组合。H3 与原始 main 仍开放。
