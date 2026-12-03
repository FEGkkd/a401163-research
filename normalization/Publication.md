# 平台与 GitHub 交付状态

R2.H1 已通过平台原版检查器的本地核验。上游前置归约是 `reductions/oeis-a401163.R2.lean`。检查上游主分支和相关 PR #184059 时，前者已有原始陈述，后者包含 R1；两边都没有 R2。平台要求在前置归约合入后提交子命题，H1 单文件因此保存在此归档。

原版 `tools/oma.sh check oeis-a401163.R2` 接受了 R2，`tools/oma.sh submit oeis-a401163.R2` 将这一份归约加入批次，并按客户端流程释放本题租约。两份数学研究笔记已有回执。向上游创建 R2 的 PR 尚未完成。官方批次向 fork 推送时，GitHub 拒绝更新分支并返回 `fatal error in commit_refs_rules`；已核验只增加同一份 R2 文件的备用分支提交也收到同一错误。GitHub API 更新尝试返回服务器错误。网络重试使用了经 Git 核对的上游主分支对象；分支提交逐项验证只有这个文件，其 Git blob 是 `2b6314c614d1c6dcf4ad9f38cf90c357a9490d3d`。客户端保留了待发送批次。在 Ubuntu 中保留了本次操作的原始日志。研究分支的证明、复验程序和检查回执已经实际推送并从远端核验。

H3 和原始 main 仍然开放。[归约源码](../round3/R2.lean) · [H1 单文件及官方回执](official-step/README.md) · [平台协议](https://lefttosolve.com/join.txt)

