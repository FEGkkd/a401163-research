- [Final research report](FINAL-RESEARCH-REPORT.md) indexes all 22 rounds.
- [Reproduction and submission status](final/VERIFICATION-AND-STATUS.md) links the checked single-file proofs and their records.

# A401163 研究档案

**2026-12-03 结构定理更新。** R2.H1 已通过平台原版检查器的本地核验。Lean 已证明 H3 足以推出原题，并给出纯 3 起点一至三步可达终点的计数上界。[证明、回执与逆向研究](normalization/README.md)

这里按轮次保存截至 2026-12-03 的十九轮研究。A401163 的原始 Lean 定理与纯 3 起点命题 H3 仍未证明或反驳。各轮的辅助引理、有限实验和纸面论证可分别查阅。原题的官方检查仍会在待证骨架的 `sorry` 处拒绝。

最近一轮证明，在指定真实高段和结尾后，可保留 60% 的真实低位块并在自由中段补成素数。将中间约 39.8% 也限制在可达字典内时，固定正素数质量仍待证。[第十九轮证明与障碍](round19/README.md) · [验证记录与平台回执](round19/Verification.md)

| 轮次 | 研究记录 | 归档 |
| ---: | --- | --- |
| 1 | [初始定义、单步增长、搜索与 R1 归约](README-results.md) | [快照](A401163-results.zip) |
| 2 | [认证数字字典、路径证书与模分布](round2/Review.md) | [快照](A401163-round2-results.zip) |
| 3 | [R2 归约与纯 3 起点命题 H3](round3/README.md) | [快照](A401163-round3-results.zip) |
| 4 | [素数前缀、左拼接与可达性障碍](round4/README.md) | [快照](A401163-round4-results.zip) |
| 5 | [分圆构造、尾因子与代价](round5/README.md) | [快照](A401163-round5-results.zip) |
| 6 | [双结尾可达族、带符号计数与前轮更正](round6/README.md) | [快照](A401163-round6-results.zip) |
| 7 | [可选前缀 3 与素因子边界](round7/README.md) | [快照](A401163-round7-results.zip) |
| 8 | [越过首个因子边界](round8/README.md) | [快照](A401163-round8-results.zip) |
| 9 | [最大素因子与缓冲前缀](round9/README.md) | [快照](A401163-round9-results.zip) |
| 10 | [真实尾串的素数计数](round10/README.md) | [快照](A401163-round10-results.zip) |
| 11 | [真因子超额](round11/README.md) | [快照](A401163-round11-results.zip) |
| 12 | [相邻两列](round12/README.md) | [快照](A401163-round12-results.zip) |
| 13 | [长间距合数配对](round13/README.md) | [快照](A401163-round13-results.zip) |
| 14 | [同类型配对预算](round14/README.md) | [快照](A401163-round14-results.zip) |
| 15 | [大间距与余商](round15/README.md) | [快照](A401163-round15-results.zip) |
| 16 | [因子区间与莫比乌斯符号](round16/README.md) | [快照](A401163-round16-results.zip) |
| 17 | [条件三次和与真实字串](round17/README.md) | [快照](A401163-round17-results.zip) |
| 18 | [真实端点的素数谱与 56% 底段](round18/README.md) | [快照](A401163-round18-results.zip) |
| 19 | [高段抵消、平方和检验与 60% 底段](round19/README.md) | [快照](A401163-round19-results.zip) |

首轮工作文件在根目录，其余沿用 Ubuntu 的 `round2/` 至 `round19/` 布局。`desktop-variants/` 保存同路径的不同桌面版本。每轮一条归档提交，发布索引另占一条。研究发生时间见原记录；提交时间是本次归档时间。

[归档范围与差异](ARCHIVE-SCOPE.md) · [原始材料与署名](SOURCES.md) · [全部文件 SHA-256](SHA256SUMS)

在已有 Lean 工具链的原 Ubuntu 目录可运行每轮的 `reproduce.sh`。核对下载内容可在分支根目录运行 `sha256sum -c SHA256SUMS`。
