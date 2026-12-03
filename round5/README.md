# A401163 第五轮研究交接

**第六轮更正。** 下文 Next-family.md 提议的 d=18 仍进不了 h/8 窗口。补全十进制底数分解后可得 j≥10+13L/33。替代参数和证明见第六轮 Cyclotomic-correction.md。

目标 R2.H3 要求无界多个纯 3 起始长度，各有正长度合法路径到达一个整体素数。本轮交付局部定理和可复核证书。H3 和原始 main 仍未解决。

- **Cyclotomic-suffixes.md** 给出新的无限族。对每个固定 A≥1，无穷多个不同的 p≡1 (mod 10^A) 出现在从 R_11 出发的可达状态 R_j||p 的最右端。从 R_12 出发，还可以得到任意指定长度的 5 串，右端固定为同一个 T∈{13,713}，左边为纯 3。此构造若保留 p，则 j≥11+digits(p)/4。
- **Terminal-factors.md** 证明另一族的计数下界。在无界多个二进区间 [Y,2Y) 内，至少 cY^0.765912…/log Y 个不同的素数，可以共同作为任意 J≥C log Y 时 R_J||p 的末端。精确指数为 log₁₀₀₀₀₀₀₀₀(1340594)。这些素数是否也满足上一条的指定位数同余未知。
- **Prime-windows.md** 导出只需整个数为素数的窗口，量化旧字典覆盖法的限制。**Next-family.md** 给出一个具体替代序列，将五次分圆机制强制的左前缀下界由 h/4 换到 h/10。要接入 h/8 窗口仍须证明足够大的素因子、控制吸收代价并命中整个素数。
- **CycleMacros.lean、CycleArithmetic.lean、WordPadding.lean、TailCost.lean** 分别验证四条有上下文的路径、拼接与互素公式、双端补 3 和尾部指数估计。**Cycle.json、cycle-cert.py、make-macros.py** 允许独立重放 52 条不同边，并从证书生成路径模块。**find-template.py** 在前轮词典索引中查找互补模板。整族存在性和解析计数现为纸面证明。
- 在原 Ubuntu 工作树可运行 `bash round5/reproduce.sh`。独立路径证书只需 `python3 cycle-cert.py` 和同目录的 Cycle.json。运行记录、官方原题检查及平台回执见 **Verification.txt**。完整证明没有提交。平台已保存四条研究笔记并释放租约。
