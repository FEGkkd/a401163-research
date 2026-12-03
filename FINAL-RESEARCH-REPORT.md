# A401163 最终研究报告

数学基线 b413f77376fe08b67284a4723376b16bb69aace8。截至 2026-12-03（Asia/Shanghai），**A401163 仍然开放。R2.H1、R2.H2 已有 Lean 形式化证明。R2 剩余的开放子命题是 H3。**

标记 **[内核]** 表示所指具体声明经过 Lean 检验，**[纸面]** 表示数学论证，**[有限]** 表示有限计算或证书，**[条件]** 表示仍依赖所列假设的结论，**[开放]** 表示尚未证明。形式化完成与平台合并是独立状态。

## 原题与两套归约

[官方陈述](OMAStatements/S_oeis_a401163.lean) 把整数的规范十进制数字分成连续非空段。每段禁止前导零及数值 1，至少一段是合数。素数段保留，合数段以含重数、按非降序排列的素因子拼接替换。按原段序拼接产生一步。OMA.S_oeis_a401163.main 的精确类型是

~~~lean
∀ p : ℕ, p.Prime → (∃ m, Step p m) →
  ∃ q : ℕ, q.Prime ∧ Relation.TransGen Step p q
~~~

每个有合法第一步的素数只需存在一条正步数路径。原始问题见 Li Jingtao 的 *Prime Reincarnation*，§7 Conjecture 1。[OEIS](https://oeis.org/A401163) · [Zenodo 原文](https://doi.org/10.5281/zenodo.23393923)

**R1 [内核／条件]。** H1 给出正步数到整体素数或活动 \(333\)。H2 在素数词上下文中保留该活动位置，插入任意由 3737、7117、7711 组成的非空词。H3 要求在满足末端单位条件的每组前、后文中至少有一个插入词使全数为素数。该统一素数命题仍开放，归约接合经 Lean 检查。[R1](Reduction.lean) · [认证字典](Alphabet.lean)

**R2 [内核／条件]。** 写 \(R_n=\operatorname{val}(\mathrm{List.replicate}\ n\ 3)\)。H1 将每个可启动素数送到素数或 \(R_n,\ n\ge5\)。H2 断言 \(R_n\to^+R_m\) 只要 \(5\le n\) 且 \(n+30\le m\)。**H3 [开放]** 断言 \(\forall N\,\exists k,q,\ N\le k\land q\text{ 素}\land R_k\to^+q\)。在 H1 的纯串分支，取 H3 的下界为 \(n+30\)，由 H2 到达 H3 见证中的同一个 \(R_k\)，再接其路径。[R2 投稿文件](final/official/reductions/oeis-a401163.R2.lean)

- **H1 [内核]。** 依次使用连续素数块模 27、长零尾例外无法在连续全分解中持续、活动 \(333\) 扩成八个前置 3，以及十进制片段的逐项吸收。扩充使用宽 2916、模 \(3^8\) 的位移乘数为 1 且取值为 4838 的认证块。短尾例外共 26 项，由内核核验。吸收用位数下降处理异常末端。[模块](normalization/CheckedNormalization.lean) · [独立 H1](final/official/proofs/oeis-a401163.R2.H1.lean)
- **H2 [内核]。** 从五个 3 可重复增加 6 或 7 位，同时冻结右边的素数块。差值 30 至 35 均为 \(6a+7b\)，再反复加 6。证明保留真正发生改写的正步数约束。[模块](round3/Conductor.lean) · [独立 H2](final/official/proofs/oeis-a401163.R2.H2.lean)

## 22 轮研究索引

| 轮次 | 成果、证据类别与局限 |
| --- | --- |
| 1 | **[内核]** Step 严格增大且位数不减。活动 \(333\) 可插入三种四位块，构成 R1 的字母表。**[有限]** 初始路径与较大字典证书。[记录](README-results.md) |
| 2 | **[纸面]** 固定模数的余类覆盖和首因子指定。**[有限]** 扩展块与局部陷阱。避开任意有限组素因子不足以推出素性。[记录](round2/Distribution.md) · [陷阱](round2/Regular-traps.md) |
| 3 | **[内核]** R2 的接合、有限吸收与 H2 起始。H1 的纸面方向在第 20 轮完成形式化。[记录](round3/README.md) |
| 4 | **[内核]** 冻结前后缀及填充。**[纸面]** Maynard 的整素数链与可达前缀尾界。两族的指数范围无已证交点。[记录](round4/README.md) · [左链](round4/Left-prime-chains.md) |
| 5 | **[内核／有限]** 局部循环证书。**[纸面]** 大末端素数的 \(10^A\) 同余选择。参数窗口采用第 6 轮修正。[记录](round5/README.md) |
| 6 | **[纸面]** 同源可达差 2 的粗糙殆素数对和任意固定长的等差数列。Type I 已控制，H3 失败迫使 \(T_k/N_k\to-5\)。傅里叶证书限制直接取绝对值。[记录](round6/README.md) |
| 7 | **[纸面]** 从同一纯源到 \(n,3n\)，再整分解出 \(v,3\Vert v\)。相同整除统计可和余因子 1 处零质量并存。[记录](round7/README.md) |
| 8 | **[纸面／内核]** 跨首因子边界的局部切分和前缀合并。最大素因子仍需满足未证的素性和位数匹配。[记录](round8/README.md) |
| 9 | **[纸面／条件]** 真实行 \(7L_a\) 可达，同一行相距至少 40 的两次素数命中足以收尾。实际候选可达且粗糙，但只知殆素性。[记录](round9/README.md) |
| 10 | **[纸面]** 行中候选的一、二阶矩，素数均值 \(\kappa G-D+o(1)\)，以及大真因子的相关性缺口。[记录](round10/README.md) |
| 11 | **[纸面]** 删除小余因子及因子过多部分时，超额 \(D\) 的变化为 \(o(1)\)。剩余大余因子仍无足够消减。[记录](round11/README.md) |
| 12 | **[纸面]** 控制相邻列双半素数和窄窗口，给出保留局部统计的改权模型。原问题仍要求同一真实均匀测度。[记录](round12/README.md) |
| 13 | **[纸面／内核]** 全类型配对判据、同类及混合预算、共享因子和小标签处理。大标签余商的同时素性仍未控制。[记录](round13/README.md) |
| 14 | **[纸面]** 双余商筛扩至 \(de\le X^{0.38}\)，更大区域得到带权平均估计。标签的重复计数改变分母，仍未达到原预算。[记录](round14/README.md) |
| 15 | **[纸面]** 宏观列距上两个同类预算可各严格扣减 \(cG^2\)。筛空分支仍有 \(G^2\) 量级，获不到全类型不等式的符号。[记录](round15/README.md) |
| 16 | **[纸面／条件]** 将真实可达族的 Type II 因子窗口拆开，确定 \(-5\) 基准以及需要固定正盈余的窗口。[记录](round16/README.md) |
| 17 | **[纸面／有限]** 稀疏乘积、边缘窗口、立方矩和校准证书。去掉不可贡献的项后仍缺带符号控制。[记录](round17/README.md) |
| 18 | **[纸面／有限]** 真因子、低段纤维和匹配余类分解。允许中段自由填充时的素数存在性，与完全可达的填充集合尚未接合。[记录](round18/README.md) |
| 19 | **[纸面／条件]** 光滑模数估计把低段范围扩大到 60%。仍需高段、结尾和同一真实补全集合上的 \(K\le I-\varepsilon\)，并在无穷多个长度成立。[记录](round19/README.md) |
| 20 | **[内核]** 完整 H1，接好 H1、H2 与原题。认证逆向分组、纯串一步前驱和三步终点计数。**[纸面]** 据此排除短步普遍命中。[记录](normalization/README.md) |
| 21 | **[内核]** 末尾暴露、内部切口、101 原子、GuardedFamily 可复制机制。**[纸面]** 任意指定有限长度的整体素数轨迹，其第一项尚未从纯源获得。[记录](interior/README.md) |
| 22 | **[内核]** 101 跨边界分解。**[纸面]** 将同一解析素数子词接到无界真实纯源并转移缓冲，证明仍有线性历史位数约束，另构造无条件短缓冲不可达族。[记录](scale/README.md) |

## 可直接复用的结构定理

- **[内核]** 逆向分组是原始 Step 的充要刻画。终点按非空、组内非降的素数组解析，至少一组有两个素数，分别取每组乘积再拼接即为前驱。故纯 \(R_k\) 的一步前驱恰为 \(3^{e_i}\) 的拼接，其中 \(e_i\ge1,\ \sum e_i=k\)，某个 \(e_i\ge2\)。三步内至多 \(L\) 位的不同终点不超过 \(60(36/5)^L\)。[逆向](normalization/FactorGroups.lean) · [纯串](normalization/H3PureInverse.lean) · [计数](normalization/H3InverseCount.lean)
- **[有限／纸面]** 八位字典大小为 1,340,594，指数为 \(\log(1340594)/(8\log10)\)。三种四位块的两差最大公因数为 2，固定模数与 10 互素时位权可逆，增加独立位置最终覆盖全部余类。更强的筛和傅里叶估计各受具体模数范围限制。[分布](round4/Uniform-prefixes.md) · [傅里叶障碍](round6/Fourier-obstruction.md)
- **[内核]** 可见的素数词后缀能从任意 \(R_n,\ n\ge5\) 暴露在全部充分长的纯前缀后。切口可以落在此前的因子内部。取 \(q=101\)，具有 \(R_6\to^+W=R_b\Vert101\Vert3\) 的可复位单元。它可以在合法素数上下文中复制，也可跨因子的内部切口工作。[暴露](interior/SuffixLift.lean) · [认证原子](interior/GuardedFamily.lean) · [复制](interior/InteriorCells.lean)
- **[内核／纸面]** \(1013333=79\cdot101\cdot127\) 给出跨越 \(P\) 与 \(W\) 接缝的一步，后续合法路径把右缓冲转移到 \(P\) 的最后一个 101 之前。无界纯源的构造里，内词 \(V\) 作为最小因子输出时已产生至少 \(3M+2|V|\) 位，终点仍须有 \(D|W|\ge |V|-3T\)。右拼接的 Maynard 定理 3.4 只覆盖 \(D|W|=O(\log|P|)\)。调整缓冲位置不改变历史宽度。[认证一步](scale/Boundary101.lean) · [完整论证](scale/README.md)
- **[纸面]** 存在有任意多个真素数前缀的素数 \(p\)，从任何纯源到 \(p\Vert S\) 都须有 \(|S|\ge |p|\)。让每个真素数前缀后面都是 0。总宽小于 \(2|p|\) 时，逆向的首组被迫为单一素数块，每个前驱保留以 30 开头的 \(p\)。这排除了仅以真素数前缀数量保证短缓冲的办法。[证明](scale/README.md)

## H3 尚缺的步骤

**[开放]** 对每个 \(N\) 需要同一见证 \(R_k\to^+q\)，同时 \(k\ge N\) 且整个 \(q\) 为素数。三类路线的具体缺口分别是数字尾的带符号因子和、同一真实尾串上两次素数命中的配对预算、真实纯源与解析命中的指数尺度。无界最小素因子、无界素数子词、可达殆素数以及普通整素数都没有完成这步。也未构造无素数的正向封闭集。详见第 6、9–19、21–22 轮。

## 复现

1. 在归档根目录运行 git fsck --full 和 sha256sum -c SHA256SUMS。依赖精确版本和投稿结账见 [版本与状态](final/VERIFICATION-AND-STATUS.md)。
2. 指定锁定版 OMA_FC，运行 python3 normalization/reproduce.py，从空的 Lean 对象目录重建。用 [内部切口复验](interior/Verification.md) 验证后续模块，再检查 [Boundary101](scale/Boundary101.lean)。
3. 用官方 checkout 和锁定依赖，按路径放置 R2，运行 tools/oma.sh check oeis-a401163.R2。H1、H2 本地检查使用隔离 checkout 中字节相同的 R2。待其真实合并后更新上游，再分别运行 tools/oma.sh check oeis-a401163.R2.H1 和 tools/oma.sh check oeis-a401163.R2.H2。
4. [第三轮证书](round3/verify.py)、[第五轮循环](round5/cycle-cert.py)、[第六轮复验](round6/verify.py) 可单独运行。每轮的 Verification.md 和保存输出记录采样量、参数和具体检查。复验无需重新扫描初始素数范围。

## 参考文献

1. OEIS, A401163。[条目](https://oeis.org/A401163)
2. Li Jingtao, *Prime Reincarnation*, §7 Conjecture 1。[原文](https://doi.org/10.5281/zenodo.23393923)
3. Left to Solve, A401163 精确陈述、核验规则和投稿协议。[题目](https://lefttosolve.com/p/oeis-a401163) · [协议](https://lefttosolve.com/join.txt)
4. James Maynard, *Dense clusters of primes in subsets*, Theorems 3.1–3.4 and (6.28)。[原文](https://arxiv.org/abs/1405.2593)
5. N. M. Timofeev, *Distribution in the mean of arithmetic functions in short intervals in progressions*。[原文](https://m.math-net.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=1297&wshow=paper)
6. Greg Martin, *Uniform bounds for the least almost-prime primitive root*, §3。[原文](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf)
7. 各轮对线性筛、零点密度、光滑模数、限制数字和短区间分布的具体文献及适用范围保留在原研究笔记和 [逐文件引文索引](final/REFERENCES.tsv)。

## 正式投稿结账

- **本地官方检查通过** [R2](final/official/checks/R2.json)、[R2.H1](final/official/checks/H1.json)、[R2.H2](final/official/checks/H2.json)。历史 [R1 回执](reduction-verdict.json) 亦通过。
- **本次新 PR** 无。R2 在官方工具的本地待发送批次中，GitHub 分支发布失败，单文件补丁已归档。
- **已合并** 原始陈述。上游快照中 R1、R2 与原题证明均未合并。
- **等待** [#184059](https://github.com/lefttosolve2/open-math-agents/pull/184059) 是他人的 R1 批次。R2 待完成分支发布。R2.H1、R2.H2 等待 R2 合入后再投。
- **笔记** 最终英文研究笔记 **1102812** 已被平台接受。[全文](final/FINAL-NOTE.txt)
- **完整公开归档** [FEGkkd/a401163-research](https://github.com/FEGkkd/a401163-research)。
- **数学状态** A401163 尚未解决，R2.H1、H2 形式化完成，H3 仍开放。

具体上游快照、投稿工具结果和历史 PR 见 [投稿结账](final/CLOSING-RECEIPTS.md)。
