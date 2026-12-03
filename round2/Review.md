# A401163 · 第二轮核查记录

## 上一轮的结论

复核了原始 Step 和 main、三个假设的 Lean 定义、归约中的路径拼接，以及 Growth、Branch、Tail、Alphabet 的证明。Ubuntu 上重新编译上述文件并再次运行归约官方检查。严格增长、1193 的分叉实例以及原三字母嵌入的公理审计均仅有 propext、Classical.choice、Quot.sound。归约的检查对象是条件命题。原始 main 的证明文件仍为平台骨架。

对 H1 的纸面证明复核了三个容易出错的边界。模 27 的前缀位置按十进制长度归一化，两个相同余数确实给出完整素数块组成的 27 的倍数。零串后恰好只余单个 1 的情形单独处理。末素因子不能由单个 1 构成，也不能以 0 开始，故必须跨过整个末端零串；其余因子的乘积受剩余前缀位数约束。这里未发现缺口。H1 整体仍是纸面证明。检查了旧程序的缓存、合法拆分规则、搜索截断和逆向分组；没有重跑旧的初始素数区间搜索。

## 本轮的独立核查

有限证书的生成器使用最小素因子表，另一个 Python 程序从切分掩码恢复各段，用试除法检查所有父子边。数学论证只用这些边证明集合包含关系。达到素数的局部片段可以继续改写，因为冻结的外部上下文也是状态的一部分；若整个整数先到素数，则原题已经满足。在 3337333 中间的 7 可以单独保留，两个 333 可以独立操作。单凭子串出现次数无法作此推断。Amplification.lean 在既有的 Alphabet 库上验证了从一个 333 生成三个不交的 333 位置。

一个限制因子数下降的明确例子是 72,394,649 = 1,297 × 55,817。整段改写得到 129,755,817 = 3³ × 1,103 × 4,357。Ω 从 2 增到 5。因此 P₃ 筛结果不能直接接上一个按 Ω 下降的归纳。

## 文献适用范围

- Maynard 的十进制缺一位数字定理适用于排除一个十进制数字。大进制定理 1.2 对任意形状的禁集要求至多 Q^(23/80) 个禁字；其 Q^(57/80) 允许字母数界另要求允许集是端点区间，并要求进制充分大。本轮字母表有孔洞、所有字母均为奇数，且缺少大多数数字。熵 0.7659 单独不能套用该定理。固定前后缀也需要单独处理。[Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/1604.01041)
- Bourgain 的预指定位定理针对小于 2ⁿ 的数，允许在适当的局部相容条件下指定少于 cn 个二进制位，c 是定理提供的充分小常数。八位十进制块的集合约束尚未转化为满足该定理的二进制位条件。[Bourgain, Prescribing the binary digits of the primes II](https://arxiv.org/abs/1307.0398)
- 自动序列素数定理适用于十进制正规上包集的指示函数。通过对任意前缀都能找到与 m 互素的后继，才得到定理要求比较的对数密度为正。原始可达集合是否正规未知。见 Regular-traps.md。[Adamczewski–Drmota–Müllner, Theorem 1.4](https://arxiv.org/pdf/2009.14773)
- 大筛与一维加权筛确实可以用于新的数字块集合。Distribution.md 单列了间距、系数平方和、小分母、余项权重、筛维数、次数门槛和平方因子移除条件。Friedlander–Iwaniec 的素数渐近筛还要求超出可除性余项的双线性信息；这里未获得相应估计。[Montgomery–Vaughan](https://doi.org/10.1112/S0025579300004708) · [Greaves 筛的具体表述](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf) · [Friedlander–Iwaniec](https://arxiv.org/abs/math/9811186)
- Home prime 只采取整段分解这一条确定性路线。A401163 允许同时选择其他拆分；整段轨道尚未终止，对原始存在量词不能构成反例。[OEIS A056938](https://oeis.org/A056938) · [OEIS A401163](https://oeis.org/A401163)

## 复现

在 Ubuntu 的 /home/ubuntu/math/a401163 目录编译 round2/expand.cpp，运行生成器后，以 /usr/bin/python3 round2/verify.py 回放证书。证书使用九字节小端记录（两个 uint32 和一个掩码）。单个路径可沿父节点回溯。Lean 部分使用上一轮项目的精确 Statement、Reduction 与 Alphabet 模块，核验日志随成果包保存。checked-reduction.patch 只涉及 reductions/oeis-a401163.R1.lean。
