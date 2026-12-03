# A wider prime target and the size of the old multiplier search

R_a denotes a decimal run of a threes. The local word to be written from a pure seed may be composite. Both ends of a legal path can be padded by independently chosen numbers of literal threes. WordPadding.lean proves that a local positive path R_s →⁺ v gives the original path R_{l+s+r} →⁺ R_l || v || R_r, interpreting a length-zero side as empty. A positive local step is performed unchanged, with each supplemental digit 3 frozen as a prime segment. In particular, if v=R_j || w || R_k and the whole integer R_a || w || R_b is prime with a≥j and b≥k, the resulting source length is s+(a−j)+(b−k). An unbounded surplus suffices, even with a fixed local s.

### Many whole primes with a linear left buffer and a small right buffer

Fix 0<σ<5/7 and a constant C>0. Let H tend to infinity, V=10^{H−1}, a=floor(σH), and 1≤b≤C log H. Among all V≤w<2V, the number for which R_a || w || R_b is prime is asymptotic to

    (5/2) V / ((1+σ) log V).

No primality or terminal-digit hypothesis is placed on w. With b=0, the same statement holds with the factor 5/2 replaced by 1.

For b≥1 these numbers occupy one reduced residue class, R_b modulo M=10^b, in an interval of length U=MV starting at Z=M(R_a10^H+V)+R_b. Here log Z~(1+σ)log V and U≥Z^{7/12+ε} for some fixed ε>0. The short-interval prime number theorem gives π(Z+U)−π(Z)~U/log Z. The short-interval Bombieri–Vinogradov estimate in Maynard's (6.28), based on Timofeev, bounds the discrepancy for this single class by O_A(U/(log Z)^A), as M is only polynomial in H. Use its parameter small enough that its level exponent is positive and the length condition holds. Choose A>C log 10+3 to make the discrepancy o(V/log Z), uniformly in b. Now φ(M)=2M/5, proving the formula. The possible endpoint prime changes the count by at most one. For b=0 just use the short-interval prime number theorem. [Maynard, equation (6.28)](https://arxiv.org/pdf/1405.2593) [Timofeev](https://doi.org/10.1070/IM1988v030n02ABEH001013)

For example one may set a=floor(H/2), b=1. The whole prime then ends in 3, but w can end with any decimal digit. It suffices for unbounded H to write even one of the successful words from a pure seed, allowing left and right costs below the specified buffers and an unbounded source after padding. Missing o(V/log V) central words would be a sufficient covering estimate. The rightmost-prime theorem in Terminal-factors.md alone gives no such coverage.

### What single-factor extraction can cover

Set α=log_{10^8}(1340594). Suppose a terminal prime p∈[Y,2Y) was a literal prime divisor of an earlier segment n=R_s || d_1 ... d_k, with d_i in the old eight-digit dictionary D, and the intended endpoint is R_a || p with a≤γ·digits(p). Since every Step increases the entire integer, n≤O_γ(Y^{1+γ}). The number of candidate segment words up to a bound Z is O((1+log Z)^2 Z^α): sum over the O((1+log Z)^2) choices of the two lengths, each producing at most |D|^k=O(Z^α) words. Each n has O(log Z) prime factors, and for γ<1 it contains at most one prime ≥Y for large Y. At γ=1/8 this method covers at most

    O((1+log Y)^2 Y^{9α/8}),    9α/8=0.86165… .

It therefore cannot cover all but logarithmically few exceptions among ordinary primes of that size. It can still hit some members of a thin prime family.

Concentrating on repeated leading threes in the prime p does not by itself fix this argument. Take p=R_s 10^H+t with V≤t<2V, V=10^{H−1}, and s=O(H) fixed at the given scale. Allow another a≤γH threes on the left. Then n=mp≤R_a || p forces m=O(V^γ). For fixed m the candidate n occupy an interval of length mV. In any interval of length T≥1 below Z, the number of old dictionary words R_v || D^k is O((1+log Z)^2 (1+T)^α). To see this, fix v,k. If k≤ceil(log_Q T) the assertion follows by counting all letters, with Q=10^8. Otherwise the higher blocks fall in at most two radix cells of width Q^{ceil(log_Q T)}. Each has at most |D|^{ceil(log_Q T)} endings. Summing over m gives at most

    O((1+log V)^2 V^{α+(1+α)γ})

different free tails t. At γ=1/8 this exponent is below one. The bound rules out a near-complete covering argument at that scale, including on the long-prefix slice. It is an upper bound, not a disjointness theorem. The broader one-form prime target above is logically different and allows γ=1/2; the counting argument no longer provides a power-saving obstruction there.
