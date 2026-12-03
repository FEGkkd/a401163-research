# Prime chains with unbounded runs of threes

Let F_b(t)=10^b t+R_b, with R_0=0. For a positive integer t, F_b(t) is its decimal word followed by b threes. Below, every positive arrow uses the original legal-split relation. Endpoints of different arrows are primes. As usual, if an intermediate state along a path is prime, stopping at the first such state already gives a valid success for that starting prime.

**Theorem (paper).** For every chain length m≥1 and threshold K, there exist a prime p and integers K≤b_0<...<b_m, with all successive gaps at least K, such that every F_{b_i}(p) is prime and

    F_{b_0}(p) →⁺ F_{b_1}(p) →⁺ ... →⁺ F_{b_m}(p).

There are unboundedly many choices of p. The initial state in this display has a prime prefix in addition to its long pure suffix. This distinction is essential for R2.H3.

### Prime existence

Apply Maynard's Theorem 3.4 with epsilon=1/4, y=x, and the requirement of m+2 prime values. It gives a fixed number r of forms. For large x set

    u = 7 floor( log_10(log x)/(14r) ),
    L_i(t) = F_{iu}(t),   0 ≤ i < r.

The slopes are at most sqrt(log x), the intercepts lie in [0,x], and x^{7/12+1/4}≤y. These are distinct nonproportional integer affine forms. They are simultaneously admissible. In a prime field of characteristic different from 3 take t=−1/3, using the identity

    3 F_b(t)+1 = 10^b (3t+1).

Every value is then −1/3, including in characteristics 2 and 5. In characteristic 3, use t=1 and F_b(1)=1 modulo 3. This also proves the individual primitivity condition. Maynard supplies ≫_m x/(log x)^r integers t in [x,2x] with at least m+2 prime values. The implied constant and r may depend on m. [James Maynard, Dense clusters of primes in subsets, Theorem 3.4](https://arxiv.org/pdf/1405.2593)

Choose indices i<j_0<...<j_m for prime hits, set p=L_i(t), and put b_v=(j_v−i)u. Nested concatenation gives L_{j_v}(t)=F_{b_v}(p). The b_v and all their gaps are positive multiples of seven, each at least u; u tends to infinity with x. For fixed m they are of order log log p, since x≤p≪x sqrt(log x).

We may simultaneously insist that p belongs to the good set in Reachable-prefixes.md. For each index i, the values p=L_i(t) are in at most a constant number of decimal decades, all at scale ≤O(x sqrt(log x)) and ≥x/10. The map t↦L_i(t) is injective. For A>r+2 the total number of t with an exceptional prime value anywhere in the family is o(x/(log x)^r), after summing over the fixed r indices.

### Original legal paths

If p is prime it can be kept as a single legal segment. For n≥3, perform the context-preserving moves 333→3337 followed by the certified absorption of the last 7 into ten threes. This takes p || R_n to p || R_{n+7}. Iterate to bridge each difference b_{v+1}−b_v. Every bridge has positive length. FrozenCursor.lean proves these paths for all p,n and all positive multiples of seven; PrimeForms.lean connects the iterated polynomial with the decimal definition and verifies its composition and local admissibility.

This gives, in particular, for unbounded k, primes p,q for which p || R_k has a positive legal path to q, with p || R_k itself prime if desired. The result also gives infinitely many eligible starting primes satisfying the original existential conclusion. The general analytic prime-cluster theorem has not been formalized in this project.

### What is missing for a pure source

For good p with h=floor(log_10 p), we can produce p || R_B from R_{h+4} for every B≥600h. The prime endpoints above use b=O_m(log h). Writing p || R_B as F_b(p) || R_{B−b} exposes the prime as a prefix. Removing the remaining threes would shorten the whole state. Having many nested hits in the same Maynard family does not remove this discrepancy: the greatest exponent in that family is O_m(log h).

Every affine parametrization satisfying L_j=F_b(L_i) has leading coefficients a_j=10^b a_i. The polylogarithmic slope hypothesis in Theorem 3.4 accordingly bounds b by O(log log x). Reversing the written concatenation would change which words the legal paths produce.

A concrete sufficient improvement is to give enough primes p in this family a reachable p || R_j with 5≤j≤b_0−30 and an unbounded pure source length. The conductor with p held fixed would then reach the whole prime F_{b_0}(p). It would suffice to cover all but O_A(Y/(log Y)^A) primes at each decimal scale for arbitrary A, with a tail o(log log p) there and source lengths tending to infinity. The present first-sorted-factor construction cannot meet that scale. This criterion selects one useful route, and no necessity for it is claimed.
