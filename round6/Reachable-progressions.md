# Simultaneous squarefree almost primes from growing pure sources

Write R_g for g decimal threes. Every arrow below has positive length in the original Step. The destinations of a progression may require different legal paths from the same source.

**Twin theorem (paper).** For every sufficiently large k, set X=10^(8k) and g=3+floor(sqrt(k)). Among the descendants of R_g are at least c X^alpha/(log X)^2 distinct pairs (u,u+2). Each member is squarefree, has no prime factor below X^.084, and has at most eleven prime factors. Here alpha=log_(10^8)(1340594). The same construction with any fixed g≥3 gives infinitely many pairs from that single source. No prime status of either member is assumed.

**Longer progressions.** For each fixed m≥2 there are integers d_m>0 and constants eta_m,c_m>0 such that, for each sufficiently large k, a single pure source whose length tends to infinity with k reaches every term of each of at least c_m X^alpha/(log X)^m progressions

    u, u+d_m, ..., u+(m−1)d_m.

All terms in each progression are pairwise coprime, squarefree and have least prime factor at least X^eta_m. They have boundedly many prime factors with a bound depending only on m. Every fixed R_n, n≥5, can also reach these same progressions for all sufficiently large k using the previous +6/+7 conductor. The difference d_m need not be small; the twin theorem achieves exactly d_2=2.

## Reachable digit forms

Let Q=10^8, D the 1,340,594 certified eight-digit blocks from round two, X=Q^k, N=|D|^k, and S a k-block concatenation from D. For the twin case emit enough sevens from the last cursor 333 of R_g for all k blocks and for a final 777. The old paths turn the first groups into S. The two alternatives 777 →⁺ 335511 and 777 →⁺ 335513, each with arbitrary prime-token surroundings, have been kernel checked in Twin.lean. Thus the full states are

    u     = 10^6 (val(R_g) X + S) + 335511,
    u + 2 = 10^6 (val(R_g) X + S) + 335513.

The first four steps of the two paths agree, after which one chooses a branch. Twin.json and verify.py record and replay the nine distinct edges. Holding g fixed or taking g=3+floor(sqrt(k)) does not affect residue discrepancy. In either case u and u+2 have size X^(1+o(1)) as k grows.

For general m, use Green–Tao to take a sufficiently long nonconstant progression of primes, all greater than m and than the old prefix-emitter threshold. This also follows by discarding enough leading terms in a longer progression. The last half is in an interval of ratio at most two, so it crosses at most one power of ten. Take an m-term consecutive subprogression p_i=p_0+i r in one decimal length h+1, using at least 4m terms at the start. Every prime q≤m divides r, since otherwise one of these m primes larger than m would be divisible by q. Fix b≥1 large enough for the round-four theorem R_(h+4) →⁺ p_i || R_b to hold for all i. The same b works for all k. [Green and Tao, Theorem 1.1](https://annals.math.princeton.edu/2008/167-2/p03)

Starting at R_(g+h+4), preserve the first g threes separately and replay the chosen emitter on the right. Freeze p_i and the b single threes, then write S immediately after R_g. The resulting arithmetic forms are

    L_i(S)=H(val(R_g)X+S)+a_i,
    H=10^(h+1+b),  a_i=10^b p_i+val(R_b),  d_m=10^b r.

This construction uses only the old paper prefix-emitter in the general case. The gap-two version follows directly from the finite certificates and does not use Green–Tao or the prime prefix-emitter.

## Joint sieve for the entire states

For each prime q let nu(q) count the residue classes of S making some L_i zero modulo q. At 2,5 there are no roots, since all a_i end in 1 or 3 in the twin case, and in 3 otherwise. If q does not divide 10 and divides d_m there is exactly one root. For q not dividing 10d_m the constants are distinct modulo q provided q≥m, and give m roots; any q<m divides d_m. In particular nu(q)<q, and all but finitely many primes have nu(q)=m. In the twin case use m=2 and d_2=2. For squarefree d composed of primes outside 2,5, the Chinese remainder theorem gives nu(d)=product nu(q)≤m^omega(d).

Here is the uniformity needed in the digit estimate. For every fixed weight K≥1, theta<alpha/2 and A>0, the round-two character argument gives, for moduli coprime to ten,

    sum_{d≤X^theta} mu²(d) K^omega(d) max_r |#{S congruent r mod d} − N/d|
      <<_(K,theta,A) N/(log X)^A.

The maximum may be taken before summation because the absolute-value bound on the Fourier characters discards all translation phases. To extend the weight, insert K^omega before the dyadic proof. Upon reducing a/d to denominator t, summing over its multiples contributes at most O_K((log X)^O(K) K^omega(t)/t), using the divisor series. The fixed K^omega(t) is O_epsilon(t^epsilon). For T≤X^(1/4) the resulting dyadic factor, apart from logarithms, is O(T^(1−2alpha+epsilon)); above that range it is O(T^(1+epsilon) X^(−alpha/2)). For log^B X≤T≤X^theta these bounds save arbitrary logarithms by choosing epsilon small and then B large. Below log^B X the digit contraction exp(−c k/(1+log T)) absorbs the fixed weights. The old fixed alphabet has difference gcd 2 and t is coprime to ten. This proves the displayed estimate from the original large-sieve calculation, for any translation, including g depending on k. Multiplying S by H permutes residues at the relevant moduli. Summing discrepancies over the nu(d) root classes, together with any further fixed exponential divisor weight required by the sieve, is therefore allowed.

Apply the lower Diamond–Halberstam–Richert sieve to the multiset of products of the L_i(S), mass N, densities nu(q)/q, level D_0=X^.36. Its dimension condition follows from Mertens' product and nu(q)=m outside a fixed finite set, with no local density equal to one. In particular the product below z of (1−nu(q)/q) is comparable to (log z)^(-m). All squarefree remainder terms have an arbitrary logarithmic saving by the preceding estimate; a fixed logarithmic reduction in the permitted level leaves the same strict exponent margins. For any fixed eta>0 with .36/eta>beta_m the lower sifting function is positive, giving >>_m N/(log X)^m strings whose product has no prime factor below z=X^eta. This application only needs distribution in residue classes; the product's own magnitude does not restrict this combinatorial sifting step. The dimension-two DHR limit is 4.2664..., so eta=.084 works since .36/.084=30/7>4.28. [Franze and Kao, section 5 and Lemma 6.1](https://arxiv.org/pdf/1812.11280) [Franze, Table 1](https://arxiv.org/pdf/1012.3809)

For each L_i remove p²|L_i with p≥z. When p²≤X, fix all but floor(log_Q p²) low blocks. Their possible values form distinct positions in a length ≤p² interval. Since p does not divide H, at most one completion hits the root modulo p²; the total is O(N/p^(2alpha)), uniformly in the shift. Summation over integers p≥z costs O_m(N z^(1−2alpha)), negligible. When p²>X, the values of S occupy a single interval of length X. There is at most one solution for each p, and p≤X^(1/2+o(1)) from the actual magnitude of L_i. This loss is again negligible since alpha>1/2. Distinct S give distinct initial terms. Common prime divisors of two terms divide a fixed nonzero difference, impossible once z>(m−1)d_m. Finally z^12=X^1.008 exceeds both members of a twin pair for large k, giving the eleven-factor bound, including multiplicity. The same comparison gives a finite bound depending on m for a general progression.

## Remaining gap

The source grows along the twin construction. Thus showing that at least one full state in these pairs is prime for infinitely many k would prove H3. The estimates above give many pairs with only large, distinct factors and leave room for both entries to be composite. Higher prime powers alone cannot explain prime-weight asymptotics: below X^(1+o(1)) there are O(X^(1/2+o(1))) of them, negligible against N/(log X)^A for any fixed A. The missing input is a prime-sensitive estimate on these particular reachable forms. A joint prime-pair asymptotic would be much stronger than needed.
