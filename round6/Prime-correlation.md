# What failure of H3 would force in a bilinear sum

This identifies a prime-sensitive next target for the two concrete reachable states in Reachable-progressions.md. Let Q=10^8, X=Q^k, N=|D|^k. This time let g=3+ceil(3 log_10(k+1)) and P=val(R_g), so P is bounded above and below by absolute multiples of k^3. The pure source is R_g and its length tends to infinity. Set H=10^6, a_0=335511, a_1=335513. For 0≤s<X define the two complete states n_i(s)=H(PX+s)+a_i. Let A(n) be the indicator of these values when s is a k-letter word from D, and B(n) be N/X times the indicator for unrestricted integer s in [0,X). The two residue classes are distinct. Set Delta=A−B and U=X^.17; restrictions by a real cutoff use the ordinary integer inequality.

**Identity with controlled remainder terms (paper).** Define c_U(r)=sum_{d|r, d>U} mu(d). Then

    sum_n A(n) Lambda(n)
      = (5+o(1))N + T_k,
    T_k = sum_{r>U,m>U} c_U(r) Lambda(m) Delta(rm).

Here Lambda is the von Mangoldt function, distinct from the Fourier transfer constant in the separate Fourier note. The coefficients c_U(r) and Lambda(m) only involve proper factors of rm. One may also write Lambda(m)=sum_{ev=m}mu(e)log v. An estimate T_k≥−(5−epsilon)N at infinitely many k, for any fixed epsilon>0, would prove H3. H3 would only require one of the two entire states to be prime. Failure of H3 would force T_k/N→−5.

**Proof.** In each of the two unit residue classes a_i modulo the fixed H, the flat comparison sequence covers exactly one interval of length HX up to endpoints. Its left end is HPX+O(H). The prime number theorem in a fixed reduced residue class with an arbitrary logarithmic saving has error o(X) at the two endpoints, since P=O((log X)^3). Thus the total B-weighted von Mangoldt mass is (2H/phi(H)+o(1))N=(5+o(1))N. One may alternatively use the previously checked fixed-modulus short-interval estimate. [Maynard, equation (6.28)](https://arxiv.org/pdf/1405.2593)

For d≤X^.34 put E_d=sum_{d|n}Delta(n), summing over n. The raw character proof in round2/Distribution.md, as detailed in Reachable-progressions.md, gives sum_{d≤X^.34}|E_d| <<_A N/log^A X for every fixed A. This holds for all d, not just squarefree d. The unweighted proof sums over all multiples of every reduced Fourier denominator; no squarefreeness restriction is used, and the dyadic power margin is strict. The two rounded full-interval comparator counts contribute O(X^.34 N/X). Moduli with a factor of 2 or 5 contribute zero, since all complete states are units at those primes. Also sum_{d≤U}sum_{d|n}(A+B)(n) = O(N log X), by the harmonic series and the same discrepancy bound.

Use Dirichlet convolution and restrict functions by integer size as subscripts. From log=1*Lambda and mu*1 equal to the convolution identity one gets

    Lambda = mu_(≤U)*log − mu_(≤U)*Lambda_(≤U)*1
             + Lambda_(≤U) + (mu_(>U)*1)*Lambda_(>U).

The first term summed against Delta permits replacing log(n/d) by log(HPX/d): throughout the support their difference is O(1/P), costing O(N log X/P)=o(N) by the preceding mass bound. The remaining discrepancy times log(HPX/d) contributes o(N). In the second term the coefficient at d is bounded in magnitude by sum_{v|d}Lambda(v)=log d and vanishes above U²=X^.34; the same discrepancy bounds the term by o(N). The third term vanishes on the support. The fourth is exactly T_k. This proves the identity without any assumption on primes in the digital set.

Under failure of H3, every sufficiently long pure source has no positive path to any prime. For those k all A-states are composite. The possible positive von Mangoldt contribution comes only from higher prime powers, of which there are X^(1/2+o(1)) up to the top of the support. After weighting by log n this is still o(N) since alpha>1/2. Conversely a positive multiple of N for infinitely many k cannot be supplied by those powers and yields a prime endpoint for unbounded source lengths.

The Type I terms, the comparator and the prime-power exception have thus been evaluated. No estimate for the signed Type II sum T_k of the required strength is proved. Controlling its sign for the actual coefficients is enough; no prime-pair conjecture or arbitrary-coefficient bilinear estimate is assumed.
