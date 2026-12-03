# Divisors which are themselves genuine endpoints

Let Q=10^8, H=10^6, D be the certified round-two alphabet of M=1,340,594 eight-digit blocks, and α=log_Q(M)=0.76591215…. At length k set X=Q^k and N=M^k. For each j the sampled words are

    n = H(P_j Q^j + s) + a,   s in D^j,   a in {335511,335513}.

D^j denotes concatenation in base Q. Assume 1 ≤ P_j ≪ (1+j)^C for fixed C. The intended examples are the round-six pure prefixes with logarithmically many threes. The counting statements allow arbitrary translations subject to this size bound. The reachability conclusions use the previously certified pure-prefix choices. Every word is a unit modulo ten.

**Proper-divisor theorem.** Among length-k words n with least prime factor exceeding X^.095, the number of pairs (n,d) in which d is a proper divisor greater than one and is itself a sampled word at any length is O(N X^−.006). The divisor may have any number of prime factors. The estimate holds for constant and for polynomially growing prefixes.

Take a dyadic interval [Y,2Y) for d, write t=log_X(Y), R=X/Y. Both d and n/d exceed X^.095, giving .095−o(1) ≤ t ≤ .905+o(1). The quotient lies in [1, R X^o(1)]. There are O(log X) possible lengths j for the divisor, and each satisfies Q^j=Y X^o(1). The number of sampled divisors in the interval is at most Y^α X^o(1).

## Small divisors

For t ≤ .37 write F_k(v) for the normalized additive Fourier transform of the k-block string. Additive orthogonality for d|n gives constant term N/d. For each reduced denominator u|d, u>1, the corresponding term has absolute value at most

    (N/d) sum_{1≤h≤u, (h,u)=1} |F_k(h/u)|.

Multiplication by H permutes reduced residues. A divisor of a rough destination can only have prime factors exceeding X^.095. Restrict the candidate divisors d accordingly before counting all destination multiples. The constant term summed over this sparse set contributes at most N Y^(α−1) X^o(1), saving more than .022 in the exponent. Every nontrivial reduced denominator u|d exceeds X^.095.

For these remaining denominators include all d ≤ 2X^.37 coprime to ten when summing over multiples of u. The sum of 1/d costs O((log X)/u). The round-two two-run additive large sieve on U ≤ u < 2U gives

    sum_{u~U, (u,10)=1} (1/u) sum_{h reduced} |F_k(h/u)|
        ≪ U^(1−2α)              if U ≤ X^.25,
        ≪ U X^(−α/2)            if U ≥ X^.25.

One retains two runs of length ℓ=min(⌊log_Q(U²)⌋,⌊k/2⌋), applies Cauchy, permutes the reduced residues by Q^ℓ, then uses spacing ≫U^−2 and squared coefficient norm M^−ℓ. Including log factors, the total saves min(.095(2α−1),α/2−.37)−o(1)>.0129. Both estimates apply to each of the two destination endings.

## Larger divisors

Choose q=H Q^ℓ comparable with R^λ by rounding in radix Q; throughout 0≤ℓ≤k. The destination must lie modulo q in V_a={a+Hw : w in D^ℓ}. It has |V_a|=M^ℓ comparable with q^α, consisting of units. For a set U of unit residues modulo q and an interval I of length O(R X^o(1)), multiplicative orthogonality gives

    #{(u,r): u in U, r in I, ru mod q in V_a}
        ≪ |U| R |V_a| X^o(1)/q + sqrt(|U| |V_a| q) X^o(1).

The principal term uses φ(q)/q=2/5. Each nonprincipal character has an incomplete interval sum O(√q log(2q)). For a primitive character use Fourier completion, the primitive Gauss-sum bound and the harmonic sum of the interval kernel. For an induced character, remove the primes in {2,5} missing from its conductor by inclusion-exclusion in at most four terms. Parseval and Cauchy on the coefficients of the indicators of U and V_a prove the display. Nonunit quotients cannot produce a unit product.

Fix the source length j and its ending b. For j≥ℓ, fix the high j−ℓ letters and overcount using all low letters U=V_b. Each low word gives a different residue. The number of high words is O(Y^α X^o(1)/q^α). For j<ℓ, varying the word changes its integer value by less than H Q^j ≤ q. Thus its residues are distinct and |U|≪Y^α X^o(1). Summing over lengths and suffixes, the common principal bound is

    Y^α R q^(α−1) X^o(1).

The error for j≥ℓ is Y^α √q X^o(1); for j<ℓ it is Y^(α/2) q^((1+α)/2) X^o(1). Each product determines at most one length-k destination for a fixed ending.

* For .37≤t≤.58 take λ=1.10. Relative to N, the main term saves at least .42(.10)(1−α)>.0098 before o(1) factors. The first error saves at least .42(α−.55)>.09. The second saves at least α−(.37α+.63(1.10)(1+α))/2>.012 by monotonicity in t.
* For .58≤t≤.905+o(1) take λ=1.32. Here 1.32(1−t)<t uniformly, so j≥ℓ. The smaller main/error saving is at least (.095−o(1))min(.32(1−α),α−.66)>.0070.

Dyadic summation and the uniform X^o(1) losses leave exponent .006.

**Round-seventeen perturbation.** Change the ordinary completely multiplicative cubic phase only on primes which are genuine endpoints. On rough composite length-k words the number of incidences where this can change the value is O(N X^−.006). The Richert weights are bounded and log n=O(log X). For any partition by digital letters with its natural probability measure, Markov bounds the fraction of cells with any fixed positive normalized *composite contribution* discrepancy by O_ε(X^−.006 log X). The perturbation is free to change the value on all genuinely prime rows.

## How many different largest factors must occur?

Fix an arbitrary set U of units from [Y,2Y) with |U|≤Y^(α+.002), for 1/3−o(1)≤t≤.72+o(1). The number of genuine pairs (n,d), d|n, d in U, is O(N X^−.001). Take q comparable with R^1.05. Residue multiplicities m(u) of U satisfy ∑m(u)²≤(1+2Y/q)|U|. Inserting this in the multiplicative estimate gives respective principal and error bounds

    X^o(1) Y^(α+.002) R q^(α−1),
    X^o(1) [Y^(α+.002) q^(α+1) (1+2Y/q)]^(1/2).

The first saves at least .05(1−α)(1−.72)−.002(.72)>.0018 relative to N. Expanding the factor 1+2Y/q in the second, the two resulting exponents are affine in t; at the endpoints t=1/3,.72 their maxima are below α−.016. The strict margins absorb small changes at dyadic boundaries.

Round seventeen gives G(A)>(3.404−o(1))N, with g(n)≤1 throughout and g(n)≤0 for Ω(n)≥4. Hence ≫N/log X actual rough words have Ω(n)≤3. If H3 fails for the growing pure sources, all these words are composite at sufficiently large k. Each has p=P⁺(n)≥n^(1/3). At every sufficiently large k at least one alternative holds:

1. At least cN/log X such words have p>X^.72, hence cofactor <X^(.28+o(1)).
2. Some dyadic interval meeting [X^(1/3−o(1)),X^.72] contains more than Y^(α+.002) distinct largest primes from these rows.

Otherwise take U to be the actual set of terminal primes up to X^.72 in each window. The total incidence count in the mid-band is o(N/log X). This proves the disjunction, with c any sufficiently small absolute constant from the round-seventeen lower bound. Each prime in alternative 2 can be isolated after a left buffer: hold eight additional threes fixed while constructing n, factor n whole, freeze the last p, and apply round five's O(1+log(n/p)) cost bound to the preceding factor string. Padding gives R_(g(k)+8) →⁺ R_J || p for each J≥C′log Y. An entire prime endpoint is still needed for H3.

## Diagonal concatenation

If x and y admit positive paths from R_g, then x || y is reachable from R_(2g). Run the first path with the last g threes frozen, then freeze x, which the final step has displayed as a word of prime tokens, and run the second path. Every active step retains a composite segment. Encountering a prime along the combined path already gives a prime from this source. If the conductor gives a path from another pure source to R_(2g), transitivity also applies.

When x,y have equal decimal length and B=10^len(x), reversing the choice gives Bx+y and By+x. Their difference is (B−1)(x−y), and their gcd divides (B²−1)gcd(x,y) by eliminating x and y after dividing them by their gcd. The diagonal gives x || x=(B+1)x. Its complete factorization contains all factors of x. The legal whole-number step exposes these factors as sorted prime tokens.
