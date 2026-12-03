# Transfer of the signed excess to rough complementary factors

All limits below are along the common good lengths of round10/Boundary-primes.md. We use the genuine words, CRT residue and columns of round10/Counts.md without change. All logs are natural. Set B=10^8, X=B^k, L=log X, Y=L^(1/3), P=product of primes up to Y other than 2,5, T=7P, N=1340594^k, alpha=log N/L, M=N/T, W0=number of genuine rows. We have W0/M=1+o_A(L^-A) for every fixed A and log T~Y. Write R_a=(10^a-1)/3, Z_a=R_a X and n=n_a(w)=Z_a+(2X+w)/7. The grid consists of a=75+floor(log(k+1))+40j up to 8k/200. Its reciprocals sum to K_k=sum_a 1/log Z_a, with K_k G=kappa G+o(1), G=product_(p<=Y)(1-1/p)^-1 and kappa=log(201/200)/(40 log 10). All n avoid primes <=Y, X<n<<X^1.005. On each round-ten boundary cell i the signed measure Delta=A-F has genuine weight A and uniform unconstrained-middle weight F of the same mass M_i. The coarser comparison in All-cofactors.md also works. Test n in the column being counted. A full mark n=pr uses a prime p>v, with weight log p; a proper mark has r>1. Normalize each column by W0 log Z_a and sum over columns. Let D(v,z) be the signed mass of proper marks all of whose cofactor primes are >=z (1 is rough by convention for the full marks). At original v=V=X^(alpha/2) exp(-6Y), D of round ten is the unrestricted signed proper mass. Its identity is H/W0=kappa G-D+o(1), where H counts whole prime incidences.

## Summable divisor errors on the marked cofactor

Let L_a(d) be the unnormalized signed sum of full marks with d|r in column a. In BOTH following regimes, uniformly in a,

    sum_(d<=D0) |L_a(d)| = o(W0).
    (i) v=V,        D0=exp(Y).
    (ii) v=X^.34,   D0=X^.04.

Indeed d<v. Restrict to d|n. In log(n/d)=sum_(q|n/d) Lambda(q), subtract all prime powers q<=v. The remaining difference from our marked prime sum consists precisely of higher powers q>v dividing n/d. For the low terms the test is dq|n even when d and q share a prime. Absolute values of the errors group at e=dq with coefficient at most sum_(q|e) Lambda(q)=log e. Primes dividing 10P contribute no divisibility counts. The signed divisibility sum for all e<=D0 v is negligible after any fixed logarithmic weights. On the genuine side use the unweighted endpoint estimate of round10/Proper-factors.md at T D0 v. Dividing its bound by M costs a factor T, and T^2 D0 v X^(-alpha/2) in (i) is exp((-3+o(1))Y); in (ii) .38<alpha/2. Counting in every flat cell i has error O(M_i/F_i) per modulus, with F_i at least X^(.6-o(1)). Replacing M by W0 contributes only a negligible relative error times O(log X) for harmonic masses. The same estimates control the log Z_a-log d terms. The cost of freezing log(n/d) to log Z_a-log d is O(M 10^(-a) log(2D0))+o(M) from summing the divisibility counts for both measures. It is o(M) since 10^(-a)=O(L^(-log 10)).

Higher powers q>v can be charged at most tau(n) times per (n,q) in the sum over d. At q<=X there are O(N/q^alpha) possible genuine words in one residue by fixing all but floor(log_B q) final blocks; at q>X there is at most one. O(sqrt t log t) higher powers occur per dyadic shell of scale t. Thus the total genuine error is at most X^o(1)(N v^(.5-alpha)+X^.5025)=o(M). For F, a unit power q contributes at most O(M_i(1/q+1/F_i)) per cell. The aggregate is at most M X^o(1)(v^(-.5)+X^.5025/min F_i)=o(M). This proves the displayed estimate. In particular changing the original v to X^.34 changes the unrestricted proper excess by o(1): both full signed sums at d=1 are o(M), and their whole-prime terms coincide.

## Sieve the complementary factor with additive accuracy

Choose nonintegral z>Y, z<v (moving the cutoff by less than 1, if needed, has no effect on the estimates). Sieve the primes Y<p<z, at level D0 with parameter s0=log D0/log z sufficiently large. For r let S^+(r) and S^-(r) be sums on divisors of r with upper and lower beta-sieve coefficients respectively. They bracket the indicator that r is rough and the coefficients are bounded in absolute value by 1. Since a marked p>v is outside the sieve, S^±(r)=S^±(n). For the signed difference of the full rough-mark sums an upper bound is the signed upper-sieve sum plus the FLAT sum of S^+-S^- against full marks. There is a symmetric lower bound. The signed sums are o(M) per column by the preceding absolute divisor estimate. Since the gap is pointwise nonnegative and sum_(p|n) log p<=log n, the flat correction is bounded by max log n times the unmarked flat sieve gap. The latter is

    O(M (G/log z) exp(-s0)) + o_A(M L^-A).

In fact the flat ordinary counts are W0/d up to total rounding O(W0 D0/min F_i) on the support. The dimension-one hypothesis for g(p)=1/p on (Y,z) and 0 elsewhere follows from Mertens' product bound with uniform constant; the sieving product is comparable to G/log z. Apply the fundamental lemma, using the upper and lower coefficients and their relative errors O(exp(-s0)(1+K/log z)^10). [Sofos, Lemma 6.1](https://arxiv.org/pdf/1602.03140)

Subtract the identical whole-prime atom from the signed full sums with and without the roughness requirement. After normalization, since the unrestricted full signed sums themselves are o(M) per column and the grid has O(L) columns,

    |D-D(v,z)| << G (L/log z) exp(-s0) + o(1).

This removes all marks having a cofactor divisible by ANY prime below z together; it does not give a separate error estimate for every subset of the removed marks.

* In (i) take s0=3 log L. This keeps the original prime threshold and gives an additive o(1) transfer to z=exp(Y/(3 log L)).
* In (ii) choose any sufficiently large fixed s0 and z=X^(.04/s0). Given any fixed tolerance epsilon>0, the absolute loss is at most epsilon kappa G+o(1) for s0 sufficiently large.
* In (ii) take s0=3 log G and z=X^(.04/(3 log G)). The absolute loss is O(G^(-2) log G)+o(1)=o(1). In particular the one-unit limsup question is identical on this smaller range of marks.

At v=X^.34 at most two distinct marked primes occur per integer, and every proper cofactor is O(X^.665). Factor-tail.md bounds the part of this remaining sum with many prime factors. Neither transfer compares primes against balanced semiprimes on the genuine words.
