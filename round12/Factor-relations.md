# The exact shift and sparse relations between the two band factors

Here the genuine middle digits enter the estimate. Write alpha=log(1340594)/log(10^8), N=X^alpha, M=N/T. In any two distinct columns a<b, a common band prime r would divide R_(b-a) by the exact shift and r being prime to 10. But 0<R_(b-a)<X^.005<X^.39. Thus no equality of band factors can occur, on the entire grid.

Let E be any oriented relation on the primes in (X^.39,X^.49), possibly depending on k and the column pair. Suppose it has at most K edges entering and at most K leaving each prime. For a single column pair the proportion of true words with a band semiprime in each column and corresponding smaller factors (r,s) in E is bounded by

    C T^(1-alpha) K X^[-theta],   theta=.39(2alpha-1)>.207.

Indeed omit r=s by the preceding argument. For a fixed remaining r,s, T,r,s are pairwise coprime. The two divisibilities specify single classes w=-2X-7R_a X (mod r) and w=-2X-7R_b X (mod s), in addition to the existing class modulo T. The Chinese remainder theorem gives ONE class modulo Q=Trs, and Q<X since rs<X^.98. Put l=floor(log_B Q). Once the upper k-l blocks are fixed, the last l blocks form an integer in [0,B^l) of length at most Q, so at most one suffix can satisfy the class. This yields at most 1340594^(k-l) <= 1340594 N/Q^alpha digit words. Dropping the primality of the complementary factors only increases this bound. Sum over E and use

    2 sum_E r^(-alpha)s^(-alpha) <= sum_E [r^(-2alpha)+s^(-2alpha)]
                <= 2K sum_(n>X^.39) n^(-2alpha) << K X^(-theta).

Normalize by W0~N/T. For K=O(X^.20), T=X^o(1), there is an actual fixed power saving even after summation over O(L^2) column pairs. For example pairs with |r-s|<=X^.20 on ANY two columns have total count O(W0 X^(-c)) for every fixed c<theta-.20. This estimate controls factor-specific coincidences even before testing either large complementary prime.

The difference divisibility alone does not imply such a sparse relation. For every ordered pair of different band primes r,s, the very same CRT solution exists. Even if we impose one prescribed unit final decimal digit, there is an unrestricted w in [0,X) in the required class because 10Trs<X for all sufficiently large k. This elementary observation promises neither that the remaining blocks are certified nor that the two quotients are prime. Those two restrictions are exactly what the low-degree argument does not cover.

## Size of the local correction averaged over spacings

For t grid steps put S_Y(t)=product over l>Y dividing R_(40t) of (l-1)/(l-2). On all permitted spacings S_Y(t) is bounded uniformly by the harmonic estimate in True-pairs.md. For every H up to the largest spacing,

    (1/H) sum_(t<=H) S_Y(t)=1+O(1/log Y).

For a prime l>Y>5 put e_l=ord_l(10)/gcd(ord_l(10),40). A collision occurs exactly when e_l|t. Since l divides 10^(40 e_l)-1, e_l>=log(l)/(40 log 10). The bounded total reciprocal sum makes S_Y(t)-1 <= C sum_(l>Y, l|R_(40t)) 1/l. Averaging counts at most H/e_l multiples. The resulting bound is O(sum_(l>Y prime)1/(l log l))=O(1/log Y) by the elementary prime counting upper bound and partial summation. For t=1 the product is exactly 1 eventually. The averaged correction leaves the leading order of the pair upper bound unchanged.
