# The two ends of the marked-factor range and the threshold

Use the round-six complete word A, the unfiltered flat B, and the notation of Rough-filtration.md. Put u=.17, v=.21. For any positive tolerance xi there are fixed eta>0 and 0<delta<eta, and k0, such that for k>=k0 the difference between T_k and the following uncentered signed sum has absolute value at most xi N:

    sum_{n in A squarefree, P^-(n)>X^eta}
      sum_{p|n prime, p>X^.21, r=n/p>X^(.17+delta)} log(p) c_U(r).

The two limits are in this order. Neither delta nor eta can be held at an arbitrary prescribed size while taking xi to zero.

## Thin upper end

First invoke Rough-filtration.md with a smaller tolerance. In the additional strip X^.17<r<=X^(.17+delta), every proper divisor of r has size <=r/P^-(r)<X^.17. Therefore c_U(r)=mu(r). Count the possible prime m for each r by allowing any quotient m with least prime factor above X^.04. The local test for a sieve prime ell<=X^.04 is divisibility by r ell, even when ell divides r. Since the test is on the quotient, squarefree sieve moduli e use r e, without a coprimality assumption on r and e. Discard moduli which have 2 or 5 as divisors as usual. With r<=X^.18 (enforce delta<.01), sieve level X^.18 in e leaves r e below X^.36, inside the proven digital level. The dimension-one upper sieve bounds the genuine count at r by C N/(r L) plus a nonnegative bound on the discrepancy remainders. Summing these remainders over r costs o(N/L) by divisor-power regrouping. Each marked prime has log m=O(L).

At fixed eta the sum of 1/r for squarefree X^eta-rough r in the strip is O_eta(delta)+o_eta(1). Expand r into at most (u+.01)/eta primes. After fixing all but one prime, the remaining harmonic prime sum occupies an exponent interval of width at most delta above eta, hence is bounded by log(1+delta/eta)+o_eta(1) uniformly by the ordinary PNT. Other factors have bounded reciprocal sums, and omitting the ordering only enlarges the bound. We obtain an absolute contribution <=C_eta delta N+o_(eta,delta)(N). Choose delta last. The upper end of the surviving p range is consequently X^(.83-delta+O(log L/L)), because n has height H P_k X+O(HX). This argument removes an arbitrarily thin terminal band at the cost of an arbitrarily small fixed toll. It does not give a fixed numerical width at arbitrarily small cost.

At these fixed cutoffs the signed finite-cell measure in Rough-filtration.md can also omit the additional boundary layer at r=X^(.17+delta), by the same tag argument. Each other hyperplane at a subset product X^.17 or a marked prime X^.21 has the strip estimate proved there. For an interval of lengths K<=k<2K average each T_k/N_k separately. The bounds above remain uniform once K>=k0. For the surviving squarefree composites with ordered prime exponents x_i, the coefficient of a mark is the signed integer minus the sum of (-1)^|S| over all subsets with exponent sum <=.17. Each cell is thus a finite linear combination of nonnegative genuine marked masses. A small boundary toll leaves the same lower-bound problem on the interiors; no sign for their sum follows from compactness.

## A parity model that survives every length average

For comparison only, set B_even(n)=(1+lambda(n))B(n), with lambda(n)=(-1)^Omega(n). This artificial measure is supported on even Omega. Its full von Mangoldt mass is o(N), since only proper prime powers can contribute and the endpoint height is X^(1+o(1)). For each unit d<=X^theta with any fixed theta<1, the discrepancy in divisible masses between B_even and B is

    (N/X) lambda(d) sum_i sum_{m in endpoint interval / d,
                       m = a_i d^(-1) mod H} lambda(m).

For fixed H the Liouville partial sums in each reduced class have arbitrary logarithmic saving. This follows by lambda=mu*1_square and the fixed-character zero-free-region estimate for mu (the square tail after any large fixed log power is negligible). Every nonempty upper endpoint is comparable to P_k X/d and its log is comparable to L; bounding the difference at the two endpoints costs the polynomial P_k, absorbed in the arbitrary log saving. Summing with any fixed divisor-power weight over d still gives O_A(N L^(-A)). Nonunit d have no multiples. In the frozen log Type I term the mass is bounded pointwise by 2B and the residual O(1/P_k) costs O(N L/P_k). Hence the same Vaughan identity for this model gives V_u,u(B_even-B)/N=-5+o(1) at every length. This example has the unrestricted flat digit support before the parity cut. It does not satisfy the certified word law and supplies no counterexample to H3. It shows exactly why estimates of divisibility alone, even averaged and at a substantially stronger level, do not force the requested epsilon. A proof must exploit a feature distinguishing the actual words from such a model.
