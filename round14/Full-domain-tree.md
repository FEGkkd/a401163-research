# A full-domain upper for B22 and B33 by exposing only affordable factors

Let i=2 or 3 and let B_ii count all ordered same-type pairs on the genuine full grid, per word. In contrast with a sieve applied after both full canonical prefixes are prescribed, the following upper bound has no restriction on their product, even when it exceeds X. It does not keep both entire prefix labels fixed.

Fix theta<alpha/2 and let lambda0=.005/(40 log 10)=lim J/L. For k=0,...,2i-2 let W_ik be the set of strings of k letters in {a,b} with at most i-1 of each. With tau_0=0 and tau_j=u_1+...+u_j define the region

    E_k: eta<u_1<...<u_k,   u_j <= (theta-tau_(j-1))/2 for each j.
    I_k=integral_(E_k) [1/(theta-tau_k)^2] product_(j=1..k) du_j/u_j,
    I_0=1/theta^2.

Then the completely explicit bound is

    B_ii <= 8 (J/L)^2 G^2 sum_(k=0..2i-2) |W_ik| I_k + o(1).       (2)

One may sum over any deterministic long-lag mask, replacing J^2 in the main term by the actual number of selected ordered pairs. On the full grid J(J-1) can be replaced by J^2 at additive o(1). Replacing J/L by lambda0 also costs o(1) by the grid endpoint estimate. In particular the bound treats all balanced and unbalanced pairs. It is not an asymptotic for the same-type count.

## Why all ranges enter

Delete shared factors at power cost as in round thirteen, so the combined list of the two squarefree factorizations has distinct primes. Starting with d=e=1, if the least remaining prime in the combined list is <=R=X^((theta-log_X(de))/2), expose it, multiplying d or e according to its site. Otherwise stop. The largest prime of each i-factor column is >=n^(1/i)>X^(1/i)>X^(theta/2), and the cutoff only decreases. No such largest prime is exposed, so at most 2i-2 factors are exposed. At each step the unused exponent theta-log_X(de) stays at least HALF of its previous value, hence at least theta/2^(2i-2) at a leaf. Along each actual candidate pair the operation has a unique outcome, even at an equality with the cutoff.

At the stopping point the two remaining quotients both avoid every prime <=R. If all i-1 smaller factors on each side were exposed, these quotients really are prime for a counted pair. Other leaves can have residual composites and the bound keeps those possible false positives. Apply (1) from Quotient-sieve.md to every prefix list; a surviving word may be counted in more than one UPPER sieve, which only increases the bound. There are finitely many tag-order patterns. Boundaries and gcd restrictions can be dropped in the upper harmonic main term once the positive singular-factor correction has been handled; strict ordering already excludes repeated tags. Ordinary PNT and partial summation give the integrals: each prime reciprocal contributes du/u on compact fixed exponent intervals above eta. The cut domains have piecewise affine boundaries, the denominator has a fixed positive lower limit, and the changes from harmonic sums are o_A(L^-A). For instance one can partition at mesh L^-C for any required fixed C, use uniform PNT on each box, and bound the total boundary volume by O_i,eta,theta(L^-C). Thus replacing the sums by integrals preserves the additive error in (2).

Example: if both columns are balanced semiprimes with every factor >X^.39, the procedure stops at the empty list. If both are triples with all exponents near 1/3 it also stops there. The same-type hypotheses still matter for the maximum depth and pattern counts. The empty leaf measures the central unresolved case: no canonical smaller factor can be exposed while preserving this sieve level. For type 33 a separate alternative can force one least-prime exposure on a chosen side when theta>.336, since that least exponent is <=.335+o(1). One can then run the same halving procedure with the remaining budget. The guaranteed gap is smaller and this alternative still retains false positive composite quotients. No sign relies on that variant.

## A quantified limitation of this particular upper bound

For i=2 the coefficient sum on the right side of (2) is at least

    (8/theta^2) [1+max(0,log(theta/(3 eta)))]^2

in units of (J/L)^2 G^2. Indeed admit up to one exposed factor per side in (X^eta,X^(theta/3)]; all their interleavings satisfy the stated inequalities, and 1/(theta-tau)^2>=1/theta^2. For eta<=.1 and theta=.38, compare with the independent flat same-type reference in round13/Calibrated-budget.md. Uniformly in beta>=1 up to 1.005, K2(beta)=log((beta-eta)/eta)/beta<=log(1.005/eta). Write x=max(0,log(theta/(3 eta))). Since log(1.005/eta)<=x+log(3.015/theta), the square root of the coefficient in (2) is at least

    [sqrt(8)/(theta max(1,log(3.015/theta)))] log(1.005/eta)

which at theta=.38 is more than 3.5 times the independent square-root reference. Thus this global majorant is genuinely too loose to verify the near-reference homogeneous budget from round thirteen. This compares PROVED UPPER-BOUND CONSTANTS and independent reference values; it supplies neither a lower bound on true B22 nor a refutation of the target.

For general i the leading behavior of this particular majorant as eta tends to zero is (8/theta^2) [log(1/eta)^(i-1)/(i-1)!]^2 in the same units. To see it, take the maximal-length term and restrict all exponents below an arbitrarily small fixed epsilon where all ordered lists are allowed and the denominator tends to theta^2 as epsilon tends to zero. The complementary part loses at least one log power. The theorem itself uses the original FIXED eta; this last calculation diagnoses the upper constants only.
