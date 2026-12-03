# Single-type constants on the good lengths and the signed comparison needed

Keep the genuine candidate threshold eta fixed. For the coarse flat comparison of round11/All-cofactors.md, give each cell its true mass M_i but use an unrestricted CRT-compatible middle. For a cell and column with lower endpoint x set beta=log x/L and interval length H. Uniformly beta is in [1,1.005+O(1/L)], H/x<<X^(-.05). Let K_m count the local density of squarefree integers with exactly m prime factors all >X^eta, in units G/L. The functions are

    K1(beta)=1/beta,
    K2(beta)=integral_eta^(beta/2) du/[u(beta-u)],
    K3(beta)=integral_{eta<=u<v, u+2v<=beta} du dv/[u v (beta-u-v)].

The actual flat probabilities for the three types are (G/L)K_m(beta) with error o_A(G L^-A) for every fixed A. For type 2 prescribe the smaller prime r, and for type 3 the two ordered smaller factors r<s with d=rs. The remaining prime runs at modulus q=P B^floor(k/20) in an interval of length H/d and a reduced class. Here d<=(x+H)^(2/3)<=X^.671. Before the round-eleven marking cutoff, the same Thorner-Zaman bound is uniform: at tau=.671 the length margin .9-tau-.59(1.005-tau) is still .03194>0, and the same good lengths exclude the exceptional zero. The cutoff at X^.34 must not be imposed on the final prime in a balanced triple. The relative logarithmic prime estimate and division by log(x/d) give normalized mass G/[d log(x/d)] to superlog relative accuracy. [Thorner and Zaman, Corollary 3.1](https://arxiv.org/pdf/2108.10878)

Freezing the order test to rs^2<=x for triples costs negligible harmonic mass. For fixed s the sum of 1/r in the boundary strip x<rs^2<=x+H is O(H/x+s^2/x); whenever relevant s^2/x=O(X^-eta). Summing with 1/s costs at most an extra O(L). The two-prime boundary r^2 near x has the same simpler estimate. Cases of equality to the largest prime, or repeated factors, have negligible flat mass: a square p^2 with p>X^eta divides one progression with upper bound O(1/p^2+1/F_i), and there are O(X^.5025) possible p. The ordered integral has no factorial coefficient. Ordinary PNT and partial summation on primes >X^eta give the integrals uniformly to arbitrary inverse-log accuracy. In the nested integral the upper endpoint v=(beta-u)/2 is allowed to move; the PNT errors are uniform up to that endpoint, and all remaining smooth integrands and their first derivatives are bounded in terms of eta. Equivalently the third integrand after integrating in v is log((beta-2u)/u)/[u(beta-u)] for eta<=u<=beta/3.

Define kappa_m=integral_(1 to 1.005) K_m(beta) d beta/(40 log 10). Then kappa_1 is the original kappa. The three flat column sums per row are kappa_m G+o(1/G), by grid summation: beta=(L+a log 10)/L+O(1/L), the lower grid endpoint is O(log L), and the error O(G log L/L) suffices uniformly in the cells. Consequently using TWO INDEPENDENT flat word draws at distinct columns gives the following additive-o(1) benchmarks for unordered pairs:
    
    22: kappa_2^2 G^2/2,
    23 (both assignments): kappa_2 kappa_3 G^2,
    33: kappa_3^2 G^2/2.

The removed diagonal has mean O(G^2/L). For only one fixed ordering of a mixed pair the appropriate integral is triangular, not necessarily one half of the mixed total.

Write A=kappa_2+kappa_3. For example the two independent estimates c>=(A+3 kappa/4)G and 2p2<=(A+kappa/2)^2 G^2 on a common subsequence would imply the requested inequality for any fixed t>1 eventually. These tolerances are a convenient sufficient calibration, not bounds obtained here on genuine words. The known lower bound c>>G has an unspecified constant, and the numerical independent-pair budgets above do not establish an upper bound on the two types at two sites of the SAME certified word.

For the original question itself let h=H/W0 and V=Var(number of composite candidates). Exactly

    2p2-(c-t)(c-t-1) = V-(h-t)(2c-h-t-1).

This records why an O(G^2) bound on the variance alone would be inadequate at a bounded prime surplus. If h stays bounded and exceeds t by a constant, the admissible variance is only of order G. Neither the opposite sign nor an actual failure of the criterion follows.
