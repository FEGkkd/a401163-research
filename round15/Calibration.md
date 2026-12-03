# Calibration of the factor-exposure bounds

Let j0=.005/(40 log 10). Normalize pair coefficients by (j0 G)^2 and single-column constants by j0. Write U_i for the resulting round-fourteen integral coefficient 8 Σ |W_ik| I_k, with at most i−1 marks on each side. U_i^+ omits the empty list. This note compares coefficients of published upper bounds and independent flat references. Actual type counts can be smaller. Take .37≤θ<α/2<.383 and 0<η≤.1 throughout.

## A single rectangle already exhausts the separate 22 allowance

On the full grid, restrict the completely marked 22 leaf to exponents u,v in (η,.37/3). In the two possible orders the halving conditions hold since 2 max(u,v)+min(u,v)≤.37≤θ. The two order regions fill the square except for its diagonal. Its contribution to the square root of U_2 is at least

    sqrt(8) x/(.383−2η),       x=log(.37/(3η)),

in the sense that this is a lower bound for the square root of the coefficient of this rectangle alone. Indeed θ−u−v≤.383−2η. Meanwhile K1≤1 and K2(β)=log((β−η)/η)/β≤log(1.005/η) on 1≤β≤1.005. Even assigning the entire round-thirteen tolerance 3κ1/4 to this type permits at most x+C on the square-root scale, with C=log(3.015/.37)+.75.

To check uniformity, put A=2(.37)/(3·.383)<2/3. The ratio of the lower bound to x+C is a fixed factor times x/[(1−A exp(−x))(x+C)]. Its derivative has the sign of C(exp(x)−A)−A x(x+C), which is positive by exp(x)≥1+x+x²/2, A<2/3 and C>4/3. Hence the minimum is at η=.1. There the rectangle lower bound exceeds 3.2 and the allowance is less than 3.06: log(37/30)≥14/67, sqrt(8)>2.82, and log(10.05)<2.31. Thus even setting all other leaf contributions to zero leaves this particular 22 upper coefficient above the separate calibrated allowance.

## The nonempty part of the direct all-composite upper

The entire flat single-column reference is bounded by 1+y+y²/2, where y=log(1.005/η). For the three-factor term one can write K3(β) as (1/6) times the integral of 1/(uvw) on u,v≥η, w=β−u−v≥η, using the two-dimensional measure du dv. Each permutation of u,v,w has unit absolute Jacobian. The identity β/(uvw)=1/(uv)+1/(uw)+1/(vw) gives

    K3(β) = [1/(2β)] ∫_(u,v≥η, u+v≤β−η) du dv/(uv) ≤ y²/2.

Consequently (κ1+κ2+κ3)/j0≤1+y+y²/2. The one-mark portion of U_3^+ alone gives sqrt(U_3^+) ≥ (4/.383) sqrt(log(.185/η)), using the two choices of column and θ≥.37.

Set z=log(.074/η); y<z+2.62. If z≤.25, the one-mark lower bound exceeds 8.18 whereas the flat upper is at most 1+2.87+2.87²/2<8. If .25≤z≤1, log(.185/η)=log(2.5)+z>1.166 and the one-mark bound exceeds 11.27, whereas the flat upper is less than 1+3.62+3.62²/2<11.18. These elementary bounds follow, for example, from log(1.85)>.615, log(2.5)>.916 and log(1.005/.074)<2.62 via the exponential series.

For z≥1 retain all nonempty patterns with every marked exponent below .074. All are admissible because there are at most four marks and 5·.074=.37. At each site the harmonic integral for k=0,1,2 marked factors is z^k/k! after ordering. Interleaving both lists accounts for all allowed patterns. Summing gives

    sqrt(U_3^+) ≥ [sqrt(8)/.383] sqrt((1+z+z²/2)²−1)
                > 7.38(.5+z+z²/2)
                > 1+(z+2.62)+(z+2.62)²/2.

The middle bound follows by squaring since z+z²/2>1/4. In the last inequality the difference is already positive at z=1 and its derivative is positive for z≥1. Thus the nonempty U_3 majorant alone exceeds the square of the entire flat candidate reference throughout the stated ranges. This is a limitation of leaving those coefficients unchanged; it does not assert excessive actual pair counts.

## Using the common tree once

For any deterministic ordered spacing mask E, run the same least-prime exposure rule for all factor types. Write M_i(E) for the round-fourteen upper main term with patterns allowing at most i−1 marks on each side (asymptotically |E|(G/L)^2 U_i). Every actual candidate has a unique leaf, and for a fixed row and ordered pair its homogeneous type is unique. For nonnegative fixed weights w2,w3 one may therefore use the maximum compatible weight at each leaf. Dropping all restrictions other than the number marked per side yields

    w2 B22(E)+w3 B33(E)
      ≤ max(w2,w3) M_2(E)+w3 (M_3(E)−M_2(E))+o(1).

The difference here sums the additional **upper-bound patterns** directly. It is never formed by subtracting inequalities for actual counts. One may further remove incompatible types using the size of the remaining quotients. For example, if the site still needs s primes and each must exceed R, the residual must exceed R^s. Applying the positive sieve to each remaining pattern justifies the weighted inequality even when distinct upper tests overlap.

The same leaf covers mixed 23 and 32. The four ordered pair types together are bounded directly by M_3(E)+o(1), using one count per pair. For arbitrary spacing masks this argument needs no positive-semidefinite identity. Obtaining a strictly signed full-grid calibration additionally requires estimates for the actual leaf populations and the genuine one-column mean. In particular even the direct bound with the entire empty term discarded would still have the coefficient obstruction proved above.

## Applying the comparison after the two strict subtractions

The obstruction also applies after the specific positive corrections proved in Sieve-surplus.md. The first correction is taken only at the empty root. The second is taken at a two-mark prefix whose two exponents are both above .12635. The fully marked 22 rectangle chosen here uses exponents below .37/3 < .12635. The one-mark leaves used for U3 have one mark in total; the other U3 lower comparison uses only marks below .074. Thus none of the terms used to lower-bound the numerical coefficients carries a subtraction. Every corrected leaf still has a nonnegative available upper budget (it majorizes a nonnegative count). Consequently these particular corrected upper coefficients still exceed the calibrated comparisons. This does not give a lower bound on the true budgets, or exclude a different route through the actual one-site count c.
