# Controlling the mixed type from the two homogeneous long-pair budgets

Work with actual uniform certified words. Let J2,J3 be their two distinct composite candidate counts, j_i=E J_i, and B_ii=E[J_i(J_i-1)] count ordered homogeneous pairs. The mixed unordered count is E[J2 J3]. Thus 2p2=B_22+B_33+2 E[J2 J3]. For every lambda>0 an exact identity is

    2p2 = (1+lambda) B_22 + (1+1/lambda) B_33
          + lambda j_2 + j_3/lambda
          - E[(sqrt(lambda) J2 - J3/sqrt(lambda))^2].

This gives a finite sufficient test with no unknown mixed pair input:

    (1+lambda) B_22+(1+1/lambda) B_33+max(lambda,1/lambda)c
          < (c-t)(c-t-1),     c-t>=1.

The counts and c can all be on the same full grid; j2+j3<=c. At lambda=1 the subtraction is exactly the mean square of the type imbalance and the correction term equals j2+j3. Optimizing the elementary second-moment bound instead gives 2p2 <= (sqrt(B_22+j2)+sqrt(B_33+j3))^2-(j2+j3). Neither step assumes a sign for the genuine 23 covariance. For a deterministic subset of spacings the comparison need not be positive semidefinite; these identities apply to the FULL pair total. The following omission bounds allow estimates of the homogeneous totals over a large set of long spacings to be used safely.

Each distance has at most O(G^2/L) normalized actual ordered pairs of any types. Omit the first and last floor(L/G^3) distances; the cost is O(1/G). Also discard distances whose sum of 1/p over Y<p<z dividing R_(40d) exceeds G^(-A), for any arbitrary FIXED A. The order bound in Correlation-audit.md and Markov show there are O(L G^A/(sqrt Y log Y)) such distances. Their actual pair cost is o(1). Shared candidate factors and sparse relations of least factors can also be excluded at power cost as in Factor-pair-audit.md. This is unit-accurate simultaneously for all type assignments; the retained lower spacing grows but need not be a fixed fraction of L. Restricting to a fixed macroscopic fraction by itself only gives an order-G^2 boundary allowance unless the removed distances are separately controlled.

In particular put A0=kappa_2+kappa_3, where the two explicit constants are in Calibrated-budget.md. On a common subsequence it suffices to prove the following three inequalities for some nonnegative delta_i with delta_2+delta_3<3 kappa/4:

    c >= (A0+3 kappa/4)G,
    B_22 <= (kappa_2+delta_2)^2 G^2+o(G^2),
    B_33 <= (kappa_3+delta_3)^2 G^2+o(G^2).

The square-root bound absorbs j_i=O(G), covers the entire mixed contribution, and gives a fixed positive order-G^2 gap for every fixed target t. The homogeneous estimates can be imposed on the retained distances by the preceding omission bounds. This is a conditional three-part comparison. The coarse-cell calculation proves the reference constants and independent-draw normalizations, not these three inequalities for the same genuine row. If only an order-G saving is sought, the explicit finite test keeps the linear terms that the leading-constant formulation discards.
