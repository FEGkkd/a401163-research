# What roughness can contribute to genuine type correlations

Let A_a indicate roughness at z=X^(.01/log G) and let T_a^(i) be the actual squarefree X^eta-rough type at column a with exactly i factors, i=2 or 3. Both are on the original uniform certified words. Set rho_a=E A_a, j_ia=E T_a^(i), b_ia=j_ia/rho_a, and U_ia=T_a^(i)-b_ia A_a. For sufficiently large k we have T_a^(i)<=A_a, rho_a comparable to G log G/L, j_ia<<G/L by the fixed-power upper sieve. Thus 0<=b_ia<<1/log G. The coefficient is a genuine single-column conditional probability; its value need not be known. For the sum of the types use b_a=b_2a+b_3a and U_a=U_2a+U_3a. Each U has mean zero; at its own column it is orthogonal to A_a.

## At the variance precision required for a bounded surplus

For any deterministic set K of columns, the variance of the sum over K of b_a A_a is O(G/log G). Indeed the diagonal variance is at most sum b_a^2 rho_a=O(G/log G). The absolute off-diagonal sum is o(1) by Correlation-audit.md, even before inserting the bounded coefficients. The same applies to each type separately or any uniformly bounded linear combination. Consequently

    |sd(sum_K T_a) - sd(sum_K U_a)| << sqrt(G/log G),

where T_a=T_a^(2)+T_a^(3). In particular the order-G variance question for the FULL COMPOSITE row count can be tested on the residual alone: if either variance is O(G), the two variances differ by O(G/sqrt(log G))=o(G). This holds jointly for both types and includes their cross covariance in the full sum. At a bounded positive prime surplus the quadratic threshold permits only O(G) variance. The fluctuations of the locally fitted roughness probabilities are now below that precision. The proof does not give the required sign or scale for the residual.

## Macroscopic intervals of spacings with one genuine factor count retained

For any fixed interval of allowed positive spacings specified as fractions of the grid length, let E be the associated pairs a<b. Then

    sum_E Cov(A_a,T_b^(i)) = O(G^(3/2) sqrt(log G) + G (log G)^2) = o(G^2).

The same holds on reversing the columns. One may insert bounded deterministic weights on either single column (a product of two one-column weights). This is an aggregate signed result, not an absolute covariance bound for genuine factor types.

To prove it, partition the b columns into K=ceil(G) consecutive groups of length O(L/K). In each group replace the a interval by the common intersection over b in the group (empty if necessary). At most O(L^2/K+L) pairs at the two boundaries are lost. There T_b^(i)<=A_b and both the genuine rough pair probability and the product of marginals are O((G log G/L)^2), uniformly by the two-dimensional sieve and the bounded collision factor. Thus the boundary cost is O(G (log G)^2) at this K. The retained sets are rectangles Ablock x Bblock. For the first centered sum on any Ablock its standard deviation is O(sqrt(G log G)) by the absolute-sum rough covariance theorem. For the sum of type indicators on a Bblock, its second moment is O(G/K+G^2/K^2) by the one- and two-column fixed-power upper sieve. Cauchy-Schwarz on each rectangle and summing K blocks proves the bound. Bounded weights obey the same argument by absolute majorization for second moments and the signed variance bound on the rough side.

In particular for either homogeneous or mixed type pair, the sum of covariances of the two exact indicators on a macroscopic sector agrees with sum_E E[U_ia U_jb] up to o(G^2): expand the two residuals, apply the preceding one-sided estimate and use the absolute rough covariance for the last term. Thus a leading-order long-spacing correlation must persist after BOTH local roughness probabilities are removed. The quantitative error here is not o(G), unlike the separate full-grid variance comparison in the bounded-variance regime. A direct upper estimate for the residual products on the same genuine word is still missing.
