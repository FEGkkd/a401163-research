# A true two-quotient bound on a band of growing spacings

Use the uniform certified rows, logarithmic length L, column count J comparable to L, and G of round thirteen. Throughout this note j and k are column INDICES: a separation of s indices is 40s decimal positions. Denote the rough fraction by rho=product over Y<p<z of (1-1/p), with z as in Half-line-jensen-audit.md. In particular J rho is comparable to G log G. Fix i in {2,3}, eta as in round nine, and gamma<alpha (including gamma=.25). All constants can depend on these fixed parameters. D below counts tagged incidences, with their actual multiplicities, and N counts those incidences with both quotients prime.

Choose the positive tag family of the half-line proof with exponent window (u,v) and reciprocal mass tending to H>0. Its tags are smaller than the complementary quotient, and a pair always has de>X^gamma. At each column let M_j count these tags on a z-rough genuine value and put M_j=0 otherwise. The number per column is bounded by a constant K_eta. For every deterministic subset U of columns,
    
    E sum_(j in U) M_j = |U| rho (H+o(1)) + o(1).

The prime reciprocal mass of this common family is the same at each column. The summed single-site errors in the marked asymptotic are absolute, so the last additive error is uniform in U.

**Spacing-band bound.** There is a fixed epsilon>0 such that for every integer sequence 1<=h<=J with h rho tending to infinity, the full tagged half-line de>X^gamma, restricted to

    epsilon h <= |j-k| < h,

has D_h >= c J h rho^2 and N_h <= C J h (G/L)^2 + o(1). Consequently N_h/D_h=O((log G)^(-2)). The interval for de has no artificial upper endpoint.

Proof. Form b=floor(J/h) disjoint consecutive blocks of h columns. They cover Jc=bh>=J/2. In each block A write Z_A=sum_(j in A) M_j. Jensen in rows followed by Cauchy in blocks gives

    sum_A E[Z_A^2] >= (sum_A E Z_A)^2/b
                       = (1+o(1)) Jc h rho^2 H^2.

Removing the diagonal costs at most K_eta times the first moment, O(J rho), negligible since h rho tends to infinity. Shared tag factors contribute a power-small amount by the repdigit common-divisor estimate with bounded tag multiplicity. All ordered pairs within a block have spacing <h. Discarding those with spacing <epsilon h loses at most C epsilon J h rho^2 + o(1). Indeed there are at most 2 epsilon Jh off-diagonal such edges up to rounding (an additional O(J rho^2) is harmless), every tag count is bounded by K_eta times the unmarked rough indicator, the local two-column collision correction is uniformly bounded, and the total digital remainder is o(1). Take epsilon small compared with H^2 and this fixed constant. The remaining true incidences are a subset of those in D_h. The numerator of the whole band is at most the all-factor candidate upper bound on its O(Jh) ordered edges. The uniform positive sieve from Full-domain-tree.md therefore proves the stated N_h estimate. Since D_h is at least of order (J rho)(h rho), the additive o(1) in this estimate preserves the conditional fraction bound.

The choice h=floor(J/(G sqrt(log G))) has h rho comparable to sqrt(log G). Here the whole band contributes O(G/sqrt(log G))=o(G) to each homogeneous ordered numerator even before any restriction on de. The spacing localization of the **conditional** estimate is the additional assertion: it still holds among the tagged genuine incidences with de>X^gamma on this band. The positive denominator was obtained from a witness interval, so there is no inference about a single product box or a preassigned narrow fraction of the band. At h comparable to J the numerator upper bound is still of order G^2 with an uncalibrated constant. The proof gives no signed saving there.
