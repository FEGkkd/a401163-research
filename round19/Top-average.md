# Cancellation over genuine top words in the original cells

Put B=Q^h, h=floor(.002k), m=k-h, Z=HQ^m, and P=P_k of order k³, exactly as in round eighteen. Here U is the ordinary integer represented by h true top letters, before shifting them to the top of the full string. The reference height is Y*=H P X. For either ending a, the left endpoint of the cell is Y_U=H(PX+U Q^m)+a. Throughout, replacing logarithmic powers by X^o(1) is uniform. Average U uniformly over D^h.

**Genuine-prefix estimate.** If X^.00198≤|γ|≤X^.00202 and 0≤β≤1, then for any fixed bounded integrable probe F on (0,1),

    | E_U ∫ F(t)(Y_U+Zt)^(β−1+iγ) dt | ≪ ||F||_1 (Y*)^(β−1) X^(-.00022).

The averaging is applied to the complex Mellin transforms before absolute values. No independence of the zeros and the digits is needed. The primitive coefficients for a fixed ending in the R18 expansion are identical for all U. This estimate therefore applies to each actual zero, including after multiplying by its digit coefficient. It does not claim that the sum of all the resulting bounds is small.

**Proof.** Fix t. Apart from a constant complex phase, the oscillatory factor is exp(iγ log(P+u+c)), where u=U/B, c=t/B+a/(HX). The real amplitude after dividing by (Y*)^(β−1) is bounded and has derivative O(1/P). Split u=x+w z into its upper j=floor(.00113k) digits and its independent normalized tail of h−j digits, with w=Q^(−j). The phase error in replacing log by its first-order expansion in wz is O(|γ|w²/P²)≤X^(−.00024+o(1)); freezing the amplitude costs O(w/P). The coefficient of z, in cycles, is ξ(x)=γ w/[2π(P+x+c)]. The image of [0,1] lies in an interval of length O(V), and |ξ′| is bounded above and below by fixed positive constants times V=|γ|w/P².

Write v=log_X V; it lies between .00085−o(1) and .00089+o(1). For any unit interval in the ξ variable, its inverse image has length O(1/V); the law of the first j digits gives it mass O(V^(−α)). Indeed fixing the first floor(log_Q V) positions divides it among O_Q(1) grid cells, each of mass M^(-floor(log_Q V)), M=|D|. These positions fit within the first j. All implied constants are independent of the location of the frequency interval, including its large center.

For the remaining digits take r=min(h−j, floor(log_Q V)), B_r=Q^r. Let G_r be the normalized Fourier transform of their leading r digits, at points d/B_r. Independence bounds the modulus of the entire tail transform by |G_r|. Over all the unit bins meeting the image of ξ,

    Σ_bins sup_bin |G_r|² ≪ (V+B_r)M^(−r).

For a direct proof, select a maximizing point in each bin, grouping even and odd bins separately; within each group they are at least one unit apart. Partition the frequency interval into O(1+V/B_r) subintervals of length at most B_r/2. Within each subinterval the selected points divided by B_r are spaced ≥1/B_r on the circle. The additive large sieve for the polynomial with coefficient mass 1/M^r on M^r grid points gives ≪B_r M^(−r) per subinterval and group. This also handles V>B_r without aliasing. [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

Cauchy and the bin probability bound now give exponent at most ((1−α)v−α min(v,.00087))/2+o(1). This piecewise affine expression is less than −.000225 at all its corners (.00085,.00087,.00089), using α>.7659. Together with the Taylor error it proves the estimate. Integrating against |F| completes the argument.

**Which zeros does this remove from the mean?** Use the calibrated F of Height-probes.md for the positive true prime mass. Take ε=.00002 there. A common upper cutoff may be used for all U: the maximum of A_F R_U(log X)^2 is still X^(.002+o(1)), and adding bins above the individual cutoffs is negligible in absolute sum by the same smooth tail bound. Thus the prefix estimate holds on the resulting whole common height shell (and T=X^.00201 still bounds it). The average can now be interchanged with the common finite sum. Never factor such an average with an unhandled U-dependent indicator.

At the left edge use equation (1.4) for the count of reflected zeros, exponent 3β/(1+β) for real parts near β<1/2. For s=log_X q≤.998+O(1/k), the Cauchy bound in R18 on an exponent bin, now after signed averaging over U, is

    β−1 + ((1−.7659)s+.00201+(s+.00201)3β/(1+β))/2 − .00022 + o(1).

The worst value for β≤.43075 (within the surviving strip) occurs at β=.43075,s=.998 and is less than −.000045. Without the prefix saving the same bound at this corner is positive. For an individual U the bound remains negative up to β=.4306. Equations (1.4) and (1.5) are the classical fixed-modulus bounds recorded in the introduction of Chen, Gupta and Li. The o(1) in a power is harmless with the fixed margins here; alternatively partition the fixed β interval into sufficiently small fixed bins before taking limits. [Chen, Gupta and Li, equations (1.4)–(1.5)](https://arxiv.org/pdf/2507.08296)

At the right edge use (1.5) with r=1−β; its density exponent is 3r/(2−3r). The pointwise coefficient bound from Mixed-energy.md and Height-probes.md has G≥max(.0845s,.2227s−.09)−O(1/k). The exponent is at most (s+.00201)3r/(2−3r)−r−G+o(1). For 0≤r≤.144 this is convex in r so check its endpoints; at r=.144 it increases in s on both affine pieces of the lower bound, and at s=.998 its value is less than −.00074. Thus β≥.856 can be omitted even before averaging. These deletions are unconditional; they do not give the requisite sign in the remaining strip. All decimal margins used here can be replayed with top_bounds.py.

**Limit of this approach.** For the balanced near-maximal conductor q=Z and zeros on the critical line, the elementary first-moment/zero-count estimate before prefix averaging has exponent −.5+.998(1−α/2)+.00201 (about +.118). Subtracting .00022 leaves a positive exponent. This diagnoses the estimate, not the actual size or sign of that part of the zero sum.
