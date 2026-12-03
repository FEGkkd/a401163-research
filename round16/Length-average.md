# What averaging lengths can and cannot erase

Use the sixth-round endpoints, H=10^6, Q=10^8, X_k=Q^k, N_k=|D|^k. At length k put the genuine uniform probability measure on the two complete endpoints after dividing their values by H X_k. We consider their Fourier coefficients at integer frequencies; thus the integer translation P_k has no effect.

Let K grow and use ANY nonnegative normalized mixture of the measures with K<=k<=2K (or any finitely supported mixture on k>=K). The two endings can also have arbitrary nonnegative length-specific mixture weights summing to one, independent of the interior digits. If j=k-K, each digital word is the concatenation v Q^j+w of an independent uniform K-block prefix and j-block suffix. At integer frequency t its normalized endpoint has Fourier coefficient

    F_K(t/Q^K) times E exp(2 pi i (t/Q^K) b_j),
    b_j=(w+a_i/H)/Q^j,  F_K(y)=E_v exp(2 pi i v y).

For j=0 the suffix value is just a_i/H, in [.1,1]. For j>=1 each leading letter in the suffix is an eight-digit integer, so w>=Q^j/10, while w<=Q^j-1 and a_i/H<1. Thus .1<=b_j<1 for every length and both endings. At |t|<=Q^K/2 all the suffix phases lie on a SINGLE arc of angular width at most .9 pi. Rotating to the midpoint shows that their nonnegative average has absolute value at least cos(.45 pi)>0. The mixture therefore has absolute Fourier coefficient at least cos(.45 pi)|F_K(t/Q^K)| on this whole integer grid. Taking any full set of Q^K consecutive centered integer representatives gives

    sum_t |Fourier coefficient of normalized length mixture at t|
        >= cos(.45 pi) * transfer_constant^K
        > cos(.45 pi) * Q^(.300 K),

by the already proved uniform-digit lower bound in round6/Fourier-obstruction.md. The comparison uses the common prefix-frequency scale Q^K; it is not an exponent claim relative to the largest integer scale Q^(2K). The subtraction of a uniform unrestricted digit law would not alter nonzero grid coefficients for its common prefix. No finite spectral experiment is used. This does not preclude cancellations involving the arithmetic coefficients mu,Lambda, nor cancellation at selected much higher frequencies.

For the normalized signed arithmetic target the sixth-round identity itself gives a simple valid average implication. If on a sequence K->infinity,

    (1/K) sum_{K<=k<2K} (5+T_k/N_k) >= epsilon

for some fixed epsilon>0, then an unbounded sequence of individual k has T_k/N_k>=-5+epsilon (or any smaller fixed slack). The per-length o(1) remainders after normalization are uniform over k>=K by their limit, so such a bound would give a prime endpoint for unbounded pure lengths. Fixed-length endpoints already differ in scale by Q from consecutive lengths; ordinary averaging over shifts in an interval is not supplied by this normalization.

The prefix estimate above shows why merely appealing to broadly averaged phases of the digit factor, before using any arithmetic signs, does not prove that average inequality. The actual signed length-averaged Type II/III residual remains unestimated.

## An explicit fixed-modulus obstruction to an arbitrary-coefficient Type II estimate

Against the unrestricted B of round six, a test on the lowest digit block gives an obstruction for bounded bilinear coefficients. Choose any residue 0<=y<Q outside D (for example y=0) and set M=HQ, b_0=a_0+Hy, a unit modulo M. Take any fixed 0<t<1, R=X^t, and bounded weights on the factors selecting

    R<=r<=2R,  r=1 mod M;
    (H P_k X+a_0)/(2R)<=m< (H(P_k+1)X+a_0)/R,  m=b_0 mod M.

Every product in the supports of A or B from this pair of factors is congruent to b_0 modulo M and a_0 modulo H. The second ending is excluded since a_1-a_0=2 is nonzero mod H. In the first ending the corresponding w has low block y, since H P_k X is divisible by HQ. There are no such genuine words. The comparison contributes weight N/X precisely when

    H P_k X+a_0 <= rm < H(P_k+1) X+a_0.

For every allowed r the interval of m satisfying these height limits is contained in the displayed m-range and has length HX/r. It contains HX/(Mr)+O(1) permitted m. Summing over r=1 mod M gives (H log(2)/M^2+o(1))X pairs; the rounded endpoint errors are O(R+X/R)=o(X) since M,H are fixed. The signed discrepancy for these two bounded factor weights is therefore

    -(H log(2)/M^2 + o(1)) N.

The fixed residue filters themselves do not change with k. Their size windows can be centrally balanced, for instance t=1/2, and the normalized discrepancy stays negative after averaging the lengths. This rules out a superlog or power saving for every pair of bounded factor coefficients against the original B on all central rectangles. It does not test the actual mu and Lambda weights. On an unreachable fixed residue cell the centered contribution for the signed mu(d),Lambda(m) pair itself can cancel by fixed-modulus PNT (the unrestricted residue weights above have no such sign). A comparator preserving the final certified block eliminates this particular obstruction.
