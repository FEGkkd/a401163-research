# Digit gaps, actual zero heights, and the full unweighted prime mass

Keep the notation of round eighteen. Write \(Q=10^8\), \(H=10^6\), \(X=Q^k\), \(L=\log X\), \(h=\lfloor .002k\rfloor\), \(m=k-h\), \(Z=HQ^m\), \(Y=H(P_kX+U)+a\), and \(R=Y/Z\). Here \(U\) is shifted to its most significant positions, \(P_k\asymp k^3\), and \(a\) is either ending. Let \(B\) be uniform on genuine lower words \(D^m\), \(n=Y+HB\), and \(\vartheta(n)=1_{n\text{ prime}}\log n\). The same definitions with \(h=0,U=0\) describe all \(k\) independent genuine digits. The source length of this family tends to infinity. The estimates below are uniform in the allowed top word and the ending.

For a real smooth probe \(F\) compactly supported in \((0,1)\) and a height set \(J\), write

\[
 S_h(F;J)=\Re\sum_q\sum_{\chi\bmod q}^{*} C_\chi
 \sum_{\substack{.40<\Re\rho<.935\\ |\Im\rho|\in J}}
 \int_0^1 F(x)(Y+Zx)^{\rho-1}\,dx .
\]

The zeros are the actual nontrivial zeros of \(L(s,\chi)\), counted with multiplicity. The moduli in this note obey \(q\mid Z\), \(q\nmid HQ^{\lfloor .56k\rfloor}\), \(q>X^{.49}\), and \(2^{v_2(q)}>X^{.001}\). Thus their 5-parts are also \(>X^{.188}\) for large \(k\). The coefficients are \(C_\chi=\mathbb E\overline{\chi(a+HB)}\), exactly those of the indicated family. The integral already includes the round-eighteen normalization by \(Z\).

**A height shell for the full prime count in every genuine top cell.** For each fixed \(0<\varepsilon<.002\), there is a fixed real Gevrey-class-2 function \(F\), and a constant \(A_F>0\), such that for \(h=\lfloor .002k\rfloor\)

\[
 S_h\bigl(F;\,[X^{.002-\varepsilon},\,A_F R L^2]\bigr)
   =-\tfrac25\mathbb E\vartheta(n)+o(1). \tag{1}
\]

In particular the signed sum is at most \(o(1)\) in every genuine cell. A fixed negative margin on an unbounded sequence of cells proves H3. Failure of H3 gives convergence to zero uniformly. The upper endpoint is \(O_F(Q^h L^5)\). The conductor, character and zero set in (1) are a subset of the ones in the original round-eighteen \(K\). The change of probe is essential.

**A polylogarithmic-height formulation without a fixed top.** With \(h=0\), a single fixed real Gevrey-class-2 function \(F_0\) and a fixed constant \(A\) give

\[
 S_0(F_0;[0,A L^5])=-\tfrac25\mathbb E_{D^k}\vartheta(n)+o(1). \tag{2}
\]

There is also a nonnegative fixed probe \(G\) with \(\int G=1\) for which, unconditionally, for every sufficiently large length and either ending,

\[
 S_0(G;[0,A L^5])=1+o(1). \tag{3}
\]

The modulus governing (2)–(3) is \(HQ^k\). In particular (3) forces order-one signed response from actual zeros of large mixed conductors below polylogarithmic height, without any hypothesis about H3. For the original fixed-top \(K\), the same gap probe gives \(K_G(U,a,k)=1+o(1)\) uniformly at every large length. No averages over genuine top words or lengths can give a uniform fixed deficit for this probe.

## Construction of the probes

The old finite dictionary has least digit \(10{,}092{,}753\) and greatest digit \(99{,}798{,}117\). The accompanying `height_dictionary.py` replays only these extrema and the previously recorded hash and cardinality. For every nonempty genuine word,

\[
 .1 \le B/Q^m \le \frac{99{,}798{,}117}{Q-1}<.999 .
\]

Choose a smooth Gevrey-2 plateau \(V\) supported compactly in \((0,1)\) and equal to 1 on \([.1,.999]\), and a Gevrey-2 bump \(G\ge0\) supported compactly in \((0,.1)\), with \(\int G=1\). Such bumps are obtained by scaling the product of \(p(x)\) and \(p(1-x)\), where \(p(x)=e^{-1/x}\) for \(x>0\) and zero otherwise. A plateau is the convolution of a slightly enlarged interval indicator with a narrower normalized bump. On any fixed bounded interval Cauchy's formula on the circle of radius \(x/2\) gives \(|p^{(j)}(x)|\le j!(2/x)^j e^{-c/x}\) for \(x>0\), hence a bound \(C^{j+1}(j!)^2\). Products, fixed dilations, convolutions with a fixed interval, and finitely many differentiations preserve this derivative bound with a changed constant.

For (2) take \(F_0=V-(\int V)G\). For (1) choose an integer \(d>2/\varepsilon\). Form

\[
 F=V-\sum_{j=0}^{d-1}c_j G^{(j)},\qquad
 \int_0^1 x^i F(x)\,dx=0\quad(0\le i<d).
\]

The moment matrix is triangular by integration by parts, with diagonal \((-1)^i i!\int G\ne0\). Each probe is fixed before letting \(k\) tend to infinity. Both \(F\) and \(F_0\) have integral zero and equal 1 at every genuine word. The probe \(G\) vanishes at every such word. These exact identities remove the Lebesgue main term from the prime-sensitive probes and identify an explicit probe on which the main term survives completely in the zero sum.

## The two heights

For either choice of \(h\) and each of these fixed probes, the formula in [Full-prime-spectrum.md](../A401163-round18/Full-prime-spectrum.md), together with [Five-power.md](../A401163-round18/Five-power.md), gives

\[
 S_h(F;[0,X^{.00201}])=\int F-\tfrac25\mathbb E[\vartheta(n)F(B/Q^m)]+o(1). \tag{4}
\]

Linearity extends the original nonnegative-probe statement to signed smooth probes. For instance add and subtract a sufficiently large nonnegative smooth plateau on the support. For \(h=0\), the bottom-only comparison theorem already allows this value. To check the full-spectrum extension, \(q\mid HQ^m\) still gives \(\max(v_2(q),v_5(q))\le8m+6\), \(2\lceil\max(v_2(q),v_5(q))/16\rceil\le m+3\), \(\log_Xq\le1+O(1/k)\), and \(R\ll X^{.002+o(1)}\). These are the upper bounds used in its coefficient and height estimates. The small-conductor PNT still has \(Z\gg X^{.998}\), and the prime-power/smoothing errors improve when \(m\) increases. The round-eighteen five-power argument likewise uses only \(m\le k\), the preceding split-length bound, \(Z\gg X^{.998}\), and the same upper bound on \(R\). All stated numerical margins persist.

For the upper cutoff use ordinary integration by parts \(j\) times in the unscaled variable of the Mellin transform. The denominator is \(\rho(\rho+1)\cdots(\rho+j-1)\), with modulus at least \(|\Im\rho|^j\). If \(\beta=\Re\rho\in[0,1]\), \(\gamma=\Im\rho\ne0\), the resulting bound for the normalized integral is

\[
 \ll_F Y^{\beta-1}\left(\frac{C_F j^2(R+1)}{|\gamma|}\right)^j.
\]

Optimizing in \(j\) (and using the trivial bound when the optimal \(j\) is zero) gives \(\ll_F Y^{\beta-1}\exp(-c_F\sqrt{|\gamma|/(R+1)})\). Above \(A_F RL^2\), up to the cutoff in (4), the exponential is \(O(X^{-3})\) by increasing \(A_F\), since \(R\to\infty\). The total number of characters is at most \(\varphi(Z)\) by unique primitive induction; each coefficient has modulus at most one. Each character supplies \(O((T+1)\log(Z(T+2)))\) zeros up to \(T=X^{.00201}\). This makes the omitted upper part \(o(1)\) in absolute value. At \(h=0\), \(R\asymp k^3\). Increasing the fixed \(A\) bounds both probes' cutoffs by \(A L^5\), still within the same tail estimate. Formula (4) now yields (2)–(3).

Finally let \(h=\lfloor .002k\rfloor\) and \(|\gamma|\le X^{.002-\varepsilon}\). Expand \((Y+Zx)^{\rho-1}\) about \(x=0\) through degree \(d-1\). Its \(d\)-th derivative on \([0,1]\) has modulus at most \(C_dY^{\beta-1}((1+|\gamma|)/R)^d\), by the exact power rule. Every polynomial term is killed by the matched moments. Thus the integral is \(O_{F,d}(X^{-d\varepsilon+o(1)})\), uniformly in the cell, since \(R\asymp k^3Q^h\). The crude character and zero count just used is \(X^{1.00201+o(1)}\), which suffices with the chosen \(d\). Remove this lower part in absolute value and apply (4) to get (1). In contrast the low-height region can matter for the uncalibrated probe; no corresponding deletion for an arbitrary original \(W\) follows.

## Positive contributions from many distinct actual characters

For each sufficiently large \(k\) and each ending, there exists one conductor \(q\) for which at least \(X^{.15}\) **distinct primitive characters** have strictly positive real contribution to (3), with their zeros summed over the displayed strip and height range. The chosen conductor can depend on the length and ending. This sign conclusion concerns the gap probe.

Use the function \(G_*\) denoted by \(G\) in [Mixed-energy.md](Mixed-energy.md), so that \(|C_\chi|\ll X^{-G_*+o(1)}\). The same low/high-word splitting applies for \(h=0\); its condition is \(2t\le m+O(1)\). Write \(s=\log_Xq\). The explicit piecewise affine bound there gives

\[
 G_*\ \ge\ \max(.0845s,\ .2227s-.09)-O(1/k).
\]

Indeed after scaling the two normalized prime exponents to the unit square, check the origin and the five sector endpoints \((1,0),(1,1/2),(1,1),(1/2,1),(0,1)\). Away from the origin the minimum ratio \(G_*/s\) exceeds .08465, and the minimum of \(G_*-.2227s\) exceeds \(-.08980\). The actual square extends by \(O(1/k)\) because of the factor \(H\).

Put \(r=1-\Re\rho\), \(A_0=2.4001\), and \(z=.152\). Discard zeros with \(r+G_*\le z\). These are in the right half-plane, and the round-eighteen fixed-modulus density estimate in bins of width \(1/L\) bounds their total absolute contribution for each modulus and bin by \(X^{(A_0s-1)r-G_*+o(1)}\). The height \(A L^5\) costs only \(X^{o(1)}\). Since \(A_0s>1\), the exponent is at most \((A_0s-1)z-A_0sG_*+o(1)\). For \(s\le.65\) insert \(.0845s\) as the lower bound on \(G_*\), and for \(s\ge.65\) insert \(.2227s-.09\). The two resulting quadratics are respectively increasing and decreasing on their assigned intervals, with values at .65 below \(-.00055\) and \(-.00029\). The sum of the discarded absolute contributions is \(o(1)\).

For each character the retained zeros have total absolute contribution at most \(X^{-.152+o(1)}\), by the bound on \(C_\chi\), \(Y^{\Re\rho-1}\le X^{-r}\), and the polylogarithmic per-character zero count. The full sum in (3) is \(1+o(1)\). Its restriction to the characters with positive real contribution is therefore at least \(1+o(1)\). Even on this postselected set the discarded part is \(o(1)\) in absolute value. Thus the number of positive characters is at least \(X^{.152-o(1)}\). There are only \(O(L^2)\) possible conductors, proving the claim.

Neither the shell identity nor the forced gap response proves a negative margin in (1) or (2).
