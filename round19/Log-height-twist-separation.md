# Different zero multiplicities for quadratic twists below logarithmic height

Let \(X=Q^k\), \(Q=10^8\), \(H=10^6\), \(Z=HX\), and \(B\) be uniform on the \(k\)-block words from the certified dictionary \(D\). Let \(a\) be \(335511\) or \(335513\). Write \(P=(10^g-1)/3\) for the integer consisting of \(g\) threes. The positive legal paths of round six reach \(n_a=PZ+HB+a\) from \(R_g\), for every \(g\ge3\). Throughout \(3\le g\) and \(P\le(\log X)^4\). This includes fixed sources and the original \(P\asymp k^3\).

**Theorem.** For each sufficiently large \(k\), and for each of the quadratic twists \(\tau=\chi_4,\chi_5,\chi_4\chi_5\) separately, there are at least \(X^{.152-o(1)}\) primitive Dirichlet characters \(\chi\) with these properties.

- Their conductors \(q\mid HX\) satisfy \(q>X^{.530}\), \(2^{v_2(q)}>X^{.028}\), \(5^{v_5(q)}>X^{.240}\), and \(q\nmid H Q^{\lfloor .56k\rfloor}\).
- The multiplicities for \(L(s,\chi)\) and \(L(s,\chi\tau)\) differ at some point \(1/2\le\Re s<.906,\ |\Im s|\le C\log q\), with an absolute \(C\). A point absent from one zero set has multiplicity zero in that set.

Here \(\chi_4\) is the nonprincipal character modulo four, and \(\chi_5\) is the quadratic character modulo five. The three lists can differ, and a point can occur for several characters. The witness comes from a digit gap and the prime number theorem in the bottom-only model. A second probe below recovers the full genuine prime mass at height \(O(P\log X)\).

## A compact probe with a logarithmic-height cutoff

Use the common left endpoint \(Y=PZ\) for both endings and put \(u=\log(1+1/P)\), \(L=\log X\), \(J=\lceil 4L\rceil\), \(d=10^{-5}\). In the coordinate \(v=\log(n/Y)/u\), the interval \(0<v<1\) is precisely \(Y<n<Y+Z\). Convolve a test \(B_0\in C_c^\infty((d,1-d))\) with \(J\) uniform probability densities on \([-d/J,d/J]\) to obtain \(B_J\). Put \(f(n)=B_J(v)\), extended by zero. Its normalized main term is

\[
 m(f)=Z^{-1}\int f(x)\,dx=(Yu/Z)\int_0^1 B_J(v)e^{uv}\,dv .
\]

For \(0\le\beta\le1,\ s=\beta+i\gamma\), substitution gives exactly

\[
 {\widetilde f(s)\over Z}
 = {uY^s\over Z}\int B_0(v)e^{suv}\,dv
   \left({\sinh(sud/J)\over sud/J}\right)^J .
\]

The integral representation of \(\sinh z/z\) and the numerator bound \(|\sinh z|\le e^{|\Re z|}\) give the absolute estimate

\[
 \ll_{B_0} Y^{\beta-1}\min\left(1,{J\over d u|\gamma|}\right)^J .
\]

Take \(T=4J/(du)=O(PL)\). Above \(2^jT\) the last factor is at most \((4\cdot2^j)^{-J}\). Each primitive character has \(O(2^jT\log(q(2^jT+2)))\) zeros in that dyadic height range. There are \(\varphi(Z)\) primitive characters over all conductors dividing \(Z\) and each digital coefficient has modulus at most one. The entire absolute normalized tail is \(O(ZT\log(ZT)4^{-J})=o(1)\), uniformly in the stated prefix range. The same estimates hold for bounded linear combinations of fixed base tests, with coefficients allowed to depend on \(k,P\).

For a gap test choose \(B_0\ge0\) of integral one supported in \((.025,.05)\), and divide the resulting \(f\) by \(m(f)\) to obtain \(G\). The normalizing factor and its reciprocal are bounded. For a second base test choose a smooth plateau equal to one on \([.099,.9992]\) and supported compactly in \((d,1-d)\). Denote the resulting integer test by \(V\). All true linear coordinates \(x=(n_a-Y)/Z\) belong to \([.1,.9981]\) for large \(k\), by the certified digit bound \(99{,}798{,}117/(Q-1)<.9980\) and \(a/Z=o(1)\). The map \(v(x)=\log(1+x/P)/u\) satisfies \(v(x)\ge x\) by concavity and \(v'(x)\ge P/(P+1)\). Thus \(v(x)<.999\), and the convolution support \([-d,d]\) leaves the plateau identically one there. The gap test vanishes at every genuine endpoint. Set \(F=V-m(V)G\). Then \(m(G)=1,\ G(n_a)=0,\ m(F)=0,\ F(n_a)=1\), exactly for both endings. The digit extrema are documented in [Height-probes.md](Height-probes.md).

## The explicit formula for the moving probes

Write \(C_\chi(a)=\mathbb E\,\overline{\chi(a+HB)}\), \(q_0=H Q^{\lfloor.56k\rfloor}\). In the bottom-only comparison law the character coefficients agree at conductors dividing \(q_0\) and vanish at the others. The moving tests have uniformly bounded sup norms and total variation. In the coordinate \((n-Y)/Z\), their variation is supported on a fixed compact subinterval of \((0,1)\), uniformly for \(P\ge333\). On \(q\le X^{.4}\) partial summation of the uniform progression estimate gives the comparison and full small-conductor main terms and \(o(1)\) errors, since the interval lengths used are \(\gg Z\) and \(Y=X^{1+o(1)}\). For the comparison law's larger conductors, the coefficient estimates (3)–(4) of Bottom-primes.md and its two density-exponent inequalities apply unchanged. They use only \(|\widetilde f(\rho)|/Z\ll Y^{\beta-1}\) below \(T\), and the preceding convolution bound supplies the tail above \(T\). Now \(T=X^{o(1)}\), so both density exponents improve. Orthogonality and Möbius inversion impose exact primitive conductor. The induced-character corrections at \(2,5\), trivial zeros and higher prime powers retain their prior negligible bounds with no fixed top cells. In particular a full word has mass \(X^{-\alpha}\), \(\alpha=\log_Q|D|>.7659\), and there are at most \(X^{.5+o(1)}\) higher prime powers in the interval. The comparison expectation is \((5/2)m(f)+o(1)\). The difference formula for the full law has the minus sign of the explicit formula. [Thorner and Zaman, equations (2.1) and (3.2)](https://arxiv.org/pdf/2108.10878), [Bottom-primes.md](../A401163-round18/Bottom-primes.md), [Full-prime-spectrum.md](../A401163-round18/Full-prime-spectrum.md).

We may restrict to the conductors in the theorem by [Mixed-energy.md](Mixed-energy.md). In its split at \(t=\lceil\max(v_2(q),v_5(q))/16\rceil\), the remaining upper and lower words each have at least \(t-O(1)\) digits since \(q\mid H Q^k\). The normalized prime exponents of \(q\) still lie in the closed unit square up to \(O(1/k)\), and \(T=X^{o(1)}\) only decreases the density exponents. Thus the same strict bounds apply.

Put \(s=\log_X q,\ r=1-\beta,\ A=2.4001\), and write \(c_q=G(x,y)\) for the two-part coefficient gain (2) of Mixed-energy.md, with \(x=v_2(q)/(8k),y=v_5(q)/(8k)\). This gives \(|C_\chi(a)|\ll X^{-c_q+o(1)}\), and the previous one-parameter estimate gives \(\sum_{\chi\bmod q}|C_\chi(a)|^2\ll q^{1-.7659}\). For \(\beta\ge.5\) the sup-norm/density exponent is \((As-1)r-c_q\). The mixed-energy corner bound already removes \(0\le r\le.094\), even at a larger height. For \(\beta\le.401\), functional-equation reflection and Cauchy using the preceding second moment give exponent at most

\[
 .401-1+(1-.7659)/2 + (A/2)\cdot .401 <0 .
\]

All bins with \(r+c_q\le.152\) are negligible as well. They lie right of the critical line. On each of the four sectors cut out of the unit square by \(y=x/2,x,2x\), both \(s\) and \(c_q\) are affine up to the exact decimal logarithms in their coefficients. Clip each sector by the conductor lower bound and strips of width \(1/1000\) in the rational approximation to \(s\). At their vertices bound the exact \(s\) above by \(s_{\max}\) and exact \(c_q\) below by \(c_{\min}\), allowing \(10^{-6}\) outward on each for \(|\log_{10}2-.30103|<10^{-7}\) and \(\log_{10}5=1-\log_{10}2\). The explicit formula for \(G\) has at most the two coefficient errors in its one-prime energy terms plus the two errors in its half-size subtraction, each \(<10^{-7}\) on the unit square. Then the exponent at every point of the clipped polygon is bounded above by

\[
 (A s_{\max}-1)\max(0,.152-c_{\min})-c_{\min}.
\]

The rational certificate bounds its maximum by \(-.00048\). All estimates tolerate real-part bins of width \(1/L\) and endpoint errors \(O(1/k)\); for aspect ratios just beyond the unit square clamp each coordinate to one, using the Lipschitz dependence on both coordinates. The supplied cutoff \(s\ge.52999\) covers the rounding in the conductor lower bound. The calculation uses rational polygon clipping and enumerates no characters, zeros or digit words. [twist_separation_bounds.py](twist_separation_bounds.py)

Let \(z_\chi(f)\) be the sum of \(\widetilde f(\rho)/Z\) over actual nontrivial zeros of \(L(s,\chi)\) satisfying

\[
 .401<\Re\rho<.906,\qquad |\Im\rho|\le T,\qquad 1-\Re\rho+c_q>.152 .
\]

The reductions prove, for both endings and either probe,

\[
 \Re\sum_{q,\chi}^{*}C_\chi(a)z_\chi(f)
 =m(f)-\tfrac25\mathbb E[1_{\{n_a\ {\rm prime}\}}\log(n_a)f(n_a)]+o(1).
 \tag{1}
\]

The selected conductors and zero regions are identical on each quadratic-twist orbit. For \(F\) a fixed negative upper bound at unbounded \(g\) would prove H3. The original prefix gives \(T=O((\log X)^4)\). For any specified positive diverging \(\omega(L)\) one can choose \(g\to\infty\) with \(P\le\min(L^4,\omega(L))\) eventually, obtaining \(T=O(L\omega(L))\).

## Counting unequal zero multiplicities

On the surviving conductors, twisting by \(\tau\) preserves primitivity and acts as an involution. The digital coefficients satisfy \(C_{\chi\tau}(a)=\tau(a)C_\chi(a)\). The sign pairs for \((\chi_4,\chi_5)\) are \((-1,+1)\) at \(335511\) and \((+1,-1)\) at \(335513\). For each of the three twists choose an ending with \(\tau(a)=-1\). Its signed sum in (1) equals

\[
 \tfrac12\Re\sum_{q,\chi}^{*} C_\chi(a)
      \big(z_\chi(f)-z_{\chi\tau}(f)\big).
 \tag{2}
\]

For \(f=G\) equation (1) makes (2) equal \(1+o(1)\), unconditionally. Any character whose twisted zero multisets agree in the specified window contributes zero. Each remaining character's absolute contribution, including \(1/2\), is at most \(X^{-.152+o(1)}\). Indeed, the two multisets have \(O(T\log(qT))=X^{o(1)}\) zeros, and the coefficient times the absolute weight of each is \(O(X^{-r-c_q+o(1)})\). Hence at least \(X^{.152-o(1)}\) distinct primitive characters have a discrepancy. If a witness has real part below \(1/2\), reflect it by \(\rho\mapsto1-\bar\rho\). Both L-functions independently preserve multiplicity, so their difference persists at \(\Re\rho\in[.5,.599)\) with the same height. Take \(g=3\) for the unconditional theorem. Then \(P=333\) and \(T\ll L\ll\log q\).

For the prime-sensitive probe \(F\), the same signed difference equals \(-\frac25\mathbb E[1_{\{n_a\ {\rm prime}\}}\log n_a]+o(1)\). The count forced by the gap probe gives no sign for this second difference. Both use the same reachable digit law, conductors, twists and height cutoff.
