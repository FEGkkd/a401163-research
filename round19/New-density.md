# Prime asymptotics with the bottom 60 percent of blocks genuine

Let \(Q=10^8,\ H=10^6,\ X=Q^k,\ L=\log X,\ b=\lfloor .600k\rfloor,\ 0\le h\le\lfloor .002k\rfloor\), with the dictionary \(D\), ending \(a\in\{335511,335513\}\) and prefix \(P_k\asymp k^3\) of round eighteen. Fix **any** top \(h\) blocks. Of the remaining \(m=k-h\) blocks, draw the lowest \(b\) independently from \(D\), and the middle \(m-b\) independently from all \(Q\) letters. Put \(Z=HQ^m\), let \(Y\) be the left endpoint determined by this top word and ending, and let \(f(n)=W((n-Y)/Z)\) for fixed real smooth \(W\) supported compactly in \((0,1)\); write \(I=\int W\), \(\vartheta(n)=1_{\mathrm{prime}}(n)\log n\). Positions count from zero at the lowest digit.

For any function \(g\) of the genuine positions \(\lceil .300k\rceil+2,\ldots,b-1\), with \(|g|\le1,\ \gamma=\mathbb E g,\ \beta=\Pr(g\ne0)\), one has, uniformly in the choices of \(g,h,\mathrm{top},a\),

    (2/5) E[g ϑ(n) f(n)] = γ I + O_W(β exp(−c L^{1/5}) + X^{−.000005}).       (1)

In particular \(g=1\) and any nonnegative \(W\) of positive integral give primes for every fixed **genuine** top cell and for each ending, for all sufficiently large \(k\). At maximal \(h\) this leaves \(.398k+O(1)\) unrestricted middle positions. For any fixed top cell and tolerance \(\epsilon>0\), all but \(O_{\epsilon,W}(X^{-.000005})\) of the exact strings on the indicated upper portion of the bottom satisfy the corresponding conditional prime-log estimate to tolerance \(\epsilon\) for both endings. Choose \(g\) to indicate the set of strings exceeding the tolerance in each sign and ending; the exponential term in (1) then carries the exceptional proportion. No intersection over all top cells is taken.

For the original full genuine law, the same estimates discard, in absolute total, **every** conductor \(q\le X^{.600}\) in the original high-conductor zero sum \(K\) from round eighteen.

## Zero counts and digital bounds

Fix \(\delta=.00201,\ T=X^\delta\). Since every conductor divides a product of powers of 2 and 5, it is \(T\)-smooth for all sufficiently large \(k\). For \(0<r<1/2\), the classical bound (1.5) and the smooth-modulus conclusion of Theorem 1.2 in the v2 preprint of Chen, Gupta and Li bound the number of zeros with \(\Re\rho\ge1-r,\ |\Im\rho|\le T\), summed over characters modulo \(q\), by \((qT)^{D(r)+o(1)}\), where

    D(r) = min(3r/(2−3r), 30r/13).

These two branches meet at \(r_b=7/30\). The first is convex on \([0,r_b]\), the second is linear. Only the density bounds at fixed interior values of \(r\) are needed. [Chen, Gupta and Li, pp. 2–3, equation (1.5) and Theorem 1.2](https://arxiv.org/pdf/2507.08296v2)

For \(q=2^A5^B\) write \(x=A/(8k), y=B/(8k), s=\log_X q\). Use the real logarithms and the energy \(E(x,y)\), split gain \(G(x,y)\), and masked coefficients \(C_\chi=\mathbb E[g\,\overline{\chi(a+Hw)}]\) in the notation of [Mixed-energy.md](Mixed-energy.md). Here \(w\) is the word made of the genuine bottom \(b\) letters, computed modulo \(HQ^b\). The two bounds for the masked model are

    ∑χ mod q |Cχ|² ≪ X^{s−E(x,y)},          |Cχ| ≪ X^{−G(x,y)}    (χ primitive).

For the first, the magnitude of the signed mass of each class is at most its unweighted mass, so the same collision estimate follows by orthogonality. For the second, split at \(t=\lceil\max(A,B)/16\rceil\). For \(q\mid HQ^b\), \(2t\le b+3\) and \(t\le\lceil .300k\rceil+1\). The mask depends only on the high word, whose weighted class masses are dominated in modulus by its unweighted masses. The Parseval bound on its additive transform follows unchanged. The low word remains independent and unweighted. The fixed extension of at most three word positions is covered by the bounded-exponent convention in Mixed-energy.md. In the original full law \(g=1,\ q\mid Z\) and \(2t\le m+3\) give the same bounds, including highly unbalanced conductors.

Write \(V=s-E(x,y)\). For zeros of real part \(1-r\) the individual-coefficient and second-moment exponents for absolute total contribution after normalization by \(Z\) are

    A(r) = (s+δ)D(r)−r−G,           B(r) = −r + (V+δ+(s+δ)D(r))/2.              (2)

The latter uses Cauchy on per-character zero counts with maximum \(O(T\log X)\). For all \(\Re\rho\le.51\) the trivial per-character count instead gives exponent at most \(-.49+(s+V)/2+\delta\).

## The small positive numerical margin at 60 percent

The rational checker covers \(.39999\le s_0\le.60001\), allowing all aspects \(0\le x,y\le1\). Here \(s_0=.30103x+.69897y\) approximates \(s\). This padding covers all \(.40\le s\le .600+\log_X H\) for sufficiently large \(k\). By the rational logarithm proof in mixed_energy.py, replacing the true logs by these decimals changes each exponent by less than \(10^{-6}\). The quantities used in (2) include \(\delta\) in both the conductor-height term and the per-character count.

Cut the unit square into squares of side \(1/25\), split along \(y=x/2,x,2x\), and intersect each polygon with a conductor strip. On each resulting polygon \(s,V,G\) are affine. At every vertex check \(A(0), A(r_*), B(r_*), B(r_b)\) for a single switching point \(r_*\le r_b\) chosen for the whole polygon. Convexity below \(r_b\) makes these endpoint checks sufficient throughout the first two respective intervals. Above \(r_b\), \(B'(r)=-1+15(s+\delta)/13<0\). For \(\Re\rho\le.51\) the trivial exponent is below \(-.1\) in both strips. Exact rational arithmetic gives the following maxima over the checked right-half exponents.

| Rational conductor strip | Polygons | Largest exponent, rounded |
|---|---:|---:|
| \([.39999,.53001]\) | 187 | \(-.0252425653\) |
| \([.52999,.60001]\) | 117 | \(-.0000148551\) |

To use only density estimates at fixed \(\sigma\in(1/2,1)\), use bins of width at most \(10^{-7}\) in \(r\) on \([0,.49]\), adding the finite list of switching points and \(7/30\) as endpoints. Use the positive upper endpoint of a bin for its density and the lower endpoint for \(X^{-r}\). Equivalently this costs at most \(10^{-7}\) over evaluating (2) at the upper endpoint. The finite number of density estimates allows their \(o(1)\) exponents to be absorbed uniformly. The smallest surviving margin covers this loss, the logarithm approximation, all \(O(1/k)\) rounding and polylogarithmically many conductors, with room for a final \(O(X^{-.000005})\) bound.

    python -B A401163-round19/new_density.py

## Recovering prime expectations

Modulo \(M_b=HQ^b\) the projected word has the law of its genuine bottom residue followed by a uniform lift. Its prime expectation under character orthogonality has normalization \((5/2)/Z\), as in round eighteen. For \(q\le X^{.40}\) apply the same uniform reduced-class prime number theorem and divisor inversion. The total mass of the mask in absolute value is at most \(\beta\), so this gives the main term \(\gamma I\) with error \(O_W(\beta e^{-cL^{1/5}})\). For \(X^{.40}<q\mid M_b\) the preceding absolute estimates apply. Switching from induced to primitive sums costs \(O_W(M_b L/Z)\) in total. The large-height tail and trivial zeros are negligible by the smooth Mellin bound of round eighteen, uniformly for the same top cell lengths. Prime powers of exponent at least two have at most \(X^{.5+o(1)}\) possible values, each of probability at most \(|D|^{-b}Q^{-(m-b)}\), so their log mass is \(O(X^{-.35})\). These estimates prove (1). [Round-eighteen normalization and small-conductor proof](../A401163-round18/Bottom-primes.md)

For the original full \(K\), use (2) directly, with the unmasked full coefficients. Its conductor range begins above \(X^{.49}\), inside the two certified strips. This argument removes the indicated conductors regardless of how many genuine words contain primes. In (1) the unrestricted middle still prevents a conclusion about primes on fully genuine words.
