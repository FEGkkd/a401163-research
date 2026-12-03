# Primes with the bottom 56 percent of endpoint blocks drawn from the genuine dictionary

Let \(Q=10^8,\ H=10^6,\ D\) be the round-two dictionary of eight-digit words, \(L=\log X,\ X=Q^k,\ \alpha=\log_Q|D|\). Fix either ending \(a=335511,335513\). Round six uses \(n(w)=H(P_kX+w)+a\) with \(P_k\asymp k^3\). Positions are numbered upwards from the least significant base-\(Q\) block of \(w\), starting at zero. Let

\[
b=\lfloor .56k\rfloor,\quad j=\lfloor .54k\rfloor,\quad
0\le h\le\lfloor .002k\rfloor .
\]

Fix the top \(h\) blocks of \(w\) to any one word in \(\{0,\ldots,Q-1\}^h\). The bottom \(b\) blocks are independently uniform in \(D\), and the remaining \(k-h-b\) blocks are uniformly unrestricted. Write \(\mathbb E\) for this product law and \(v'\) for blocks in \([j,b)\). Its distribution is uniform on \(D^{b-j}\). The theorem allows every top choice, including \(h=0\). The truncated interval \(v'\) overlaps the larger interior in round seventeen.

**Theorem.** Let \(I=[Y,Y+Z)\) be the real interval corresponding to the fixed top word, with left endpoint \(Y=H(P_kX+U)+a\), where \(U\) is that top word shifted to the top of a \(k\)-block string, and \(Z=H Q^{k-h}\). Fix any real smooth function \(W\) compactly supported in \((0,1)\). Put \(f(n)=W((n-Y)/Z)\). For \(|g(v')|\le1\) write \(\gamma=\mathbb E g,\ \beta=\Pr(g\ne0)\), and \(\vartheta(n)=1_{\{n\ {\rm prime}\}}\log n\). Uniformly in \(g,h,U,a\),

\[
\mathbb E[g(v')\vartheta(n(w)) f(n(w))]
=\frac H{\varphi(H)}
 \left(\gamma\int_0^1 W(x)\,dx
       +O_W(\beta e^{-c L^{1/5}})+O_W(\sqrt{\beta}\,X^{-.0008})\right).
\tag{1}
\]

Here \(k\) is sufficiently large, with absolute \(c>0\). In particular every top cell has primes with the genuine bottom dictionary for both endings, counted separately. For any fixed positive tolerance, outside an \(O_W(X^{-.0016})\) fraction of exact \(v'\) (constant also depending on tolerance), the conditional smoothed prime log mass is within that tolerance of \((H/\varphi(H))\int W\), for each ending. The exceptional set may depend on the fixed top cell. Taking \(W\ge0\) with \(\int W>0\) gives a positive lower bound on the unsmoothed prime log mass in every one of these good cells. The unconstrained middle blocks are outside the reachability certificate.

## Digital concentration

The round-two binary certificate records parent, child, cut mask in little-endian records of types unsigned 32-bit, unsigned 32-bit, unsigned 8-bit. Its archived verifier checks every parent witness and every child’s distinctness. Take the children with at least eight decimal digits, all strictly below \(Q\). Their number is \(1,340,594\). Reindexing that table gives maximum counts \(13,503\) modulo \(256\) (attained at 253) and \(19\) modulo \(390,625\) (attained at 96,723). The maximum modulo \(Q\) is one. The accompanying Python checker verifies the binary SHA-256, uniqueness of the eight-digit entries, both maxima and the exact integer inequalities

\[
.7659<\alpha<.77,\qquad
(\operatorname{maxcount}(m)/|D|)^{100}\,m^{77}<1
\quad(m=2^8,5^8).
\]

The input member is \(\mathtt{round2/edges8.bin}\), SHA-256 \(\mathtt{1c46cc263f643e623826f713cd87dd6c0733ded61090584ee481992a7a1c111f}\), in the existing archive \(\mathtt{A401163\text{-}round2/A401163\text{-}round2\text{-}results.zip}\). Replay from the parent directory with

    python A401163-round18/digit_occupancy.py A401163-round2/A401163-round2-results.zip

For \(B\) the value of a uniform \(m\)-block word from \(D^m\), these counts imply

\[
\max_r\Pr(B\equiv r\bmod d)\ll d^{-\alpha}\qquad (d\mid Q^m).
\tag{2}
\]

Indeed, if \(d_1=(d,Q)\), the lowest block must occupy one prescribed class modulo \(d_1\). Given that block, the remaining number occupies one class modulo \(d/d_1\), since \((Q/d_1,d/d_1)=1\). Iterate. At each stage where both exponents are either zero or full, the required digit occupancy is at most \(d_1^{-\alpha}\). Each prime exponent can have a final partial block at most once, so at most two stages cost the fixed factor \(Q^\alpha\) each. Formula (2) continues to hold at a fixed constant cost if \(d\mid Q^{m+C}\) for fixed \(C\), by replacing \(d\) by \((d,Q^m)\). Multiplication by \(H\) and addition of a constant cost at most \(H^\alpha\) for these upper bounds, by dividing the modulus by \((d,H)\).

## Multiplicative character bounds

Set \(M=H Q^b\) and let \(\nu(r)=\mathbb E_B[g(v')1_{\{a+HB\equiv r\bmod M\}}]\) for \(B\) uniform on \(D^b\). All residues are units and the positive measure obtained on replacing \(g\) by \(1\) is denoted by \(\nu_0\). For \(\chi\bmod q\) with \(q\mid M\) write \(C_\chi=\sum_r\nu(r)\overline{\chi(r)}\). Its modulus is unchanged by simultaneously conjugating the mask and the character. The total variation of \(\nu\) is at most \(\beta\). Projecting onto classes modulo \(q\), (2) and multiplicative character orthogonality give

\[
\sum_{\chi\bmod q}|C_\chi|^2\le
\varphi(q)\max_r\nu_0(r\bmod q)\,\beta
\ll \beta q^{1-\alpha}.
\tag{3}
\]

For primitive \(\chi\) of conductor \(q=2^A5^C> X^{.4}\), put
\[
t=\lceil\max(A,C)/16\rceil,\quad K=H Q^t,\quad d=q/(q,K).
\]
Then \(q\mid K^2,\ d\mid Q^t,\ 2t\le b+3\), and \(t<j\) for large \(k\). Write \(B=x+Q^t z,\ r_x=a+Hx\). Both \(x\) and \(z\) consist of independent blocks and the mask depends only on \(z\). The map \(m\mapsto 1+Km\bmod q\) is an injective additive homomorphism from \(\mathbb Z/d\mathbb Z\) to the units: the cross term vanishes modulo \(q\). Its restriction under \(\chi\) is \(e(c_0m/d)\) with \((c_0,d)=1\). In detail, if a prime \(p\mid(c_0,d)\), its unique order-\(p\) subgroup generated by \(1+K d/p\) lies in the kernel of \(\chi\). This subgroup equals the kernel of reduction of the units from \(q\) to \(q/p\): \(K d/p=(q/p)(K/(q,K))\), the latter multiplier is a unit at \(p\), and the \(p\)-exponent of \(q\) is at least two because \(p\mid d\) and \(p\mid K\). The kernel has order \(p\). This would make \(\chi\) imprimitive.

Consequently \(\chi(r_x+Kz)=\chi(r_x)e(c_0 r_x^{-1}z/d)\). By (2) the distribution of \(c_0 r_x^{-1}\bmod d\) has largest atom \(O(d^{-\alpha})\). The signed \(z\)-distribution modulo \(d\) has total variation at most \(\beta\), with each absolute mass bounded by \(O(d^{-\alpha})\). Here \(b-t\ge t-3\) suffices by the extended form of (2). Its **unnormalized** additive Fourier transform \(F_z\) therefore satisfies \(\sum_{\xi\bmod d}|F_z(\xi)|^2\ll\beta d^{1-\alpha}\). Cauchy over \(x\) now gives

\[
 |C_\chi|\ll\sqrt\beta\,d^{1/2-\alpha},\qquad
 \log_X d\ge\log_X q-.28-O(1/k).
\tag{4}
\]

The last inequality follows from \(d\ge q/K,\ K\ll X^{.28}\).

## Primes in the interval

The analytic inputs from Thorner and Zaman are their fixed-modulus zero density estimate (2.1) and their uniform prime number theorem (3.2) for moduli of bounded radical. All projected moduli have radical dividing 10. [Thorner and Zaman, *Refinements to the prime number theorem for arithmetic progressions*](https://arxiv.org/pdf/2108.10878)

Consider

\[
S=\varphi(M)\sum_r\nu(r)\sum_{\substack{n\equiv r\bmod M}}\Lambda(n)f(n).
\]

By orthogonality this is \(\sum_{\chi\bmod M}C_\chi\sum_n\chi(n)\Lambda(n)f(n)\), where the coefficient uses the conjugate character as above. The geometric normalization is exact:

\[
\mathbb E[g(v')\Lambda(n(w)) f(n(w))]
=\frac{M}{\varphi(M)Z}\,S,\qquad \frac{M}{\varphi(M)}=\frac H{\varphi(H)}.
\tag{5}
\]

Indeed each permitted residue has \(Z/M=Q^{k-h-b}\) possible terms from the unrestricted middle. Group characters modulo \(M\) by their exact conductor \(q\mid M\). In all orthogonality computations impose \((n,10)=1\). This leaves the original sums unchanged.

**Small conductors \(q\le X^{.4}\).** For each \(q'\mid q\), summing all characters modulo \(q'\) gives

\[
\varphi(q')\sum_{r\bmod q'}\nu(r\bmod q')
\sum_{\substack{n\equiv r\bmod q'\\(n,10)=1}}\Lambda(n)f(n).
\tag{6}
\]

For every reduced class the inner sum is
\[
 \frac Z{\varphi(q')}\Big(\int W+O_W(e^{-c' L^{1/5}})\Big).
\tag{7}
\]
To check (3.2), partial summation from \(Y\) uses \([Y,Y+uZ]\) with \(u\) in the support of \(W'\), a compact subset of \((0,1)\). Each length is \(\gg_W X^{.998}\) and its ratio to \(\varphi(q')\) exceeds \(Y^{7/12+\epsilon}\) for fixed small \(\epsilon>0\). Both heights are \(X^{1+o(1)}\). With \(d(q')\le10\), the exponential in (3.2) is bounded by \(e^{-c'L^{1/5}}\). For the bounded exceptional range of small moduli to which the printed (3.2) does not apply, enlarge each to a fixed multiple of sufficiently high \(2\)- and \(5\)-power with radical 10, sum over the reduced lifts, and ignore the possible primes 2 and 5. The conversion from prime log to \(\Lambda\) costs at most \(O(Y^{1/2}\log^2 Y)\) per class, absorbed since \(Z/\varphi(q')\ge X^{.598+o(1)}\).

Since the total variation after projection is at most \(\beta\), (6) equals \(Z\gamma\int W+O_W(Z\beta e^{-c'L^{1/5}})\) uniformly. The expression for *exactly* primitive conductor \(q\) is the divisor Möbius inversion of the all-character expression (6). To see this directly, on units \(n,r\) modulo \(M\), every induced character agrees with its unique primitive character. Thus (6) is the sum of exact conductor contributions for all divisors of \(q'\). Its main terms cancel for \(q>1\); the \(q=1\) term survives once. There are \(O((1+\log M)^2)\) divisors of \(M\), and their total number of divisors grows at most as a fixed power of \(L\). All small conductors together give \(Z\gamma\int W+O_W(Z\beta e^{-cL^{1/5}})\), after decreasing \(c\).

**Large conductors \(X^{.4}<q\mid M\).** In exact-conductor sums replace induced characters by their primitive representatives. They differ only at the powers of 2 or 5 in the \(\Lambda\) sum. Each individual correction is \(O_W(L)\), and \(|C_\chi|\le\beta\), so the total error divided by \(Z\) is \(O_W(M\beta L/Z)\).

For primitive nonprincipal \(\chi\), the smoothed explicit formula is \(\sum_n\chi(n)\Lambda(n) f(n)=-\sum_\rho \widetilde f(\rho)\) up to the trivial-zero terms, where \(\widetilde f(s)=\int_0^\infty f(x)x^{s-1}\,dx\), and zeros are counted with multiplicity. This follows by shifting the Mellin integral for \(-L'/L\); there is no principal pole in this range. Trivial zeros contribute \(O_W(Z/Y)\) per character since \(Y>1\), including the possible zero at 0. For \(0\le\sigma\le1\) and fixed \(J\), integration by parts in \(\log x\) gives

\[
 |\widetilde f(\sigma+i\tau)|\ll_{W,J}
 ZY^{\sigma-1}\left(1+\frac{|\tau|Z}{Y}\right)^{-J}.
\]

Use \(T=X^\delta,\ \delta=.00201\). Since \(Y/Z\le X^{.002+o(1)}\), \(J=200000\) makes the total from \(|\Im\rho|>T\) negligible: in each dyadic height bin per character there are \(O(T' \log(q(T'+2)))\) zeros, and \(\sum_{\chi\bmod M}|C_\chi|\le M\beta\). After division by \(Z\) the total is \(O_W(\beta X^{-1})\) for large \(X\). The same local zero count gives \(O(T\log(qT))\) zeros up to \(T\) for any one primitive character.

Write \(s=\log_X q,\ r=1-\sigma\). For \(.5\le\sigma\le1\), (2.1) with \(A=2.4001\) gives a total of \(O((qT)^{Ar})\) zeros with real part at least \(\sigma\), summed over characters modulo \(q\). Split real parts in bins of width at most \(1/L\). Formula (4), allowing all zeros in the bin, bounds its contribution divided by \(Z\) by \(\sqrt\beta X^{E_\infty+o(1)}\), with

\[
 E_\infty=(A(s+\delta)-1)r-(\alpha-1/2)(s-.28).
\]

Alternatively apply Cauchy to the per-character zero counts and (3). The sum of the squares of the counts is at most the maximal count \(O(T\log(qT))\) times the total count. The resulting exponent is

\[
 E_2=-r+(1-\alpha)s/2+
 \{\delta+A(s+\delta)r\}/2 .
\]

For \(0\le r\le 5/24\), \(E_\infty<-.0012+o(1)\); for \(5/24\le r\le1/2\), \(E_2<-.0012+o(1)\). Both are affine in each variable separately on the respective rectangle \(.4\le s\le .56\), so the corner checks suffice. The checker proves each inequality with rational \(\alpha=.7659\) in the adverse direction. The \(O(1/k)\) enlargement from \(H\) does not affect the conclusion. For zeros left of \(1/2\), (3) gives \(\sum_\chi |C_\chi|\ll\sqrt\beta\, q^{1-\alpha/2}\). Even allowing \(O(TL)\) zeros per character gives exponent \(-1/2+.56(1-\alpha/2)+\delta<-.15\). Summing over bins and the \(O(L^2)\) divisors costs a power of \(L\). This proves the \(\sqrt\beta X^{-.0008}\) error for the large-conductor portion of \(S/Z\).

Finally, prime powers of exponent at least two can be removed from (5). There are \(O(\sqrt Y\log Y)\) such integers up to \(Y+Z\). Each residue has \(|\nu(r)|\le\min(\beta,|D|^{-b})\le\sqrt\beta\, |D|^{-b/2}\), since \(a+HB\bmod M\) identifies an exact bottom word. Their total contribution to the normalized expectation is \(O_W(\sqrt\beta\,Y^{1/2}L^2 (M/Z)|D|^{-b/2})=O_W(\sqrt\beta X^{-.14})\). This gives (1).

For the exceptional-set conclusion, use the indicator of the set of \(v'\) whose conditional mass exceeds the flat main term by the fixed tolerance. Its left-hand deviation is at least tolerance times \(\beta\); apply (1). Repeat for the opposite deviation and for the other ending. Both signs and both endings cost only fixed constants.

For any fixed \(h\le\lfloor .002k\rfloor\), there are \(|D|^h\le X^{.002\alpha}\) possible **genuine** top words. Taking their union of exceptions leaves a common set of good \(v'\) for all these top words and both endings. The exceptional fraction is \(O_W(X^{-.0016+.002\alpha})=O_W(X^{-.00006})\) at fixed tolerance. A union over all allowed values of \(h\) keeps the same last bound, since \(\sum_{h\le h_{\max}}|D|^h\ll |D|^{h_{\max}}\).

**Uniform internal prescriptions.** Inside \([j,b)\) one may choose up to \(\lfloor .002k\rfloor\) positions and fix each to any prescribed letter of \(D\). Every such exact prescription has asymptotically flat smoothed mass, conditional on the prescription, still uniformly in the prescribed top cell. Indeed its mass is \(\beta=|D|^{-\#\mathrm{positions}}\ge X^{-.002\alpha}\), and \(X^{-.0008}/\sqrt\beta\le X^{-.0008+.001\alpha}=o(1)\) since \(\alpha<.77\). The same result holds for arbitrary chosen positions between \(\lceil .28k\rceil+2\) and \(b-1\). In the proof the only use of the location of the mask was its independence from the lowest \(t\) digits for every large conductor, and \(t\le\lceil .28k\rceil+2\).
