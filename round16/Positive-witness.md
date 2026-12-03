# A positive Möbius contribution on the genuine endpoints

Keep the original cutoff $U=X^{.17}$ and put $z_0=.085$, $t_1=.0851$, $D_0=.2118$. All exponents are taken to base $X$. The notation $A$ counts the two actual round-six endpoint incidences, with $N$ possible words per endpoint. We prove an unconditional lower bound $cN$ for the part of the original *uncentered genuine* bilinear sum carried by a specified positive-sign row family, with $c>0$ fixed. In particular the signed arithmetic here survives averaging over lengths. This does not assert a saving of $cN$ beyond the full lower threshold $-5N$.

## True rough sites with two prescribed small primes

Mark an unordered pair of distinct primes $p,q\in(X^{z_0},X^{t_1}]$ at a site $n=n_i(s)$, and require that $pq\mid n$ and that $n/(pq)$ have no prime factor $\le X^{z_0}$. These conditions make $n$ itself $X^{z_0}$-rough. A single fixed endpoint has expected divisibility density $1/d$ for every $(d,10)=1$; all its values are units at 2 and 5. On imposing $pq$, sieving $n/(pq)$ by $h$ uses the modulus $pqh$, including any repeated tag prime. Relative to the mass $N/(pq)$, the density is still $1/h$ at the allowed squarefree moduli. The weighted Type I discrepancy of rounds two and nine, at a fixed level strictly between $.382$ and $\alpha/2$, applies to these endpoints; their translations only enter as phases of modulus one. It covers nonsquarefree moduli, using the all-residue, divisor-weighted formulation. After summing over $p,q$ a modulus has at most a fixed divisor-power number of representations.

Use the lower linear sieve on the residual with level $X^{D_0}$. All moduli are $\le X^{2t_1+D_0}=X^{.382}$. The sieve parameter $D_0/z_0$ lies between two and four. The density product over eligible primes through $X^{z_0}$ is $(1+o(1))(H/\phi(H)) e^{-\gamma}/(z_0L)$. The lower function is $2e^\gamma\log(s-1)/s$. Summing the resulting lower main terms for both endpoints gives at least
$$
\left(C_{\rm low}+o(1)\right)\frac{5N}{L}\,H_0,\qquad
C_{\rm low}=\frac{2}{D_0}\log\frac{D_0-z_0}{z_0},\qquad
H_0=\tfrac12\log^2(t_1/z_0)>0.
$$
Here $5=2H/\phi(H)$ and $H_0$ is the limiting reciprocal mass of the unordered mark pairs. The fixed sieve margin, linear sieve product bound by Mertens, and the summed discrepancy justify this lower bound after marking; no pointwise lower asymptotic for each tag is required. [Ford, linear sieve](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf)

Squareful sites in this family can be discarded at $o(N/L)$ cost including their tag multiplicities, which are bounded because all tags exceed $X^{.085}$. For $b>X^{.085}$ prime, $b^2\le X$, the last $\lfloor\log_Q b^2\rfloor$ blocks give $O_D(N (b^2)^{-\alpha})$ true sites divisible by $b^2$; $H$ is a unit modulo $b$. Summation over all integers $b>X^{.085}$ loses only a power-small fraction. For $b^2>X$ there is at most one word per endpoint and $b\le X^{1/2+o(1)}$; this is also power small compared with $N$. There are no smaller square factors on the retained rough sites.

## Subtract the rows lacking a large complementary prime

Choose $v=.17$ (or the slightly stronger $v=.175$). If every prime of the remaining squarefree $n/(pq)$ is at most $X^v$, there must be at least five distinct primes in that residual. Indeed its size exceeds $X^{1-2t_1}$ and $4v<1-2t_1$. All five exceed $X^{z_0}$. Mark each possible such prime $\ell$, divide the gross upper bound by 5, and relax away all conditions on the quotient except roughness through $W=X^{(D_0-w)/2}$, $w=\log_X\ell$. This is valid because $W<X^{z_0}$ even at the smallest $w=z_0$. For each fixed $p,q,\ell$ the one-dimensional Selberg square of support $W$ has discrepancy moduli at most $pq\ell W^2\le X^{.382}$. Its local density is $1/s$ on eligible squarefree sieve moduli, also at the tag primes when divisibility imposes higher valuations. Its denominator is
$$
\sum_{d\le W,\,(d,10)=1} \frac{\mu^2(d)}{\phi(d)}
=\frac{\phi(H)}{H}\log W+O(1).
$$
This follows by convolution with the harmonic sequence, whose remaining Euler product is absolutely convergent with a finite first log moment. Equivalently this is the usual dimension-one Selberg denominator. Since $D_0-w\ge D_0-v>0$ uniformly, its inverse is $(H/\phi(H))(2+o(1))/((D_0-w)L)$ uniformly. Regrouping the squared sieve errors over the three original marks and the least common multiple of the two sieve divisors costs only a fixed divisor-power weight. Prime harmonic summation then bounds the unwanted marked incidences by
$$
(C_{\rm bad}(v)+o(1))\frac{5N}{L}\,H_0,\quad
C_{\rm bad}(v)=\frac15\int_{z_0}^v\frac{2\,dw}{w(D_0-w)}
=\frac{2}{5D_0}\log\frac{v(D_0-z_0)}{z_0(D_0-v)} .
$$
The strict inequality $C_{\rm low}>C_{\rm bad}(v)$ is equivalent to $((D_0-z_0)/z_0)^4>v/(D_0-v)$. At $v=.175$ the left side exceeds $(149/100)^4>49/10$, while the right side is $1750/368<48/10$. The same strict comparison follows at $.17$. Thus the marked sites with some complementary prime $m>X^{.175}$ have a positive lower coefficient. Each genuine endpoint incidence has at most $\binom{12}{2}=66$ possible unordered tags here at large $k$, by its size $X^{1+o(1)}$. Dividing by 66 passes from marked to unmarked incidences.

## Exact sign of each large-prime term on the retained sites

Write $j$ for the number of prime factors of a retained $n$ that are $\le U$. It satisfies $j\ge2$ and $n$ is squarefree with all its factors $>\sqrt U$. For every prime $m\mid n$ with $m>U$, its complement $r=n/m$ exceeds $U$ because it still contains $pq>U$. The divisors of $r$ at most $U$ consist exactly of 1 and the $j$ individual small primes; two such primes have product $>U$. Therefore
$$
c_U(r)=-\sum_{d\mid r,d\le U}\mu(d)=j-1\ge1 .
$$
No higher prime-power value of $m$ occurs on this squarefree family. Each retained site contributes at least $.175L$ from primes $m>X^{.175}$ alone, and every additional large-prime term on that site has the same sign. For example, with $v=.175$, a valid fixed lower coefficient for all sufficiently large lengths is
$$
c=\frac{5v H_0}{132}\left(C_{\rm low}-C_{\rm bad}(v)\right)>0
$$
in units of $N$. This derives genuine positive mass from the eligible factor sizes and the Möbius signs, without assuming prime endpoints. The companion flat sum can be separated globally or by deterministic factor rectangles. This particular witness family was selected using the row factorization; its restricted flat sum need not be negligible. Furthermore the bound does not force its prime $m$ above the complete removable horizontal Type I strip. Other rows in the same bands may have negative sign, and neither the net global improvement above $-5N$ nor an H3 consequence follows here.
