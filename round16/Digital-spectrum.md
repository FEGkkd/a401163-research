# Which digital frequencies can carry the signed Type II deficit?

Keep the original round-six endpoints $n_i(s)=H(PX+s)+a_i$, $0\le s<X=Q^k$, $H=10^6$, $P\asymp k^3$, $Q=10^8$. Write $L=\log X$, $N=|D|^k=X^\alpha$, $U=X^{.17}$ and $e(x)=\exp(2\pi i x)$. Let
$$
F(h)=N^{-1}\sum_{s\in D^k}e(hs/X)
     =\prod_{j<k} f(Q^jh/X),\qquad
f(t)=|D|^{-1}\sum_{d\in D} e(dt).
$$
Work on any dyadic $R<r\le2R$, $M<m\le2M$, intersected with $r,m>U$; end intervals may be truncated. Only $RM\asymp XP$ up to fixed constants can occur. Let $K_i(s)$ be the sum of $c_U(r)\Lambda(m)$ over this rectangle with $rm=n_i(s)$, and use the unnormalized transform $\widehat K_i(h)=\sum_{s<X}K_i(s)e(-hs/X)$. Fourier inversion gives this rectangle's exact centered contribution divided by $N$ as
$$
X^{-1}\sum_{i=0,1}\sum_{0<h<X}F(h)\widehat K_i(h).
$$
The constant mode cancels against the flat mass exactly, even when the uncentered flat sum is nonzero. The estimates below are uniform in the dyadic box. Polylogarithmically many boxes may be summed.

**Result.** For each fixed $0<a<1/2$ and $\delta>0$, all modes with either $|F(h)|\ge\exp(-L^a)$ or $|F(h)|\le X^{-1/2-\delta}$ together contribute $o_A(N L^{-A})$ to the signed sum for every fixed $A$. The estimates bound the sum of the absolute frequency contributions on those sets. They apply before averaging lengths. They use the actual digit weights on the full word and the actual Möbius coefficient. They give no sign on the remaining intermediate spectrum.

### Arithmetic transform on one box

Impose $rm\equiv a_i\bmod H$ by the $H$ additive characters. Apart from unit phases, $\widehat K_i(h)$ is an average of $H$ sums
$$
S(\xi)=\sum_{r\asymp R,\,m\asymp M} c_U(r)\Lambda(m)e(\xi rm)
            1_{rm\in I_i}
$$
where $I_i$ is the endpoint interval of length $HX$, and $\xi=(j-h/X)/H$, $j\bmod H$. Two independent bounds are needed.

1. If $(u,q)=1$, $|\xi-u/q|\le q^{-2}$, then
$$
|S(\xi)|\ll RM\,L^C(1/R+1/M+1/q+q/(RM))^{1/2}
$$
for an absolute $C$ in the ranges used ($q\ll X$). Indeed $\sum_{r\asymp R}|c_U(r)|^2\ll R L^3$ by $|c_U|\le\tau$, and $|\Lambda(m)|\ll L$. Apply Cauchy in $r$ and expand the two sums in $m$. For each pair the allowed $r$ form an interval, so the off-diagonal sum over $r$ is bounded by $\min(O(R),O(1/\|(m'-m)\xi\|))$. The elementary spacing bound for the sum of these minima for $1\le m'-m\ll M$ is $O((M/q+1)(R+q\log(2q)))$. Partition into stretches of length at most $q/2$ and compare distinct residues mod $q$. The diagonal is $O(MR)$ before restoring the outer factors. This proof needs no smoothing at the box edges.

2. At every $\xi$ we also have $|S(\xi)|\ll_A RM L^{-A}$. Open $r=\ell d$, $d>U$, with coefficient $\mu(d)$. For fixed $m,\ell$ the interval of $d$ has upper endpoint $y\le 2R/\ell$ and lower cutoff at least $U$. Davenport's uniform Möbius exponential-sum estimate on the two interval endpoints gives $O_A((R/\ell)L^{-A})$, since each nonempty upper endpoint is at least $U=X^{.17}$; any endpoint rounding costs can be absorbed. Summing $\ell$ harmonically and $|\Lambda(m)|$ costs only logarithmic powers. This proves, for example, negligibility of any projected multiplier whose normalized Fourier $\ell^1$ norm is only a fixed power of $L$. A fixed number of arbitrary prescribed digit tests has such a multiplier: a single base-$Q$ digit condition is a union of at most $Q$ intervals per period, each with Fourier $\ell^1=O(\log X)$; for finitely many tests multiply these bounds. The constants may depend on the tests. [Green and Tao, discussion of Davenport's estimate](https://arxiv.org/abs/0807.1725)

### Counting and locating large peaks of the genuine word transform

For a frequency $h$ set $y_j=2Q^j h/X\bmod 1$ with centered representatives. Fix distance threshold $1/(4Q)$. Whenever $\|y_j\|\ge1/(4Q)$, compactness and the archived gcd of all digit differences, namely 2, give $|f(Q^jh/X)|\le\rho<1$ with fixed $\rho$. Thus a peak $|F(h)|\ge\exp(-L^a)$ permits at most $C_D L^a$ such bad steps. At all other steps the centered representative satisfies $y_{j+1}=Qy_j$ as real numbers. Starting from $y_k=0$, each good predecessor is unique and any bad predecessor has at most $Q$ choices. $y_0$ lifts to at most two $h$ modulo $X$. Hence the total peak count is at most
$$
2\sum_{j\le C_D L^a}\binom{k}{j}Q^j \le \exp(O_D(L^a\log L)).
$$

Fix $a<b<1/2$. Apply Dirichlet approximation to each lift $\xi$ with denominator budget $\lfloor X\exp(-L^b)\rfloor$. If $q\ge\exp(L^b)$, bound 1 gives $|S(\xi)|\ll X\exp(-(1/2-o(1))L^b)$ because $R,M\gg U$ and $RM\asymp XP$. The peak count costs $\exp(o(L^b))$.

Otherwise $q<\exp(L^b)$ and $|\xi-u/q|\le 2\exp(L^b)/(qX)$. Write $q=q_s q_0$, with $q_s$ supported on 2 and 5, $(q_0,10)=1$. If $q_0>1$, the sequence $y_j$ for $j\le k/2$ shadows the doubled rational orbit of $-Hu/q$ modulo one, to accuracy $O(HX^{-1/2}\exp(L^b))$. After $O(\log(2q))$ iterations its rational denominator is exactly $q_0$; multiplication by $2HQ^j$ has removed only 2- and 5-parts. Its distance from an integer is always at least $1/q_0$. Within every $O(1+\log q_0)$ consecutive steps thereafter some distance is at least $1/(2Q)$: below that threshold the centered distance multiplies by $Q$. At those indices the actual distance exceeds $1/(4Q)$. There are $\gg L^{1-b}$ contractions, incompatible with the peak threshold because $1-b>a$. This eliminates all small-denominator nonsmooth major arcs for these peaks.

### The remaining smooth rational major arcs

For $q$ supported on 2 and 5, $q\le\exp(L^b)$, $y\ge X^{.16}$, and any character modulo $q$,
$$
\sum_{d\le y}\mu(d)\chi(d)\ll y\exp(-c\sqrt L)
$$
uniformly up to $y\ll XP$. This is the classical nonexceptional-character Möbius estimate for $q\le\exp(c_2\sqrt{\log y})$. All relevant primitive real conductors divide 40, so the fixed real zeros do not enter the exceptional region at large $k$. Imprimitive Euler factors occur only at 2 and 5. The principal case follows from the zeta zero-free region. [Green, On (not) computing the Mobius function using bounded depth circuits, section on bounds for exponential sums, nonexceptional character estimate](https://arxiv.org/pdf/1103.4991)

To pass from characters to the additive twist $e(umd\ell/q)$, group by $g=(d,q)$; nonsquarefree $g$ contributes zero. In every nonzero summand $d=gd'$ has $(d',q)=1$, and $\mu(d)=\mu(g)\mu(d')$. Here $g\mid 10$. The values of $e(umg d'\ell/q)$ are constant on reduced classes modulo $q$, including if $m\ell$ is not a unit. Character orthogonality and triangle inequality cost at most $O(q)$ per possible $g$. The relevant endpoints $y/g$ exceed $X^{.16}$ for large $k$. For fixed $m,\ell$, partial summation removes $e((\xi-u/q)m\ell d)$ at cost $1+O(|\xi-u/q|MR)=\exp(O(L^b))$. Summing $\ell,m$ as in bound 2 proves $|S(\xi)|\ll X\exp(-c'\sqrt L)$. Together with the peak count this concludes the large-peak claim. The argument uses classical zero-free estimates only for smooth small moduli; it does not assume an effective zero-free bound at arbitrary growing real conductors.

### Tiny modes and the unresolved part

Uniformly in $s$, $|K_i(s)|\le \tau(n_i(s))^2\log n_i(s)=X^{o(1)}$. Parseval and Cauchy yield $\sum_{h<X}|\widehat K_i(h)|\le X^{3/2+o(1)}$. Thus the normalized tiny-mode contribution is $O(X^{-\delta+o(1)})$. A fixed factor-range or length average preserves all the savings. If the full deficit approaches $-5N$, intermediate frequencies must still carry that signed deficit, after the independent factor-range omissions. Neither the pointwise bilinear bound nor a set-of-frequencies bound on $F$ supplies the needed joint cancellation there.

For scale, on the arithmetic subregion where $R,M,q,X/q$ are all at least $X^{.49-o(1)}$, bound 1 saves $X^{.245-o(1)}$. The exact identity $\sum_{h<X}|F(h)|^2=X/N$ then covers the wider peak set $|F(h)|\ge X^{-.005}$ on these lifts: its total normalized contribution is at most $X^{1-\alpha+.005-.245+o(1)}$, a fixed power saving. This last conclusion requires both the balanced arithmetic and frequency restrictions.

### A genuine interior digit test with a power saving

Take one contiguous run of $wk+O(1)$ specified alphabet slots, all above $\lambda k$ low free slots, and below digit position $\nu k$, where $\lambda>0,\nu<1$ are fixed. Normalize its indicator by the reciprocal of its exact density and leave the other digits free. Its nonconstant Fourier coefficients vanish on characters modulo $Q^{\lfloor\lambda k\rfloor}$; every other nonzero denominator divides $Q^{\lceil\nu k\rceil}$ and is at least $X^{\lambda\log_{10}2-o(1)}$. The $H$ lifts preserve these exponents: for primitive $t/q$ on the digit variable, the denominator of $(j-t/q)/H$ is between $q$ and $Hq$. Bound 1 therefore saves $X^{-\kappa+o(1)}$, $\kappa=\tfrac12\min(.17,\lambda\log_{10}2,1-\nu)$. The Fourier $\ell^1$ norm of this normalized window is at most $X^{w+o(1)}$ by writing it as a union of intervals and summing the geometric-progression bound. Indeed there are $|D|^{wk+O(1)}$ intervals, and density normalization costs $(Q/|D|)^{wk+O(1)}$. If $w<\kappa$, the projected centered bilinear sum is thus power-small, even though the window has linearly many actual interior digit restrictions. A product of finitely many such windows with total width $w$ obeys the same claim when they all lie between the exterior margins. The full certified word tests every position and does not satisfy that hypothesis.
