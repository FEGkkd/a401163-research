# Positive excess in two terms of the round-fourteen pair sieve

Use the original uniform certified words, columns, fixed candidate exponent $0<\eta\le .1$, $L=\log X$, $J\asymp L$, and $G=\prod_{p\le Y}(1-1/p)^{-1}$. Fix $.38\le\theta<\alpha/2=.382956\ldots$. Constants below may depend on the fixed sieve levels and exponent intervals. Indices $j,k$ count grid steps of 40 decimal positions. There is a fixed sufficiently small $\varepsilon>0$ for which the following savings hold on the macroscopic band $P=\{(j,k):\varepsilon J\le|j-k|\le(1-\varepsilon)J\}$. They also hold in the full-grid upper bound. All pairs are ordered.

## True witness counts

An exponent interval $(a,b]$ for a prime means $X^a<p\le X^b$. Consider two distinct site conditions.

* **Root witness.** Mark two distinct primes in $(.076,.0761]$ dividing one column and require the remaining quotient to have no prime factor at most $X^{.113}$. Use digital exponent $.379$. The total tag exponent is at most $.1522$, and $.379-.1522>2(.113)$.
* **Nonempty-prefix witness.** Mark one prime in each of $(.12635,.12655]$, $(.0637,.0638]$, and $(.0639,.064]$. Require the remaining quotient to have no prime factor at most $X^{.06368}$. Use exponent $.3823$. The maximum tag exponent is $.25435$, and $.3823-.25435>2(.06368)$.

Each condition holds at $\gg G$ sites on average per row. Here is the lower bound needed for this assertion. After a tag $d$ is fixed, the one-site quotient is a primitive affine form for each sieving prime above $Y$ on the progression of compatible words. Each such prime excludes one class. At a tag prime the test on the quotient lifts the modulus and excludes the extra valuation. Smaller primes are already excluded by the cohort. Write $b$ for the chosen digital exponent, $v$ for the maximum total tag exponent, and $s_0$ for the roughness exponent. The dimension-one lower linear sieve at level $X^{b-v}$ has parameter $(b-v)/s_0>2$, hence a strictly positive lower function. The local product is asymptotic to $e^{-\gamma}G/(s_0L)$. The usual dimension-one product hypothesis follows from Mertens, including with all primes at most $Y$ omitted. The normalized main lower bound is therefore a positive constant times $G/(dL)$.

After summing over tags, the discrepancies at moduli $Tdm$ remain negligible: each $dm$ has at most a fixed divisor-power number of tag/sieve decompositions, also when $d,m$ overlap. Choose a digital exponent strictly between $b$ and $\alpha/2$ to absorb the cohort modulus $T=X^{o(1)}$. This invokes the weighted level theorem of round fourteen. Ordinary prime reciprocal sums give positive limiting tag mass $\sum_d 1/d$. For the root its limit is $\log^2(.0761/.076)/2$; for the other witness it is the product of the three logarithmic interval ratios. The number of admissible markings per column is bounded independently of length since every marked prime exceeds $X^{.06}$ and $n<X^{1.006}$. Thus passing to site indicators preserves a fixed positive lower coefficient.

For either witness, let $V$ be the number of witness sites on one true row. Then $E[V(V-1)]\ge(EV)^2-EV\gg G^2$. Every witness site is $X^{.06}$-rough. The fixed-power two-site upper sieve gives $O((G/L)^2)$ per ordered pair uniformly (with aggregate digital remainder $o(1)$); the repdigit singular factor is uniformly bounded. The omitted short and near-maximal spacings cost $O(\varepsilon G^2)+o(1)$. Choosing $\varepsilon$ sufficiently small gives $\gg G^2$ distinct-site witness pairs of each kind on $P$. The small implied lower constants can force a very wide band. Distinct witness columns cannot share a prime: a common prime would exceed $X^{.06}$, be coprime to $10X$, and divide the repdigit gap factor smaller than $X^{.005}$.

## The original Selberg square on these rows

Let $R=X^r$ denote the particular leaf's Selberg support. The original positive majorant is the square of $S=\sum_{m\mid Q_aQ_b,\,m\le R}\lambda_m$, where $Q_a,Q_b$ are the two quotients at that leaf and the divisor sum uses the sieving primes. For squarefree $m$ on these primes the optimal coefficient is

$$
 \lambda_m=\mu(m)\prod_{p\mid m}(1-\nu(p)/p)^{-1}
                  \frac{H_m(R/m)}{H(R)}.
$$

Here $H_m$ is the denominator sum restricted to integers coprime to $m$, and $\nu(p)$ is the actual one- or two-root count. For $m$ made up of at most two fixed-power-sized primes, omitting their multiples changes any denominator sum by at most $O(X^{-.06})H$ in the ranges used. The uniform convolution estimate of round fourteen gives $H(y)=(\log y)^2/(2G^2\mathfrak S)+O(L(\log L)^C)$ for $1\le y\le R$, with bounded positive singular factor and the same factor for the numerator comparison. Thus for any such $m\le R$, uniformly to additive $o(1)$,

$$
             \lambda_m=\mu(m)(1-\log_X(m)/r)^2+o(1).
$$

Only additive precision is needed near the support endpoint. Singleton coefficients are always nonpositive, exactly. Both the degree bound and the uniform estimates apply to the tagged quotient sieve as well as to the empty root.

At the **empty root**, $.19\le r=\theta/2<.1915$. A root witness pair gives four distinct marked primes and all other primes exceed $X^{.113}$. No three primes fit in the Selberg support, nor do two unmarked primes. There are six marked–marked products and at most 72 marked–unmarked products (each site has fewer than nine unmarked primes). Those products have exponent at least $.152$ and $.189$, respectively. Dropping unmarked singleton terms and taking the conservative endpoints gives

$$
 S\le 1-4(1-.0761/.19)^2
        +6(1-.152/.1915)^2+72(1-.189/.1915)^2+o(1)<-.16
$$

eventually. Thus $S^2\ge .0256$ on every such pair. Both values have factors below the root cutoff and cannot enter the actual empty leaf. On genuine doubly empty survivors the square equals one. Subtracting $.0256$ times the witness-pair count from the empty Selberg upper is therefore valid for the full survivor mass and for either exact homogeneous subset. This improves the round-fourteen root upper by $c_0G^2$, $c_0>0$. The witnesses identify excess **outside** the genuine empty root; their existence does not give the distribution of factor counts inside it.

For the **nonempty prefix**, take a pair of the second witness type and choose one large tagged prime $p$ at each site. Ordered increasingly, both tags are affordable since $3(.12655)<.38$; both exceed $X^\eta$. No tag divides the gap. Their remaining Selberg support has exponent $r=(\theta-\log_X(p_ap_b))/2\le(.383-.25270)/2=.06515$. The two quotients have every prime factor above $X^{.06368}$. There are no two-prime products in this support and at most 32 singleton terms altogether. If $r\le .06368$, the amplitude equals one. Otherwise

$$
 S\ge 1-32(1-.06368/.06515)^2-o(1)>.98 .
$$

The three distinct originally marked factors at each site multiply to less than $X<n$. Thus each site has at least four prime factors counted with multiplicity, and the pair lies outside both target homogeneous types and the union of composite candidate types. Its chosen prefix contributes at least $.96$ to the Selberg-square sum. Choosing one admissible marking deterministically, if needed, avoids multiple subtraction. This yields a further $c_1G^2$ reduction of the round-fourteen upper, with $c_1>0$, from the one-tag-per-site leaves. At $\theta=.38$ one even has $r\le .06365$, so these pairs really pass that leaf's quotient roughness test; at larger $\theta$ the positive square bound suffices. The proof uses the positive sieve sum over all prefixes in the upper, which includes prefixes that need not be the true sorted least-factor prefix for a witness row.

The root and tagged deductions act on distinct summands and can be added. The argument establishes strict improvements of order $G^2$ on the stated long spacings. It does not calibrate their constants against the round-thirteen threshold on the same true rows.
