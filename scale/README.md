# H3 with the terminal atom 101

Base commit: e7e2eec496b9aebc2cc63a996dbbcc9030683ddd. All paths below are forward paths for the original Step. Write \(R_n\) for \(n\) threes, \(|z|\) for decimal width, juxtaposition for concatenation, and powers of words for repetition. Every displayed integer has canonical digits. A prime word admits a specified partition into decimal representations of primes. A prime word may represent a composite integer.

## Transferring a right buffer across the end of a prime

Fix the [certified cell](../interior/GuardedFamily.lean) \(W=R_b\,101\,3\), \(b\ge8\), with \(R_6\to^+W\), and put \(\ell=|W|\). For every prime word \(U\), \(d\ge1\), and all sufficiently large \(e\) (depending on the chosen starting word), one has
\[
 U\,101\,W^d\ \longrightarrow^+\ U\,W^e\,101.
\]
The first step refactors the old 101 and the first four threes of the first cell together. Its source segment has value \(1013333=79\cdot101\cdot127\). These primes are in increasing order. Freezing the other prime tokens produces
\[
 U\,79\,101\,127\,R_{b-4}\,101\,3\,W^{d-1}.
\]
The cut before 101 is internal to the old prime whenever \(P=U\,101\) is prime and \(U\) is nonempty. The context-general one-step statement is kernel-checked in [Boundary101.lean](Boundary101.lean).

To finish, operate on the suffix after \(U\). It contains three consecutive 3s in \(R_{b-4}\), has prime-word contexts on both sides of them and ends in 3. Thus the coprimality hypothesis of [active_to_eight](../normalization/PrefixEight.lean) holds. That path and [normalize_tail](../normalization/ParseTail.lean) send the suffix to \(R_s\), \(s\ge5\). The exposure part of actual_atom_101 gives \(R_s\to^+ R_{6e}\,101\) for every sufficiently large \(e\). Freeze the last 101 and emit \(e\) cells in the \(6e\) threes via [emit_copies](../interior/InteriorCells.lean). A prime prefix \(U\) can be preserved on every step by partitioning it into its indicated prime tokens. This proves the transfer. The final copy of 101 has no digits to its right. The number of internal digits still counts toward the size of the whole endpoint.

## Ordinary prime pairs realized in one pure-source construction

There is a fixed integer \(r\) such that for every sufficiently large integer \(H\) there are primes \(V,P\), integers \(M\gg_r H\) and \(1\le T=O_r(1)\), with
\[
 P=311^M\,V\,101^T,\qquad H\le |V|\le |P|\le 9H/8+O_r(1).
\]
Here \(311^M\) denotes \(M\) copies of the word 311. For the **same** primes and the explicit source \(k=2M+5\), every sufficiently large \(d\) satisfies
\[
 R_k\to^+ P\,W^d.
\]
Writing \(U=311^M V\,101^{T-1}\), every such state can undergo the preceding transfer to \(U W^e 101\) for all sufficiently large \(e\). The conclusion includes unbounded source lengths and identifiable prime subwords. The primality of either complete buffered endpoint remains undecided.

### Choosing the primes

Put \(A=311,\ E=101,\ v=r!\), \(u=v\lfloor H/(24rv)\rfloor\), and \(X=10^{H-1}\). Use all integers \(X\le x<2X\), whose decimal words have exactly \(H\) digits. For \(1\le i\le r\) set
\[
 L_i(x)=A^{iu}\,x\,E^{iv}=a_i x+c_i,\qquad
 a_i=10^{3iv},\quad c_i=a_i10^H\operatorname{val}(A^{iu})+\operatorname{val}(E^{iv}).
\]
The growing left repetition changes only the intercept. Each slope is fixed once \(r\) is chosen. The ratios \(c_i/a_i\) are strictly increasing for large \(H\), so the forms are distinct and nonproportional. Each \(c_i\) ends in 1 and is coprime to \(a_i\). For \(p=2,5\) every form is nonzero modulo \(p\). For a prime \(p\le r\) coprime to 10 the block maps \(y\mapsto1000y+A,\ y\mapsto1000y+E\) are permutations modulo \(p\). Each permutation raised to the \(v\)-th power is the identity, so the left prefix has value 0 and the right repetitions preserve \(x\bmod p\). Take \(x=1\bmod p\). At \(p>r\) the forms exclude at most \(r\) residues. This proves admissibility.

Apply Maynard's Theorem 3.1 with \(\alpha=2,\theta=1/100,B=1\), the integers and all primes. Take \(\delta=1/3\) and fix \(r\) large enough for the theorem to force two prime values and \(\delta>1/\log r\). Eventually \(r\le(\log X)^2\) and \(1\le a_i,c_i\le X^2\). The following checks matter because the intercepts vary with \(H\). [Maynard, Hypothesis 1, Theorems 3.1 and 3.4, equation (6.28)](https://arxiv.org/pdf/1405.2593)

1. In the parameter interval each class modulo \(q\) has \(X/q+O(1)\) elements. Summing the errors to \(X^\theta\) proves Hypothesis 1(1), and the same estimate gives 1(3).
2. Put \(Z_i=a_iX+c_i,\ Y_i=a_iX\). Since \(3ru\le H/8\) and \(a_i\) is fixed, \(X\le Z_i\le X^{6/5}\) eventually. Thus \(Z_i^{7/12+.02}\le Y_i\le Z_i\), and \(a_iX^\theta< Z_i^{1/30-.01}\). Timofeev's estimate in (6.28), with \(\epsilon=.02\) and any fixed log saving, applies on this interval up to all moduli needed here. For a parameter class \(x\equiv c\bmod q\) with \((L_i(c),q)=1\), the prime images occupy precisely the reduced class \(a_i c+c_i\bmod a_i q\) in that interval. This holds also for \((a_i,q)>1\). The full image of the parameter interval is the class \(c_i\bmod a_i\) restricted to that interval. Writing \(\varphi_{L_i}(q)=\varphi(a_iq)/\varphi(a_i)\), the error in Hypothesis 1(2) is bounded by the sum of the (6.28) errors for \(a_iq\), plus the error for \(a_i\) multiplied by \(\sum_{q\le X^\theta}1/\varphi_{L_i}(q)=O(\log X)\). Indeed \(\varphi_{L_i}(q)\ge\varphi(q)\) and \(\sum_{q\le z}1/\varphi(q)\ll\log(2z)\). Replacing closed by half-open endpoints costs \(O(X^\theta)\) in this estimate. The log saving can be chosen larger than \(100r^2+4\). The constants may depend on the fixed \(r\). [Timofeev, distribution in short intervals](https://www.mathnet.ru/links/164b73265c2e7026fd1d2b989908670d/im1297_eng.pdf)
3. The short-interval prime number theorem gives total prime count \((1+o(1))Y_i/\log Z_i\). The estimate at the fixed modulus \(a_i\) gives \(\#\mathcal P_{L_i}\sim a_i X/(\varphi(a_i)\log Z_i)\). The weighted average in Theorem 3.1 is therefore at least \((5/6-o(1))X/\log X\), and the error just obtained is small enough relative to each \(\#\mathcal P_{L_i}\). [Short-interval PNT and its range](https://projecteuclid.org/journals/arkiv-for-matematik/volume-17/issue-1-2/Primes-in-short-intervals/10.1007/BF02385465.pdf)

Choose prime hits \(V=L_i(x)\), \(P=L_j(x)\), \(i<j\). Removing \((j-i)u\) left blocks and \((j-i)v\) right blocks from \(P\) leaves precisely \(V\). This gives the asserted widths with \(M=(j-i)u,\ T=(j-i)v\), uniformly in the selected pair.

### A path for those same primes

Partition \(R_{2M+5}\) into \(M\) copies of 33 followed by \(R_5\). Process each 33 as \(3\cdot11\) and freeze its output 311, itself a prime, before processing the next. The earlier [prefix-emission construction](../interior/README.md) gives \(R_n\to^+ p R_B\) for every \(n\ge5\), every prime \(p>5\), and every sufficiently large \(B\). Its elementary version keeps a final 3 as a guard, uses the three four-digit blocks and the Chinese remainder theorem to prescribe the first two sorted factors \(p\) and a larger prime marker starting with 333332, and normalizes after the marker's five leading threes. Inputs to the marker step can be made larger than their two prescribed factors' product. This yields the required pure suffix and the conductor gives all sufficiently large widths.

Use this construction first for \(p=V\), then \(T\) times for \(p=101\), freezing all previous prime tokens. At each intermediate stage choose a pure suffix of length at least five. At the last stage every sufficiently large suffix length \(6d\) is available. Emit \(d\) copies of \(W\) there. The decimal prefix now spells exactly \(P\) although the construction never needs to generate \(P\) as a single first factor. This proves the claimed path for the very same analytic hits. The earlier ordinary prime \(V\) is also only a subword of the reached state.

## Why the transfer does not close H3

At the step that emits \(V\), the selected input segment is composite and \(V\) is its smallest prime factor. Its **output** contains \(V\) and another token of width at least \(|V|\). A product of two \(h\)-digit numbers can have \(2h-1\) digits; the lower bound uses the factor *output*. Step strictly increases numerical value and thus never decreases canonical width. The \(3M\) digits of the frozen 311 prefix were already present at that step. Every later endpoint of width \(|P|+D\ell\), including either buffer placement above, must satisfy
\[
 |P|+D\ell\ \ge 3M+2|V|,\qquad D\ell\ \ge |V|-3T\ \ge H-O_r(1).
\]
Even dropping the frozen prefix yields \(D\ell\ge2|V|-|P|\ge7H/8-O_r(1)\). Changing the boundary or temporarily rewriting all of \(P\) after this step cannot reduce that historical width. For comparison, a right-append form in Theorem 3.4 has slope \(10^{D\ell}\), bounded by a fixed power of the logarithm of its parameter scale. At parameter scale comparable on the log scale to \(P\), this covers only \(D\ell=O(\log |P|)\).

More generally suppose a target prefix is written in order from \(m\) tokens of widths \(h_1,\ldots,h_m\). Assume **each** token is output as the first factor of a composite with the entire earlier prefix already present. If the final state has these tokens followed by \(s\) digits, then \(h_i\le s+\sum_{j>i}h_j\) by the same output-width comparison. Iterating backwards gives \(\sum h_i\le(2^m-1)s\). This obstruction applies only to that specified generation history. In particular the 311 token above has a different origin: its spelling arises from the two smaller factors of 33.

For literal left copies, \(R_n\to^+W^d101\) for each \(n\ge5\) and all sufficiently large \(d\), by exposure followed by local emission. The fixed right word 101 leaves no varying integer parameter for Maynard. Allowing a free \(H\)-digit right parameter restores that interval but loses this reachability statement. In the translated-interval argument above, a growing left prefix of \(s\) digits gives a window of order \(10^H\) at magnitude \(10^{H+s}\) for fixed slopes. The input \(Y\ge Z^{7/12+\eta}\) only permits \(s\le(5/7-c_\eta)H+O(1)\) for fixed \(\eta>0\). One cannot use this estimate to allocate an entire second \(H\)-digit width on the left. Averaging over moduli also does not by itself isolate a prescribed modulus such as \(10^s\). No large-modulus assertion for that individual modulus is used.

## A short suffix can be impossible on every path, despite many prime prefixes

There exist arbitrarily large primes \(p\) having arbitrarily many proper prime prefixes such that **no** pure source can reach **any** word \(pS\) with \(|S|<|p|\), including \(S\) empty. This obstruction uses the inverse grouping definition and is independent of the choice of a forward generation method.

Start with \(p_0=3\). Given \(p_j\), take a shortest prime extending the decimal prefix \(p_j0\), breaking ties by value, and call it \(p_{j+1}\). Every fixed nonzero decimal prefix \(a\) has prime extensions since the prime number theorem applies to \([a10^t,(a+1)10^t)\) as \(t\) grows for that fixed \(a\). The prefix \(p_j0\) itself is composite. The proper prime prefixes of \(p_j\) are exactly \(p_0,\ldots,p_{j-1}\): the induction step follows by minimality of the next extension. Each of those prefixes is immediately followed by zero in \(p_j\).

Fix \(j\ge1\), \(p=p_j\), \(h=|p|\). In any output beginning with \(p\) and of width less than \(2h\), a partition into prime tokens must start with a token of width at least \(h\). A shorter first prime token would end immediately before a zero, which cannot begin the next prime token. In an inverse grouping for any actual incoming Step, the first group is nondecreasing. If it had a second token it would occupy at least \(2h\) digits. Hence that group consists of its first token alone, and the predecessor begins with the identical decimal token. Its width is at most the output width by strict numerical growth. The entire backward path therefore keeps the prefix \(p\), by induction. Every \(p_j\), \(j\ge1\), begins with 30, so no state on that path can be pure. This proves the assertion for arbitrarily many prime prefixes. The 311 and 101 cuts in the earlier construction, in contrast, are genuine cuts with legal material on both sides.

No actual complete prime endpoint has been deduced from the reachable families. There is no inference about primality for a new, enlarged exponent. The present estimates give neither H3 nor a disproof of A401163. The analytic argument, the composed transfer and the backward obstruction are paper proofs. Boundary101.lean checks the exact local Step with both contexts.
