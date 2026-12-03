# Exact one-sided prime counts can coexist with an empty genuine rectangle

Fix one of the two endpoint endings \(a\). Put \(Q=10^8,\ H=10^6,\ X=Q^k,\ j=\lfloor .54k\rfloor,\ s=\lfloor k/8\rfloor\), and \(P_k\asymp k^3\). Write a block string as

\[
 w=Q^{j+s}u+Q^jv+\ell,\qquad
 0\le u<U=Q^{k-j-s},\quad 0\le\ell<B=Q^j.
\]

Fix the exact middle word \(v\). The actual entry \(A(u,\ell)\) is the indicator of primality of \(n=H(P_kX+w)+a\). In a genuine middle fiber the reachable rectangle of this construction has \(u\) and \(\ell\) each wholly drawn from the round-two dictionary \(D\), with \(\alpha=\log_Q|D|<.77\). Other forms of reachability are outside this construction.

**Switching theorem.** Fix any integer wheel \(m\ge1\), independent of \(k\). For all sufficiently large \(k\), there exists a binary array with zero entries on every genuine whole word, having the same exact row and column counts as the arithmetic prime array for each ending separately. This holds even within each joint tile prescribed by \(u\bmod m,\ \ell\bmod m\) and the top \(d=\lfloor .01k\rfloor\) blocks of \(u\). Consequently the array obeys every local exclusion from the wheel. Its smoothed prime counts still satisfy the full bottom-digit estimate (1) of Bottom-primes.md, including the stated power of the support probability of the mask.

## Arithmetic degrees in one tile

Let \(t\) be the prescribed top word. Its possible \(u\) form a contiguous integer interval of length \(U_t=Q^{k-j-s-d}=X^{.325+o(1)}\). Within a tile there are \(U_t/m+O(1)\) rows and \(B/m+O(1)\) columns. The residue of \(n\bmod Hm\) is constant throughout that tile. If it is not a unit, all entries vanish for large \(k\), since \(n\gg Hm\). Otherwise each row has at least \(c_m B/\log X\) genuine arithmetic prime entries in the tile. Here and below “arithmetic prime” refers to the value of \(n\), including entries at unrestricted digits.

Indeed, for fixed \(u\), varying \(\ell\) through \([0,B)\) in one residue class modulo \(m\) gives exactly the terms of a reduced arithmetic progression modulo \(Hm\) in an interval of length \(z=HB+O(1)\) at height \(x\asymp k^3X\). Apply Kumchev's main theorem, parts (i)–(iii), with the upper endpoint in \([x/2,x)\), \(h=z\), and modulus cutoff equal to the fixed \(Hm\). Formula (1.9) holds because \(z>x^{.53}\). The single nonnegative error for modulus \(Hm\) in (1.10) is \(O_A(z/\log^A x)\); (1.8) and the lower minorant property yield \(\gg z/(\varphi(Hm)\log x)\) primes, uniformly in the row, the ending, the fiber and the tile. Changing interval conventions at endpoints costs at most two terms. [Kumchev, The difference between consecutive primes in an arithmetic progression, equations (1.7)–(1.10)](https://tigerweb.towson.edu/akumchev/a12.pdf)

The maximal row and column degrees in a unit tile satisfy

\[
 D_r\ll_m B/\log X,\qquad D_c\ll_m U_t/\log X.
\]

For rows use the Brun–Titchmarsh interval bound with modulus \(Hm\) and length \(HB+O(1)\). Within a column, \(u\) varies through one residue modulo \(m\) in the top interval. Its endpoint values form a reduced progression with modulus \(q=H Q^{j+s}m\) in an interval of length \(y=H Q^{j+s}U_t+O(1)\). The residue is a unit because all endpoints are units at 2 and 5 and the tile is a unit modulo \(Hm\). Now \(q/\varphi(q)\ll_m 1\), and \(\log(y/q)\asymp\log X\), so Brun–Titchmarsh gives the column bound uniformly. In particular the tile contains \(E\gg_m U_tB/\log X\) flags. The argument needs a lower bound on total flags but requires no lower bound on an individual column.

## Deleting one genuine flag

Write \(\mathcal R,\mathcal C\) for the genuinely spelled rows and columns in this tile. The top word might itself violate the dictionary, in which case \(\mathcal R\) is empty. In all cases \(\#\mathcal R\le U_t^\alpha,\ \#\mathcal C\le B^\alpha\), since each unconstrained row or column digit is independent at the spelling level.

Suppose the current array has a flag at \((u,\ell)\in\mathcal R\times\mathcal C\). Among the current \(E\) flags find \((u',\ell')\) with \(u'\notin\mathcal R,\ \ell'\notin\mathcal C\) and with both cross entries \((u,\ell'),(u',\ell)\) empty. The total number of flags excluded in selecting it is at most

\[
 |\mathcal R|D_r+|\mathcal C|D_c+2D_rD_c=o(E).
\]

For example, at most \(D_r\) columns carry a flag in row \(u\). They cover at most \(D_rD_c\) flags. The other cross constraint uses the analogous product. The two genuine-set bounds follow from the fixed row and column degrees. The final little-oh uses both \(U_t,B\) of positive power size and the extra logarithm in \(D_rD_c\).

Erase the two flags and mark the two cross entries. This preserves each individual row and column sum within the tile, and decreases the number of flags in \(\mathcal R\times\mathcal C\) by exactly one. The total and degree bounds, including those used to pick the next outside flag, are invariant under these switches. Finite iteration clears the genuine rectangle. Perform the operation independently for each genuine \(v\), both endings and all tiles. Leave all other fibers untouched. The assertion about the wheel follows from staying in the very same tile at every switch. Separate switches for the two prime arrays preserve their respective marginal counts. The joint indicator of a prime pair at distance two, or its marginals, is additional information.

## Smoothed masked prime tests survive the switches

Take the bottom \(b=\lfloor .56k\rfloor\) slot law of Bottom-primes.md, any prescribed coarser top word of length \(h\le .002k\), and any mask \(g\) of support probability \(\beta\) depending on the permitted bottom positions. Within a fixed finer top word, \(v\) and \(\ell\), the law is constant over the remaining row indices \(u\). This statement includes \(v\)'s whose upper part is unrestricted. When such a \(v\) is nongenuine its array was left untouched. Exact column counts in the tiles show that, in each such group, the two flag arrays have identical unweighted sums. Hence one may subtract any constant from the comparison weight before summing their difference in that group.

The diameter in \(n\) of one finer top interval is at most \(H Q^{k-d}\). The smoothing range of the coarser top word is \(Z=H Q^{k-h}\), and \(n\asymp k^3X\). Thus the oscillation of \((\log n)\,W((n-Y)/Z)\) there is \(O_W(X^{-.008+o(1)})\), by the mean-value theorem, uniformly in the cells. Subtract a reference weight there. Because both arrays are binary and \(|g|\le1\), the absolute discrepancy in the normalized expected value is \(O_W(\beta X^{-.008+o(1)})\), inside the existing error in (1). In particular the simultaneous genuine-top conclusion on almost every short mask survives this change.

The constructed array is an artificial assignment of flags. Exact one-sided prime counts and all these smoothed tests therefore do not by themselves imply a prime in the genuine intersection. The switches do not respect primality as an arithmetic function, counts involving coupled outer-digit conditions, or general growing-modulus and factorization tests. They establish an obstruction to those projected arguments and leave H3 open.
