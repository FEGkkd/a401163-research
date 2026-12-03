# Restrictions on the two largest prime factors of a genuine column

Let B=10^8, X=B^k, D be the certified block alphabet and alpha=log_B |D|. The uniform cohort has W0=X^(alpha+o(1)) words. At each column the word w determines n injectively, with w=7n−7R_a X−2X. Write N=X^beta for the lower endpoint of that column. We may use 1<=beta<=beta_* for any fixed beta_*>1.005 at all sufficiently large k, and n is comparable to N. The number of columns is O(log X).

Fix m in {2,3,4,5} and fix 0<=sigma<1−beta_*(m−1)/m. For each ordered column pair and each prefix of the first floor(sigma k) word blocks, prescribe at most X^delta integer triples (A,C,t), with A,C positive and gcd(AC,10)=1. Count rows on which a designated column has exactly m prime factors counted with multiplicity, none dividing 10, and its two largest factors q<=s obey C s−A q=t for some prescribed triple. The list can distinguish the column pair and prefix arbitrarily. Define

    Delta_m = ((m−1)alpha−(m−2))/m.

Uniformly on every deterministic spacing mask, the sum of these per-pair probabilities is at most X^(delta−Delta_m+o(1)). The same bound holds if either designated site may qualify, by taking the union of the two orientations. Ordinary gaps use A=C=1. Even unbounded positive rational slopes are allowed under the stated unit conditions. The exponent is positive for all four m since alpha>3/4. In particular any delta<alpha/2 for type 22, or delta<(2alpha−1)/3 for type 33, gives a power saving. Keeping only pairs in the actual rough empty leaf or imposing an exact type on the other site can only decrease the count.

## Quadratic counting with a certified suffix

For Q=B^ell let S_ell be the set of possible ell-block suffixes. For any g|Q the number of y in S_ell in one residue class modulo g is at most |D| Q^alpha g^(−alpha). Indeed fix all but the last floor(log_B g) blocks. The free suffix lies in an interval of length at most g and supplies at most one integer in the prescribed class.

For any unit c modulo Q and integer t, consider y=c x(Ax+t) modulo Q with gcd(A,10)=1. Then (2Ax+t)^2=t^2+4A c^(-1)y modulo Q. A congruence z^2=v modulo Q has at most 8 sqrt(gcd(v,Q)) solutions: at 2 and 5 separately remove half the valuation of v, then use at most four unit roots at 2 and two at 5; the zero residue satisfies the same bound. The map x to 2Ax+t has fibers of size at most two. Consequently the number of x modulo Q whose y belongs to S_ell is at most a constant times

    sum_(g|Q) sqrt(g) # { y in S_ell : g divides t^2+4A c^(-1)y }
      <= 4 |D| Q^alpha sum_(g|Q) g^(1/2−alpha)
      <<_D Q^alpha.

There are at most four possible classes of y modulo each g, because gcd(4A c^(-1),g)<=4. The last divisor sum is bounded uniformly in ell by two convergent geometric series. This proof is uniform in the coefficients. It also bounds the count on any interval of length H by O_D((1+H)^alpha) if a suffix with B^ell comparable to 1+H is free: take the smallest such power at least 1+H and bound by the number of permitted residues. The case of bounded H follows directly.

## Prefix and factor counting

Within a fixed prefix, n is in an interval of length O(X^(1−sigma)), and all B^ell up to B^(k−floor(sigma k)) have unrestricted suffix space available for an upper count. Factor n=d q s, where d is the product of the other m−2 prime factors, with d=1 for m=2. Because they are the smallest factors, d<=n^((m−2)/m)<<N^((m−2)/m).

Fix d and one triple. Then n=(d/C)q(Aq+t) and w modulo Q equals c q(Aq+t) with c=7d C^(-1) a unit. On the admissible real interval q>0 and s=(Aq+t)/C>=q, the derivative of n with respect to q is d(s+(A/C)q)>=d s>=sqrt(d n). By monotonicity and the mean-value theorem the admissible q values lie in an interval of length O(X^(1−sigma)/sqrt(Nd)). This derivative bound is independent of the size of A/C and of t. Dropping the condition C divides Aq+t in the subsequent modular upper bound only increases the count.

The displayed length bound has scale uniformly larger than a fixed positive power of X, because the worst d is O(N^((m−2)/m)) and 1−sigma−beta_*(m−1)/m>0. It is also much smaller than the whole free suffix range, since N>=X. Thus the quadratic estimate applies, with a choice of Q allowed to depend on d, and at most O((X^(1−sigma)/sqrt(Nd))^alpha) values of q for the triple.

There are at most X^(alpha sigma) prefixes. Sum over prefixes, their lists and integer d<=O(N^((m−2)/m)). For m=2 take only d=1. Since alpha/2<1 and N>=X, the resulting word count at the designated column is

    << X^(alpha sigma+delta) X^(alpha(1−sigma)) N^(−alpha/2)
             N^((m−2)(1−alpha/2)/m)
     = X^(alpha+delta) N^(−Delta_m)
     <= X^(alpha+delta−Delta_m).

Each integer n gives at most one word at the column. Dividing by W0 and summing O((log X)^2) ordered column pairs proves the stated bound. In particular the cost of offering a different list at each prefix is absorbed by the shorter interval for q.

No primeness correlation estimate or finite length experiment is used. The conclusion excludes prescribed sparse families of relations on the two actual largest factors, including inside the true empty leaf; a pair of factors satisfying no such prescribed relation remains unrestricted. This alone gives no signed estimate for the complete homogeneous budgets.
