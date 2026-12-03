# Linear-sized runs on the left of a prime

This gives a second way to approach R2.H3. The number of threes that a prime-existence theorem supplies can grow linearly with the length of the variable prime when the threes are on its left.

**Theorem (paper).** For each fixed m≥1 there is a constant c_m>0. For arbitrarily large primes p there are integers a_0<...<a_m, all multiples of seven, such that

    c_m·digits(p) ≤ a_0,       c_m·digits(p) ≤ a_{v+1}−a_v,
    a_m ≤ digits(p)/8,        R_{a_v} || p is prime for every v.

The displayed primes form a directed chain in the original Step relation, since a pure prefix can grow by seven with p frozen. The constant c_m is allowed to be small. This applies to some p at each sufficiently large parameter scale; no claim about a predetermined terminal prime is used.

### Construction and analytic hypotheses

Fix theta=1/100, alpha=2, delta=1/3, B=1 in Maynard's Theorem 3.1. Choose r sufficiently large, depending on m and the theorem constant, to guarantee at least m+2 prime hits. Let H grow, X=10^{H−1}, and let u=7 floor(H/(56r)). For 1≤i≤r put

    L_i(t) = t + c_i,     c_i = 10^H R_{iu},     X≤t<2X.

Every t has exactly H digits, so L_i(t) literally prepends iu threes. The intercepts are distinct, positive, and ≤X² for all sufficiently large H. The slopes are one. For a prime ell different from 2,3,5 take t congruent to 10^H/3 modulo ell. Then 3L_i(t) is congruent to 10^{H+iu}, nonzero modulo ell for every i. For ell=2,3,5, take t=1; each c_i is a multiple of ell. This proves admissibility with no dependence on a choice of t common to different primes.

We verify the distribution hypothesis at each translated interval. Its left endpoint Z_i=X+c_i satisfies X≤Z_i≤X^{6/5}, since ru≤H/8. Its length is X. In particular Z_i^{7/12+.01}≤X≤Z_i. The short-interval prime number theorem gives #(primes in [Z_i,Z_i+X)) asymptotic to X/log Z_i, and hence at least X/(2 log X) uniformly in the fixed number of forms for large H. Timofeev's short-interval Bombieri–Vinogradov theorem in the form of Maynard's equation (6.28) applies at each Z_i. Use its epsilon=.02; Z_i^{1/30−.01} exceeds X^{1/100}. It bounds the sum of the progression errors for q≤X^{1/100} by O_A(X/(log X)^A) for any fixed A, taking the maximum over reduced residue classes. Translation t↦t+c_i permutes those classes as required by Hypothesis 1(2), and phi_{L_i}(q)=phi(q). Changing between half-open endpoint conventions costs O(X^{1/100}) in this estimate. The integer interval has error ≤1 in every class and no concentration, giving parts (1) and (3). The prime-count lower bound implies the mean condition with delta=1/3. These estimates verify Theorem 3.1 directly. In particular, the intercepts can exceed X, so the short corollary Theorem 3.4 is not substituted here. [Maynard, Theorem 3.1 and equation (6.28)](https://arxiv.org/pdf/1405.2593) [Timofeev, distribution in short intervals](https://doi.org/10.1070/IM1988v030n02ABEH001013)

There are ≫_m X/(log X)^r successful t. Take the earliest of m+2 selected prime hits at index i as p=L_i(t). The later prime hits at j_v have exactly the form R_{(j_v−i)u} || p. Since digits(p)=H+iu is between H and 9H/8, for large H one can take c_m=1/(20r): u≥H/(16r)≥digits(p)/(18r). Also (j_m−i)u≤H/8. All gaps are multiples of seven and the number of steps joining two selected vertices is finite. FrozenCursor.lean checks the left-hand +7 paths in the original Step. This is a statement of existence for every fixed finite m; it asserts no infinite trajectory.

### Implication for the pure-source problem

To exploit this theorem for H3 it suffices to reach R_j || p from unbounded pure source lengths for some of these terminal primes, with 5≤j≤a_0−30. The conductor on the left then reaches the whole prime R_{a_0} || p. An alternative is to have j≤a_0−7 and j congruent to a_0 modulo seven. The earlier largest-factor construction supplies some terminal primes and long pure prefixes. It gives no intersection with this family at the required lengths. The uniform p || R_b emitter has the opposite order of the two words.

There is also a simple leading-digit refinement of the right-hand family in Prime-chains.md. In Theorem 3.4 choose epsilon=1/24, l=floor(H/3), x=R_l 10^{H−l} and y=floor(10^{H−l}/2). Then x^{5/8}≤y≤x, and every integer in [x,x+y] starts with l literal threes. All resulting right-extended primes inherit this beginning and have the previously proved O_m(log H) endings. The global almost-all exceptional-set bound cannot be subtracted on this shorter interval. The all-primes reachability estimate in Uniform-prefixes.md applies to its prime hits.
