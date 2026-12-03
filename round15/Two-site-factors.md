# Divisor switching for the actual paired factorizations

Let a,b be distinct genuine columns, take Delta=n_b-n_a and beta_*=1.006. The gap Delta is a fixed nonzero integer for these columns, independent of the word. All feasible factors, gaps, sums and Delta are polynomially bounded in X. There are O((log X)^2) ordered column pairs and W0=X^(alpha+o(1)) genuine words. A fixed n_a specifies at most one word. In both types i=2,3 use the exact split n_j=d_j q_j where q_j is its largest prime and d_j the product of the other primes. In type 33, d_j is permitted to exceed q_j. The arguments also work for other specified nontrivial factor splits.

## The difference of squared gaps determines the word up to subpower multiplicity

Put g_j=|q_j-d_j|, S_j=q_j+d_j, U=g_b^2-g_a^2. Then

    (g_b-g_a)(g_b+g_a)=U,
    (S_b-S_a)(S_b+S_a)=4 Delta+U.

For any U other than 0 and -4 Delta, each factorization on the right permits X^o(1) pairs on the left. This uses the elementary divisor bound tau(v)<<_e |v|^e for every e>0, uniformly for nonzero integers |v|<=X^O(1). Signs cost a bounded factor; the sums S are positive and g_j nonnegative. The four quantities determine n_a=(S_a^2-g_a^2)/4. Thus at most X^o(1) genuine words at these columns have that U. No assumptions on the distribution of primes or slopes are used.

For U=0 the second equation restricts S_a to X^o(1) values. For U=-4 Delta the first one restricts g_a to X^o(1) values. At a single column, prescribing either its factor sum or its gap allows O_D(X^(alpha/2)) words. In fact xy=n_a ranges over an interval of length O(X); with sum S fixed, (S-2x)^2=S^2-4n_a, and with gap g fixed, (2x+g)^2=g^2+4n_a, taking x the smaller factor. In either case x lies in an interval of length O(1+sqrt X) (on the monotone half of the parabola), including at its vertex. Modulo a decimal block power Q comparable to sqrt X we need 7x(S-x) or 7x(x+g) in the certified suffix alphabet. The uniform quadratic congruence bound of Digit-gaps.md gives O_D(X^(alpha/2)) possible x, independently of the fixed S or g.

Consequently, for any deterministic mask P and a list of at most X^delta possible U for each pair of columns,

    sum_P Pr(true pair with U in its list)
       <= X^(delta-alpha+o(1)) + X^(-alpha/2+o(1)).           (A)

This includes both resonances and both true homogeneous budgets, at all canonical tag sizes. It also holds for the mixed types. The two errors come from different arguments. For lists chosen after seeing the first floor(sigma k) digit blocks, the generic exponent becomes delta-alpha+alpha sigma. The two resonances can still be handled globally at the unchanged cost. For example, (A) excludes any preassigned interval of width X^(alpha-epsilon) in this squared-gap statistic, centered arbitrarily as a function of both columns. If a positive order-G² family persists, no such sparse union can carry it. Nothing in the divisor identity concentrates all actual U in intervals this short.

## Direct changes of the unsquared gaps

With oriented splits n_a=xy and n_b=x'y', put h=(y'-x')-(y-x). There is another exact identity,

    (x'-x)(y'+x)=Delta-hx.                                   (B)

On the true empty branch any common prime would exceed X^.19 and divide the repdigit factor <X^.005 of Delta, which is impossible. Thus x'!=x for any nontrivial integer factors x,x'. For fixed x,h the right-hand side is a nonzero integer of polynomial size whenever h is attained. There are at most X^o(1) choices for the divisor x'-x; each recovers x',y' and the word. For the CANONICAL signed gap q-d at both sites, swap both splits when necessary to make x<=sqrt(n_a). This only changes the sign of h. For lists of at most X^delta possible h the normalized genuine pair count on any mask is bounded by

    X^(delta + beta_*/2 - alpha + o(1)).

Alternatively keep x the least prime on both sides and y the product of all remaining factors. If the anchor column is of exact type i, x<=X^(beta_*/i). The bound is then X^(delta+beta_*/i-alpha+o(1)). For i=3 this applies to the gap between the least prime and the remaining semiprime. The canonical largest-prime gap and the least-prime gap must be distinguished in this case.

A fixed rational-slope variant illustrates the scope of (B). Let A,C be fixed relatively prime positive integers and set h=C(y'-x')-A(y-x). Then

    (A x'-C x)(A y'+C x)=A^2 Delta+(A^2-C^2)x^2-A h x.

The second factor is positive. The first could vanish only if x=A and x'=C, since the factorizations at the two sites are coprime. This cannot happen for fixed A,C on the empty branch at sufficiently large X. Divisor counting then gives the same exponents for this fixed slope. For growing slopes the resonance must be retained; dropping it would give an invalid unconditional estimate.

Both (A) and (B) act on actual cofactor arithmetic on each single true word. Pair-weighting independent columns is not part of their proofs. The unresolved contribution allows a large range of U and h on the macroscopic shifts. These results do not bound that contribution with a signed deficit.
