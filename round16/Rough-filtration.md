# Concentrating the signed Type II budget on finitely many true factor shapes

Use the original round-six sequence and its two endpoints; write L=log X, u=.17. Fix v>=u with u+v<alpha/2. In particular v=.21 is allowed. Let z=X^eta, with eta>0 a sufficiently small FIXED exponent chosen after fixing an error tolerance. All subsequent o_eta(1) are length limits at that fixed eta. For any measure W on endpoints define

    V_u,v(W) = sum_(r>X^u,m>X^v) c_U(r) Lambda(m) W(rm),
    W_z(n) = W(n) 1_(P^-(n)>z).

Let T_k denote the original V_u,u(A-B). For any xi>0 one can choose a fixed eta=eta(xi,u,v)>0 for which

    limsup |T_k - V_u,v(A_z)|/N <= xi.                       (1)

In (1) proper prime powers m can be dropped, and one may require n squarefree. Thus the full -5 budget, up to arbitrarily small fixed error, is a true signed prime-factor contribution on X^eta-rough squarefree endpoints (at most ceil(2/eta) factors), with marked exponent >v. The number of these single endpoints is O_eta(N/L) by the upper linear sieve. This theorem gives no bound on the sign of the remaining sum.

## Centered removal using arithmetic distribution of the true words

The unequal-cutoff Vaughan identity consists of mu_(<=U)*log, minus mu_(<=U)*Lambda_(<=X^v)*1, plus Lambda_(<=X^v), plus the bilinear term in (1). For the unfiltered signed measure Delta=A-B, the first two terms have o(N) error using the digit level at every fixed exponent below alpha/2 and the global log freeze of round six. Thus V_u,v(Delta)=T_k+o(N). The von Mangoldt sums against Delta and Delta_z differ only on proper prime-power endpoints with underlying prime <=z (true primes all exceed z); their mass is O(X^(1/2+o(1)))=o(N).

Choose fixed positive b with u+v+b<alpha/2; for u=.17,v=.21 one may take b=.001. For z-rough d<=X^(u+v) the one-dimensional upper and lower fundamental-lemma sieves, with sieve moduli up to X^b, bound the A-mass of z-rough multiples of d by

    (2N/d) V(z) [1+O(exp(-c b/eta))] plus discrepancy remainders,

where V(z)=product_(p<=z,p not 2,5)(1-1/p) is O(1/(eta L)). This is a pair of upper and lower inequalities with remainders bounded in absolute value. The same bound holds for B. Indeed all sieve primes are coprime to d; the residue condition d|n followed by any squarefree sieve modulus e imposes one zero class at de for each of the two endpoint forms. Primes 2 and 5 are omitted. The ordinary dimension-one Mertens product condition has absolute constants. Use the standard exponentially decaying fundamental-lemma error for sufficiently large s=b/eta, weakening a polynomial factor in s by reducing c if necessary. [Ford, Sieve Methods](https://ford126.web.illinois.edu/sieve2023.pdf)

After expanding either Vaughan term, an aggregate modulus dem (or just de) occurs in bounded divisor-power many ways, including repeated primes in arithmetic factors. Any logarithm weights cost at most L^O(1). The original weighted digit level is available beyond u+v+b. The flat rounding error per progression is O(N/X), which is negligible over this range. Moduli containing any prime <=z have zero filtered mass, and the unfiltered endpoint group contains only decimal units. Both upper and lower bounds therefore give superlog-small aggregate remainder after normalization. The smooth log(n/d) weight can still be frozen as in round six, since n belongs to the original short relative interval and the absolute divisor sum is at most its unfiltered upper O(N L).

It is important that all divisor coefficients d from mu_(<=U) must now be z-rough. Hence by Mertens,

    sum_(d<=U, P^-(d)>z) 1/d <= product_(z<p<=U)(1-1/p)^(-1) << 1/eta.

Include d=1. Also sum_(m<=X^v) Lambda(m)/m=O(L). The absolute main error of the first Vaughan term for Delta_z is consequently O(N eta^(-2) exp(-c b/eta)); the second has the same bound. There is no growing factor of L after inserting V(z). Since all endpoints exceed X^v, the standalone small von Mangoldt term is zero. Subtraction of the two equal-cutoff or unequal-cutoff identities now proves

    |T_k - V_u,v(Delta_z)|/N
       << eta^(-2) exp(-c b/eta) + o_eta(1).                 (2)

This is a signed removal: the absolute mass of individual deleted bilinear coefficients is not estimated in (2).

## Removing the entire flat term by its actual Möbius signs

The proper prime powers m>X^v have power-small absolute mass as in Signed-rows.md. For m prime, m>z, so in the flat z-rough bilinear term it is enough to require P^-(r)>z. Fix one endpoint class. For each such r, the prime-number theorem in a reduced residue class modulo the FIXED H, in the cofactor variable m, supplies an expected mass (H/phi(H)) (N/r) h_k(r). Here h_k(r) lies between zero and one. It is the fraction of the endpoint interval in n that survives the clipping m>X^v, equivalently n>r X^v. As a function of r it is monotone; adding an upper bound for m gives total variation <=2. The lower cut r>U can be kept as an interval restriction. For nonempty clips the cofactor range is above X^v, and endpoint positions in m are O(H(P+1)X/r), with P polynomial in L. Ordinary fixed-modulus prime-number-theorem errors are thus O_A(N L^(-A)/r) to any fixed precision, uniformly also when only a short boundary piece is clipped (use the difference of two cumulative prime sums). Even summing with tau(r) over r costs only logarithmic factors.

For any interval of possible r, expand c_U(r)=sum_(d|r,d>U) mu(d), putting r=d l. Both d and l are z-rough. The signed reciprocal sum over d in an interval inside [U,O(H(P+1)X)] satisfies

    |sum_(d in interval, P^-(d)>z) mu(d)/d|
       <= rho_D(u/eta) + o_eta(1),                            (3)

where rho_D is the Dickman function. To see this directly, on a compact range of s the sum up to z^s has the uniform limit

    1 + sum_(j>=1) (-1)^j/j! integral_(t_i>=1, sum t_i<=s) product dt_i/t_i
      = rho_D(s).

Only finitely many j occur at fixed eta, and repeated-prime reciprocal contributions tend to zero. Uniform convergence follows by prime reciprocal summation and the vanishing volumes of boundary strips. Differentiating these finite integrals after multiplying the simplex derivative by s=sum t_i gives s rho_D'(s)=-rho_D(s-1), with rho_D=1 on [0,1]. Positivity also follows from the elementary inclusion-exclusion identity counting integers <=z^s all of whose primes are <=z: the floor errors after division by z^s total at most the proportion of z-rough integers up to z^s, which tends to zero for fixed s>=1 by an upper sieve at a sufficiently small power. Thus rho_D is nonnegative and decreasing. The recurrence implies s rho_D(s)=integral_(s-1)^s rho_D(v) dv for s>=1, giving rho_D(s)<=1/floor(s)!. This proves (3), including for arbitrary endpoints by differencing. We distinguish the Dickman function here from the sieve product and Buchstab function elsewhere in this archive.

The sum over reciprocal z-rough l is O(1/eta) by the Euler product. Thus every interval reciprocal sum of c_U(r) in the filtered model is O(eta^(-1)rho_D(u/eta))+o_eta(1). Partial summation against the clipping function gives

    |V_u,v(B_z)|/N << eta^(-1) rho_D(u/eta) + o_eta(1).       (4)

Without filtering, the same proof uses the fixed-prime-omitted ordinary Mertens bound for sums of mu(d)/d on d>U, giving o_A(L^(-A)) for normalized sums, even uniformly on single rectangular factor bands. In that version d,l must be coprime to 10. Both errors in (2) and (4) go to zero as eta decreases, proving (1) in the stated order of limits. The power saving for squareful filtered rows follows by summing the digital residue bound N p^(-2alpha) over p>X^eta, and using at most one word per modulus p^2>X for each form. Divisor factors and logarithm weights cost X^o(1).

## The finite signed budget, including its discontinuities

For a squarefree filtered row n with j>=2 primes of exponents x_i=log_X p_i, its contribution to V_u,v(A_z) divided by L is exactly

    K_j(x)= -[sum_(S subset {1..j}, sum_(i in S)x_i<=u) (-1)^|S|]
             [sum_(i with x_i>v) x_i].

A prime row has K_1=0. For n/p<=U and n composite the first bracket vanishes whenever p>X^v; no artificial upper cutoff for x_i is needed. The vector sum is 1+O(log L/L). Defining the finite measures mu_(k,j) as (L/N) times the true counting measure on such rows, with exponents ordered or symmetrized, yields V/N=sum_j integral K_j d mu_(k,j)+o_eta(1). Their masses are O_eta(1).

No weak compactness argument may silently discard the discontinuity hyperplanes. Each slab of width 2 delta about a nonempty subset sum u (or about the individual mark threshold v) has true scaled mass O_eta(delta)+o_(eta,delta)(1) for fixed small delta. Indeed tag the squarefree subproduct d in the slab. For d near X^u or X^v, the Selberg upper sieve retaining a sufficiently small fixed power of roughness yields O_eta(N/(dL)) plus summed negligible errors since max(u,v)+delta is strictly below the digital level. Sum 1/d over eligible z-rough squarefree d: it contains a bounded number of factors, all with exponents >=eta; fixing all but one leaves a prime harmonic exponent interval of width O(delta) above eta, with bound O_eta(delta)+o(1) by the ordinary PNT. The other reciprocal sums are O_eta(1). This proves the slab bound. It persists under normalized length averages, so the piecewise linear kernel passes to any weak subsequential limit without a boundary term. There is no asserted absolute continuity for genuine balanced factor sizes elsewhere.

The analogous symmetrized flat j-prime limit on sum x_i=1, x_i>=eta has density 5/(j! product x_i) against dx1...dx_(j-1); at j=1 its mass is 5. This follows by counting the final prime in a fixed reduced residue modulo H, then ordinary reciprocal prime summation over the other boundedly many factors, as described in Signed-rows.md. The ordered-vector convention instead has density 5/(product x_i) on the ordered sector. These are comparator calibrations only. Establishing a lower bound above -5 for the true integrated kernel remains open.

## Absolute removal of the high factor-count tail

For small fixed eta, the effective number of surviving factor types in (1) grows only as O(log(1/eta)). Here the bound is absolute on the true kernel, not a cancellation against the comparator. For a squarefree row with j large factors, choose ell=floor(j/5). A uniform ell-element subset has mean log_X product (ell/j) log_X n <= .21 eventually. Markov's inequality makes at least a quarter of its binom(j,ell) subsets affordable at exponent .30. For each such squarefree tag d<=X^.30 count its true z-rough multiples. Sieve the remaining quotient at z with level X^.07 using the digital theorem at a slightly larger exponent than .37. The dimension-one upper sieve gives a leading upper C N/(eta L d) for small eta, with an absolute C. The sieve may omit tag primes since they already exceed z, and the extra boundary at p=z is harmless by choosing the consistent strict convention. The summed remainder is o_eta(N/L). The reciprocal mass of all ell-prime tags is at most [2 log(1/eta)]^ell/ell! by Mertens and positivity. Thus the genuine scaled j-factor mass has upper limit

    limsup mu_(k,j)(all) << eta^(-1) [2 log(1/eta)/(.8 j)]^ell.

Indeed ell! binom(j,ell)>=(.8j)^ell. For j>=1000 log(1/eta), sufficiently small eta, one has ell>=j/6 and the bracket is <=1/400. As |K_j|<=2^j(1+o(1)), summing that tail costs O(eta^2) in normalized absolute mass. All sums over j are finite when the length limit is taken at fixed eta, so no unproved uniform remainder for a growing number of tags is needed. The absolute constant and factor-count cutoff here are convenient rather than optimal.

## Absolute trimming at the upper end of the marked prime sizes

Fix 0<delta<eta<.02. If X^u<r<=X^(u+delta) and P^-(r)>z=X^eta, every proper divisor of r is at most r/P^-(r)<U. Consequently c_U(r)=mu(r) exactly, including nonsquarefree r. On this strip the marked m=n/r, once higher prime powers are removed, is a prime of size X^(1-u+O(delta)+o(1)). The absolute normalized filtered contribution of the strip has limsup at most C delta/eta for an absolute C.

Indeed for each squarefree r in the strip, the event that m is prime implies no prime up to X^.04 divides m, since m itself is much larger. On the progression r|n apply the genuine one-dimensional upper sieve with sieve limit X^.04 and sieve level X^.10. Primes dividing r may be omitted from its sieve primes; the local product changes by at most 1+o_eta(1) since all such primes exceed X^eta and there are O(1/eta) of them. The leading upper count is C N/(rL) and the remainders summed over r are o_eta(N/L), since .17+delta+.10<alpha/2 and the multiplicities at a combined modulus are divisor-bounded. The mark log m is O(L).

For completeness, the rough-tag reciprocal mass has a bound uniform in its short exponent width. For X^u<=y<=X^(u+delta), the ordinary integer upper sieve for primes <=z gives S(y)=#{r<=y:P^-(r)>z} << y/(eta L). For example use sieve level y^(1/2), with integer progression counting error bounded by one per sieve modulus; the aggregated error O(y^(1/2) times a fixed power of log y) is negligible uniformly in this range. The sieve ratio log(y)/(2 eta L)>4 for eta<.02, so the leading upper constant is absolute. Partial summation, discarding a negative endpoint, gives

    sum_(X^u<r<=X^(u+delta), P^-(r)>z) 1/r
       << 1/(eta L) + (1/(eta L)) integral_(X^u)^(X^(u+delta)) dy/y
       = O(1/(eta L) + delta/eta).

This proves the assertion. In conjunction with (1), choose the budget tolerance first, then eta, then delta small relative to eta times the tolerance, all before taking the length limit. No uniform convergence for jointly varying eta, delta and k is used.
