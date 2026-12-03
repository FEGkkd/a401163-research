# Absolute pair decorrelation for roughness, and the arithmetic-tag gap

This is an independent audit of the proposed improved order estimate. It uses the genuine rows and the weighted distribution theorem of round9/Stronger-level.md. Write J=|I|, so J is comparable to L, and put

    z = X^(.01/log G),
    rho = product_(Y<p<z) (1-1/p),
    A_a = {n_a has no prime factor below z},
    R = sum_(a in I) 1_(A_a).

Choose the cutoff nonintegral to avoid endpoint conventions. Primes at most Y are already excluded. All expectations below are on the uniform genuine rows; no flat replacement is made. The constant .01 is only a convenient choice. In particular rho is comparable to G log G/L and m=J rho is comparable to G log G.

## 1. The improved order tail is valid

For p>5 let e_p=ord_p(10^40). For dyadic V,E, primes V<p<=2V and E<=e_p<2E are among the prime divisors of

    product_(1<=n<=ceil(2E)) (10^(40n)-1).

Its logarithm is O(E^2). Distinct primes in the interval each contribute at least log V, regardless of their multiplicity in that product. Thus their number is O(E^2/log V). The elementary prime counting upper bound gives O(V/log V) independently. Consequently

    sum_(V<p<=2V) 1/(p e_p)
      << sum_(dyadic E) min(V,E^2)/(V E log V)
      << 1/(sqrt(V) log V).

Split the last sum at E=sqrt(V); both geometric tails have this size. Summing dyadic V above Y proves

    sum_(p>Y) 1/(p e_p) << 1/(sqrt(Y) log Y).                 (1)

This is a convergent infinite sum. No distribution theorem for multiplicative orders, unproved order lower bound, or finite survey is used. The argument handles p dividing 10^40-1 as well; they eventually lie below Y.

## 2. Uniform two-sided sieve precision

For columns at t grid steps apart the roots coincide modulo p>Y precisely when e_p divides t. Let nu_ab(p) be 1 in that case and 2 otherwise, and set

    V_ab = product_(Y<p<z) (1-nu_ab(p)/p).

Apply the dimension-two fundamental lemma with level X^.1. The parameter is s=10 log G, and its relative error is O(G^-10), uniformly in a,b. The dimension hypothesis has a uniform constant because nu_ab(p)<=2 and deleting presieved primes only decreases its upper product. At squarefree d every one of the nu_ab(d) forbidden CRT classes has digital discrepancy at most E(Td). Since T X^.1<X^.37 eventually, the weighted distribution estimate absorbs all these remainders. Normalizing by W0 gives an error epsilon_L bounded by exp(-c sqrt(L)+O(Y)) after fixed powers of L; in particular J^2 epsilon_L=o(1). The single-column argument has the same error control. Thus

    Pr(A_a) = rho (1+O(G^-10)) + O(epsilon_L),
    Pr(A_a and A_b) = V_ab (1+O(G^-10)) + O(epsilon_L).        (2)

The cited fundamental lemma is stated explicitly with error exp(-s) in [Sofos, Lemma 6.1, page 31](https://arxiv.org/pdf/1602.03140). That precision suffices here. At this fixed cutoff, this weaker statement alone does not give all fixed factorial moments: the accumulated error of an m-th moment is O((G log G)^m G^-10), which tends to zero for m<10. A central limit claim based on all moments would need a stronger lemma or another argument.

## 3. A stronger conclusion than the total second moment

Define

    B_t = sum_(Y<p<z, e_p|t) 1/p,
    Q = product_(Y<p<z) (1-1/(p-1)^2).

The exact local formula is

    V_ab/rho^2 = Q product_(Y<p<z, e_p|t) (p-1)/(p-2).

Uniformly over the permitted t, B_t=O(1). Indeed primes up to L^2 have bounded reciprocal sum between Y=L^(1/3) and L^2, and for primes above L^2 the logarithm of the repdigit R_(40t), which is O(L), bounds their number. Hence

    |V_ab/rho^2 - 1| << 1/(Y log Y) + B_t.

Before taking any cancellation, sum absolute values over ordered column pairs. Since a distance t has at most 2J ordered pairs,

    sum_(a!=b) B_(|a-b|/40)
      <= 2J sum_(p>Y) floor(J/e_p)/p
      << J^2/(sqrt(Y) log Y),

where (1) was used. Combining with (2) proves

    sum_(a!=b) |Pr(A_a and A_b)-Pr(A_a)Pr(A_b)|
      << (J rho)^2 [1/(sqrt(Y) log Y)+G^-10] + o(1)
       = o(1).                                               (3)

The last equality is absolute, because G is comparable to log Y and Y=L^(1/3). This is stronger than cancellation in the sum of covariances. It holds for any deterministic collection of ordered column pairs, simultaneously, and for any deterministic pair weights bounded in absolute value by one. In particular, every macroscopic lag sector has its independent rough-pair prediction with additive o(1) error. The full grid satisfies

    E[R(R-1)] = (E R)^2 + o(1),
    Var R = E R + o(1),                                      (4)

because sum_a Pr(A_a)^2=O((G log G)^2/L)=o(1). Uniformly for every deterministic column subset K, Var(sum_(a in K)1_(A_a)) equals its mean plus o(1), and the covariance between counts on two disjoint deterministic subsets is o(1).

## 4. Why this does not yet budget composite P2/P3 pairs

Let C_a be the actual polynomially rough squarefree P3-candidate event, and J_a its composite subevent. For all sufficiently large k, C_a is contained in A_a. However, the masks 1_(C_a), 1_(J_a) depend on the row and on its large-prime factorization. They are not deterministic column-pair weights of the sort allowed in (3). Inserting these masks into its proof replaces the known CRT discrepancy by a discrepancy already restricted to P2/P3 factorizations. No such estimate follows from the digital distribution theorem.

The scale also matters. Write c=E sum C_a, comparable to G, and p2=E binom(sum J_a,2). The exact sufficient criterion from Many-spacings.md is

    2 p2 < (c-t)(c-t-1)
          = c^2-(2t+1)c+t(t+1).

The known rough count has mean comparable to G log G, so even its accurately evaluated pair mass is a factor (log G)^2 too large as a direct upper bound. Moreover, even hypothetical candidate decorrelation with all candidates composite gives 2 p2=c^2+o(1), which misses the strict criterion by order G. Independence supplies no required negative sign.

For a precise logical test, take independent Bernoulli rough events of probability rho at J columns and independently mark each rough event with probability theta=c/(J rho). Declare every mark composite. This abstract model has zero off-diagonal rough covariance, candidate mean c, candidate factorial moment c^2(1-1/J), the available candidate moment orders, and zero primes. It is not a construction on genuine numerical rows; it proves only that rough second-moment information and candidate order bounds do not logically imply a prime lower bound. Real arithmetic information distinguishing the tags is indispensable.

The local correction itself cannot supply the missing order-G sign: its total effect on the rough factorial moment is bounded in absolute value by o(1). No strict long-lag budget for the actual composite P2/P3 tags is proved in this note. The new result is the absolute-sum estimate (3), with the tag-dependent discrepancy identified as the remaining obligation.
