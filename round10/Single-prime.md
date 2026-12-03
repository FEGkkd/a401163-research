# An all-length single-prime formula with an additive o(1) error per row

Use Counts.md throughout. Put G=product_(p<=Y)(1-1/p)^(-1), U=exp(L^.6), V=X^.36. Define c_U(r)=sum_(d|r,d>U) mu(d), and for every column form the signed sum on genuine words

    J_a = sum_(w in W) sum_(rm=n_a(w), r>U, m>V) c_U(r) Lambda(m).

For all k tending to infinity the actual prime incidence count satisfies

    H/W0 = kappa G + (1/W0) sum_(a in I) J_a/log Z_a + o(1).       (1)

The main term grows as (kappa exp(gamma)/3) log log X. No theorem about primes in the digit set, or in a growing residue class, enters its evaluation.

## Proof

With Dirichlet convolution, log=1*Lambda and 1*mu is the convolution identity. Split mu at U and Lambda at V to obtain, on n>V,

    Lambda = mu_(<=U)*log - mu_(<=U)*Lambda_(<=V)*1 + c_U*Lambda_(>V).

The first two terms use divisibility at moduli <=UV. For d prime to all p<=Y the density on W is M/d with error <=E(Td), and otherwise is zero. Since TUV<X^.37, the round-nine weighted discrepancy bound is o_A(M/L^A). In the second convolution the absolute grouped coefficient at modulus e is <=sum_(m|e) Lambda(m)=log e. In the first term replace log(n_a/d) by log(Z_a/d). The relative width of n_a around Z_a is O(10^(-a)), and summing over d<=U costs O(M log U). Since a>=75+floor(log(k+1)), the resulting error O(M L^(.6-log 10)) is o(M) uniformly. These estimates do not need an arbitrary logarithmic saving in the freezing error.

Write S0=sum_(d<=U, Pmin(d)>Y) mu(d)/d, including d=1, and S1=-sum over that range of mu(d)log d/d. The main terms from the first two convolutions are

    M [ S1 + S0( log Z_a - sum_(m<=V,Pmin(m)>Y) Lambda(m)/m ) ].

They equal MG+o(M). Here is the truncated Möbius calculation. The rough Möbius function is mu convolved with the indicator of Y-smooth integers. The classical zero-free-region prime number theorem for mu, followed by partial summation and the expansion 1/zeta(1+s)=s+O(s^2), gives sum_(n<=v)mu(n)/n=o_A((log v)^(-A)) and sum_(n<=v)mu(n)log(n)/n=-1+o_A((log v)^(-A)). In the convolution split the smooth factor b at sqrt(U). Below this cutoff apply these estimates uniformly at v=U/b; the smooth harmonic sum is G and its logarithmic moment is O(G log Y) by the Euler product. Above the cutoff use Rankin with exponent, for instance, 1/(2log Y): the smooth reciprocal mass beyond sqrt(U) is bounded by exp(-c log U/log Y) times a fixed power of log Y, as follows from the Euler product at 1-1/(2log Y). Additional logarithmic weights and the elementary inner harmonic sums cost only fixed powers of L (for the complete tail with an extra log b, use half the Rankin exponent). Consequently S0=o_A(L^(-A)), S1=G+o_A(L^(-A)). This proves the required MG contribution.

Prime powers n=p^j with j>=2 contribute at most O(X^.5025 L^2) per column up to harmless logarithmic factors: w -> n is injective, n << X^1.005, and the number of higher powers below x is O(sqrt(x) log x). Thus this mass is negligible relative to M. For a genuine prime n, log n/log Z_a=1+O(10^(-a)/L); even the crude count W0 per position gives o(W0) error on the full grid. After division by log Z_a and summation, the uniform o(M) errors are o(W0). Use the reciprocal-grid estimate in Counts.md. This proves (1).

One can also restrict the inner m in J_a to primes p>V with weight log p, with an additional o(M) per column. For every prime power v>V, v<=X, low-digit completion gives O(N/v^alpha) possible genuine w in one residue mod v (large powers of 2,5 or a prime <=Y cannot divide n). For v>X there is at most one. There are O(sqrt(D) log D) higher powers in a dyadic interval [D,2D], and |c_U(r)|<=tau(n)=X^o(1). Summation gives O(X^o(1)[N V^(.5-alpha)+X^.5025])=o(M).

## What would suffice

Failure of H3 forces 0<=H/W0<=1 for every large k. Thus the normalized signed term in (1) would have to be in [-kappa G+o(1),1-kappa G+o(1)]. The stronger divergence asked for is equivalent to the right side of (1) being unbounded. In particular saving any fixed fraction of the negative main term on infinitely many k suffices. A strict limsup above one suffices for H3 even if it is bounded.

The proper factors are a real obstacle. On n=pq with U<p<=V<q, the bilinear contribution is -log q. With two distinct primes p,q>V it is -log n. Hence simply discarding this term, or treating its coefficients as positive, would give an invalid lower bound. Formula (1) is an evaluated Type I contribution and a specified remaining Type II estimate. Generic limitations on deriving prime lower bounds from Type I alone are discussed by [Ford and Maynard](https://arxiv.org/abs/2407.14368); they establish no impossibility theorem for this particular digital family.
