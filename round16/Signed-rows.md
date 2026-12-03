# The genuine signed budget by the small prime factors of a row

Here A, B, X, N, H and U=X^u (u=.17) are exactly the sixth-round prime-correlation family. Each of A and B has total mass 2N, one mass N in each of two unit residues modulo H=10^6; H/phi(H)=5/2. Write L=log X. All endpoints n have log n=L+O(log L) and size X^(1+o(1)). An interval restriction on a marked prime always refers to its log_X size. Estimates in this note hold as the block length tends to infinity without assuming H3. We state separately any use of its potential failure.

## Exact sign on composite rows

Higher prime powers m=p^j>U, j>=2, in the bilinear sum have total absolute A- or B-weighted contribution o(N), in fact with a power saving. For m<=X the digital suffix bound is O_D(N m^(-alpha)) per residue and endpoint. It applies since m is coprime to the decimal radix whenever it divides an endpoint. In a dyadic range [M,2M] there are O(M^(1/2) log M) proper prime powers. The tail costs N X^(-u(alpha-1/2)+o(1)) with the X^o(1) accounting also for all coefficient and divisor factors. For m>X there is at most one word per endpoint and modulus and O(X^(1/2+o(1))) possible powers. The flat counts satisfy the same upper bounds. We may likewise remove all endpoints divisible by p^2 for p>U (their total weighted contribution is power-small), and all prime-power endpoints of exponent >=2. This does not remove numbers with arbitrary small repeated primes.

Put M_u(n)=sum_(d|n,d<=U) mu(d) and s_u(n)=product of the DISTINCT prime divisors of n at most U. If p>U is a marked prime dividing a composite n, n/p>1. Since the divisors below U do not see p, c_U(n/p)=-M_u(n). This coefficient is zero also if 1<n/p<=U. At a prime endpoint the bilinear sum has no term. Consequently the row contribution on the remaining composites is exactly

    -M_u(n) sum_(p|n, p>U) log p.

It is zero for 1<s_u(n)<=U. For s_u(n)=1 the contribution from a composite is -log n after the power-small deletions. For s_u(n)>U the coefficient can have either sign. For instance, exactly two distinct small primes give -M_u=1. Exactly three distinct small primes give -M_u=2 minus the number of pairs of those primes whose product is at most U. In either case this describes the sign, not their unknown abundance. For any small prime l dividing n, cancellation in divisor pairs d,ld gives the useful restriction

    M_u(n)=sum_(d|n, (d,l)=1, U/l<d<=U) mu(d).

Let R_A be the A-weighted log mass of all U-rough endpoints INCLUDING primes, and P_A the A-weighted prime log mass. Let C_A be the actual signed bilinear contribution from rows with s_u(n)>U. The full raw flat bilinear is o(N), also on fixed log-scale rectangles as in the companion filtration note (unfiltered Mertens estimate). The original Vaughan identity therefore gives

    T_A=P_A-5N+o(N),        T_A=-(R_A-P_A)+C_A+o(N),
    C_A=R_A-5N+o(N).                                         (1)

This is a calibration, including the sign, for a genuine subset of the rows. In particular, a proposal to prove C_A>=R_A-5N+cN for fixed c>0 is incompatible with (1). The corresponding formula for B is C_B=R_B-5N+o(N); (1) does not give a positive lower on C_A-C_B.

## An unconditional positive signed term from marks above .18

Apply the one-dimensional lower linear sieve to each genuine endpoint at X^u with level X^theta, theta=.38<alpha/2. The only absent local primes are 2,5. On every other prime the local density is 1/p; the sieve product is (5/2)e^(-EulerGamma)/(uL)(1+o(1)). The digital remainder holds with any fixed divisor power, uniformly at this level by the earlier block argument. With 2<s=theta/u<4 the function f(s)=2e^EulerGamma log(s-1)/s is positive. Summing both endpoints and weighting by log n gives

    R_A/N >= (10/theta) log(theta/u-1)+o(1).

In particular the right side exceeds 5. To localize (1), let v=.18. The signed raw contribution for U<p<=X^v is o(N), even after inserting coefficients of absolute value <=1 depending arbitrarily on p. Indeed all its q=n/p exceed U, and summing against -M_u expands into counts at moduli pd<=X^(u+v). The total error after weighting by log p is superlog-small by the weighted digital level and bounded divisor-power regrouping. The main term at each p is -(2N/p) sum_(d<=U,(d,10)=1) mu(d)/d, with a superlogarithmic saving from the fixed-prime-omitted Mertens estimate. In this low band the signed small-radical-crossing mass thus equals the positive marked log mass carried by U-rough endpoints, up to o(N).

This latter mass admits the upper bound

    <= [10 log((theta-u)/(theta-v))+o(1)] N.                 (2)

For p in a fixed exponent cell [t,t+e], condition on p|n. The remaining n/p must be U-rough, except that allowing or excluding a repeat of p has power-small cost. For the quotient, primes <=U other than 2,5 have one forbidden class. The one-dimensional upper sieve at level X^(theta-t-e) has 0<s=(theta-t-e)/u<3 and F(s)=2e^EulerGamma/s. Its main upper probability summed over the two endpoints is 10/[p L(theta-t-e)] times N. Summing log p over the cell costs a factor eL+o(L) after prime reciprocal summation. All digital remainders are at moduli <=X^theta with divisor-power multiplicity. First take the length to infinity at fixed mesh and then the mesh to zero. This proves the limsup coefficient in (2). [Ford, linear sieve](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf)

Subtract (2) from (1). On the s_u(n)>U rows, the genuine signed contribution of ONLY p>X^.18 obeys

    liminf C_A(p>X^.18)/N
      >= (10/.38) log(21/17)-5-10 log(21/20) > .05.         (3)

The last elementary inequality follows from log(21/17)>2*(2/19+(2/19)^3/3) and log(21/20)<1/20. No assumption concerning prime distribution on genuine words enters (3). It bounds just one signed part of T_A. The negative part on the genuine U-rough composites still has the same main scale.

## Flat sizes and meaning of the sign

As a useful comparison, in the flat model the unsigned rough-composite marked log mass in a fixed band I inside (u,1-u) is

    [ (5/u) integral_I omega((1-t)/u) dt + o(1)] N,          (4)

where omega is Buchstab's function. To obtain this, fix a marked prime p at exponent t. Its cofactor consists of some bounded number of primes exceeding X^u. Count its possible factorizations by fixing all but the final prime and using the fixed-modulus H prime number theorem on the remaining interval (relative width comparable to an inverse power of L and final prime >=X^u). Repeated large-prime factors are negligible. Equivalently, the unordered j-prime density of the cofactor at exponent b=1-t, in units G0/L with G0=H/phi(H), is (1/j!) times the simplex integral of 1/(x1...xj), xj=b-sum_{i<j}xi, all xi>u, against dx1...dx_(j-1). For j=1 this is 1/b. Partial summation makes the moving endpoint constraints harmless, since log n/L=1+O(log L/L) and fixed-width boundary strips have vanishing volume. Summing those finite densities gives omega(b/u)/u by the Buchstab recurrence (or keep the finite integrals). Finally sum log p/p with the two endpoint normalizations. For the extreme band 1-2u<t<1-u the cofactor must be prime, and (4) reduces to 5 log 2 N+o(N). Endpoint strips are treated by letting their fixed width tend to zero. The full flat signed sum cancels, so the crossing sector offsets this negative flat rough contribution. It is not valid to carry the flat factor distribution across to the digit-restricted words.

The estimates with fixed positive slack also work inside every prescribed prefix/suffix context leaving >=.997k consecutive independent certified blocks. The relative weighted level there still exceeds X^.38 because .997 alpha/2>.38; translating the free block and multiplying by a power of the base preserve the additive-character proof for moduli coprime to 10. Normalize by the true number of free words in the context. In the original Vaughan comparison one may use the full flat global B scaled by the ratio of word counts: its divisible-count main terms match, and log n is frozen at the same global log(HPX) with O(1/P) error for both measures. This does not assert prime equidistribution in an extremely thin digit cell. All the signed identities concern normalized sums and retain their force under averaging over lengths with the same normalization.

## At most 3.5N of the negative rough mass comes from five factors

Let R5 be the A-weighted log mass of U-rough endpoints with exactly five prime factors counted with multiplicity. The squareful exceptions cost o(N) as above. There are no U-rough endpoints with six factors for large k, since 6u=1.02 and log_X n tends uniformly to 1. On a five-factor squarefree endpoint write t_p=log_X p and let a=.23. Its five factors obey

    sum_(p|n) (a-t_p)_+ >= 5a - log_X n = .15 + o(1).

Bound the sum of this nonnegative weight over all U-rough rows using the tagged upper sieve in (2). On t in (u,a), prime reciprocal summation gives dt/t instead of the dt contributed by the log p mark in (2). Weight each row by log n=L(1+o(1)). Then

    limsup R5/N <= [10/(5a-1)] integral_u^a (a-t)/[t(theta-t)] dt
       = [10/.15] [(.23/.38) log(23/17) + (1-.23/.38) log(15/21)] < 3.5.

The residual sieve has s=(theta-t)/u between .15/.17 and .21/.17 throughout, in the valid upper range. Upper Riemann sums in exponent cells followed by a vanishing mesh give the displayed inequality. For the numerical comparison one may use log(23/17)<.303 and log(21/15)>.336, both following from the convergent expansion of log((1+y)/(1-y)) at y=3/20 and 1/6. The total genuine U-rough log mass has lower limit above 5.55N by the earlier lower sieve. Thus the rough mass with at most four factors has lower limit greater than 2.05N. Under eventual failure of H3 the surviving rough classes have two, three or four factors. The 3.5 bound also controls the magnitude of the negative contribution from the entire five-factor rough class with marks restricted to p>X^.21, since their marked log weights total at most log n. It gives no upper bound on the two- through four-factor mass.

At v=.21 the same estimate improves further. Four marked factors would give log_X n>4(.21)+.17=1.01. Thus at least two of the five factors are unmarked and each has exponent at least .17. The negative marked log mass is consequently at most (.66+o(1)) times R5, giving a limsup strictly below 2.31N by the elementary bound above (about 2.206N with the exact integral).

For an exact bound below 2.207, put P(y)=2(y+y^3/3+y^5/5). The log with positive coefficient in the integral is at most P(3/20)+2(3/20)^7/[7(1-(3/20)^2)]; the log subtracted is at least P(1/6). These follow termwise from the absolutely convergent series for 2 artanh y. The rational comparison after multiplying by .66 is recorded in CutoffBudget.lean.
