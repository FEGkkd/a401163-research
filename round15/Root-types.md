# Actual factor counts in the macroscopic empty branch

Use the genuine uniform cohort of round 10. Set L=log X, let J be the number of grid columns (J comparable to L), and let G=product over p<=Y of (1-1/p)^(-1), Y=L^(1/3). Write P for a set of ordered pairs of distinct column INDICES. Index spacing 1 corresponds to a 40-digit prefix difference. In this file r=.19; the same arguments work at any fixed r=theta/2 with .38<=theta<alpha/2. Thus 2r<alpha/2=.382956..., and r<.1915. Fix beta_*=1.006, with X<n_a<X^beta_* eventually. Put A_a=1 if every prime factor of n_a is >X^r, and zero otherwise. The true empty-branch mass is D(P)=sum_P E[A_a A_b]. Let Z=sum A_a and Z_i count those columns squarefree and having exactly i prime factors (Omega counted with multiplicity).

## The true empty branch has positive order-G² mass

Choose a fixed b with 2r<b<alpha/2. At one column apply the lower linear sieve at z=X^r, level D=X^b, neglecting primes <=Y at which all values in the cohort are already units. Every sieving prime has one root; the density product in (Y,z] is (1+o(1)) exp(-EulerGamma)G/(rL). The dimension-one product condition used by the linear sieve is uniform by Mertens (missing small primes only reduces the upper product). The remainder is negligible by the weighted level of round 14, applied at a slightly larger fixed exponent to absorb the cohort modulus T. For b/r in (2,4) the lower sieve function is 2 exp(EulerGamma) log(b/r-1)/(b/r). It follows uniformly in the columns that

    E A_a >= [(2/b) log(b/r-1)+o(1)] G/L.

The coefficient is positive and need not be large. In particular E Z >= c0 G eventually for some fixed c0>0. The one- and two-column upper sieve gives E Z=O(G), and the probability for a fixed distinct pair is O((G/L)^2) uniformly (or the same bound with summable digital errors). Jensen gives E[Z(Z-1)] >= (E Z)^2-E Z. For a sufficiently small fixed epsilon>0 the O(epsilon J^2+J) ordered edges omitted from

    P_epsilon = {(a,b): epsilon J <= |a-b| <= (1-epsilon)J}

cost at most C epsilon G^2+o(G^2). Thus c G^2 <= D(P_epsilon) <= C G^2. This lower bound uses the tiny but positive distribution-level margin 2r<b. It is not uniform in r at the excluded endpoint alpha/4. The ordinary lower linear sieve, not a two-column lower sieve at s=2, is used here. [Kevin Ford, Sieve Methods](https://ford126.web.illinois.edu/sieve2023.pdf)

Squareful columns on this branch have power-small total mass even when multiplied by any fixed power of J. Indeed for p>X^r with Tp^2<=X the round-13 suffix estimate gives O(T^(1-alpha) p^(-2alpha)); sum over integers p>X^r. For Tp^2>X there is at most one word per p and O(X^(beta_*/2)) choices. Both bounds are power-small after division by W0 where appropriate, since alpha>1/2 and beta_*/2<alpha. The same argument after a union bound removes these columns from all fixed-order moments.

## How a single multiplicative character records the actual types

On the surviving squarefree columns 1<=m=Omega(n_a)<=5, since 6r>beta_*. Set F(n)=i^Omega(n); this function is completely multiplicative. Write U=Re F, V=Im F, and lambda(n)=(-1)^Omega(n). Direct evaluation at the five possible counts gives the genuine indicators

    T2=(1+lambda-2U)/4,     T3=(1-lambda-2V)/4,
    C=T2+T3=(1-U-V)/2,     I=T2-T3=(lambda-U+V)/2.

Multiply these functions by A and the squarefree indicator outside the branch, or equivalently allow the power-small squareful error. In particular, with H_a=A_a (U(n_a)+V(n_a)), the actual ordered empty-branch count of all four composite assignments on a symmetric mask satisfies

    4 B_C(P)=D(P)-2 sum_P E[H_a A_b]+sum_P E[H_a H_b]+power-small error.

On this same mask, B22(P)+B33(P) is half the sum of the C_a C_b and I_a I_b moments (with the branch masks). These are identities for ONE true word at two sites. The signed terms have not been bounded sharply enough. An unconditional theorem about the unrestricted average of a multiplicative function over integers does not establish the same estimate with these fixed digital weights, shifts and roughness. The additional bilinear hypothesis used in classical parity-sensitive asymptotic sieves has not been shown here. [Friedlander and Iwaniec, Asymptotic sieve for primes](https://arxiv.org/abs/math/9811186)

A more concrete classification uses primes in (X^r,X^.34] at one surviving column. Let k count those primes and m' be the quotient after removing all of them. The hidden primes exceed X^.34. If k=0, the value is prime or semiprime. If k=1, m'>1 and has one or two factors, so the value is always of type 2 or 3. If k=2 then m'>1 because the marked product is at most X^.68; m' must be prime since 2r+2*.34>beta_*. If k=3, the value is of type 3 precisely when m'=1, otherwise of type 4. If k>=4, neither type is possible. In the k=1 at both sites sector the entire composite-pair count is just its occupancy, and the sum of homogeneous counts is half that occupancy plus half the true lambda(m'_a)lambda(m'_b) moment. Singly feasible mark sizes do not justify multiplying their densities at two sites.

## One-column wrong-type mass gives a genuine subtraction

For i=2,3 let W_i=Z-Z_i, after squarefree removal. If E W_i>=dG on a subsequence, Jensen gives E[W_i(W_i-1)] >= d^2 G^2-O(G). Take epsilon small in terms of d and the fixed site-pair upper bound. At least (d^2/2)G^2 such ordered pairs then remain in the wide macroscopic mask for sufficiently large k, up to decreasing the fixed coefficient. These pairs are true doubly rough rows excluded from the i,i budget. Thus

    Bii(empty,P_epsilon) <= D(P_epsilon)-c_d G^2.

Always W_2+W_3>=Z, so at least one of the two inequalities E W_i>=c0 G/2 holds at every sufficiently large length, and a fixed i works on an infinite subsequence of good lengths. This argument doesn't identify that i or prove both inequalities for the same lengths. If Omega=4,5 columns have positive mean on the G scale, both receive a saving. Under failure of H3, on the remote grid for sufficiently large source lengths each row contains at most one prime. The total prime/rough ordered pairs then have mean O(G), which is negligible at order G^2, but cannot freely be dropped in an order-G threshold.

For every fixed m>=3 one also has E Z^m=O_m(G^m). To see this expand by the number k<=m of distinct columns. Apply a k-dimensional upper sieve at a sufficiently small fixed power X^c, c<r, weight support X^.05 and k c<.02. Every prime >Y has k forbidden roots except when dividing the product of finitely many repdigit gaps. The reciprocal sum of exceptional primes is uniformly bounded using Y<p<=L^2 and the log size O_m(L) of that product. The inverse local product is comparable to (L/G)^k. Under the normalized Selberg-denominator product measure the mean log modulus is <=k c L+O_m(1); Markov retains a fixed positive fraction at X^.05. The digital remainders are superlog-small in aggregate. Therefore each distinct tuple costs O_m((G/L)^k) and the stated moment follows by summing. Moment interpolation gives

    Bii(empty,P) <= E Z_i^2 <<_m G^2 (E Z_i/G)^((m-2)/(m-1)).

A type with o(G) marginal count has o(G^2) pair count. These deductions constrain actual type allocations but leave open which composite types carry the macroscopic mass and how large their signed covariance is.
