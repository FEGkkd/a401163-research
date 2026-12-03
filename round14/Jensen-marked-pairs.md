# Jensen recovers true rough-tag denominators beyond the pair modulus level

All probabilities below use the original uniform certified rows and the full grid. Write J for the number of columns; J is comparable to L. Keep the fixed candidate threshold eta, alpha=log(1340594)/log(10^8), G, T and X from round thirteen. In particular alpha/2=0.3829560794... . No numerical-length survey is used.

## 1. A one-site theorem with a genuinely larger pair range

Fix delta>0 and theta=alpha/2-delta>0. At each column a select, deterministically before averaging rows, a family D_a of squarefree tags d<=X^theta. Each tag has either one or two prime factors, all exceeding X^eta. One may fix a single tag type throughout. Put

    H_a = sum_(d in D_a) 1/d,  S = sum_a H_a,  Hbar=S/J.

Every H_a is O_eta(1). Set

    z_delta = X^[delta/(40 log G)],
    rho = product_(Y<p<z_delta) (1-1/p),
    M_a(w) = 1_(n_a is z_delta-rough) sum_(d in D_a) 1_(d|n_a),
    M = sum_a M_a,  m=E M.

For large k, z_delta<X^eta and rho is comparable, with delta-dependent constants, to G log G/L. The single-site marked sieve gives

    sum_a |E M_a-rho H_a| = o(1),
    m=rho S+o(1).                                             (1)

The proof of the weighted distribution estimate in round9/Stronger-level.md works at every fixed level X^lambda with lambda<alpha/2, not only lambda=.37: choose its divisor-weight epsilon so lambda(1+epsilon)<alpha/2. Apply the fundamental lemma at level X^(delta/2). Its parameter is 20 log G and its relative error is O(G^-20). All tag/sieve moduli are at most T X^[theta+delta/2]<X^[alpha/2-delta/3] eventually. Tag prime factors exceed z_delta, so the tag and sieve parts of a modulus are disjoint; regrouping its decompositions costs a fixed divisor power. The total digital remainder is o(1) after normalizing and summing columns. The main harmonic sums are bounded. These observations prove (1).

The dependence of z on delta avoids a precision problem: using the old fixed .01/log G exponent and only an exp(-s) fundamental-lemma error would give G^(-O(delta)), which need not be summable to additive o(1) for arbitrarily small fixed delta.

## 2. The pair lower bound is on actual rows

There is a fixed K_eta such that 0<=M_a<=K_eta. Indeed n_a<<X^1.005 has only O_eta(1) distinct prime divisors above X^eta, and at most their binomial number of two-prime tags. Thus

    E sum_a M_a^2 <= K_eta m.

Apply Jensen to M. The ordered distinct-column rough-tag mass D before the coprimality restriction satisfies

    D = E[M^2-sum_a M_a^2] >= m^2-K_eta m.                    (2)

Pairs with gcd(d,e)>1 have total mass X^(-alpha eta+o(1)). A shared tag prime p>X^eta divides R_|b-a|<X^.005. There are O_eta(1) possibilities for each column pair. The deterministic residue estimate bounds the probability of each such p-divisibility by O(T^(1-alpha)p^(-alpha)); bounded tag multiplicity and O(J^2) pairs preserve the power saving. Therefore the coprime true-box denominator D_coprime obeys the same lower bound, up to an additive power-saving error.

In particular, if Hbar is bounded below by a positive constant,

    D_coprime >= (1-o(1)) rho^2 S^2
                is comparable from below to G^2(log G)^2.    (3)

This conclusion allows de as large as X^(alpha-2delta). It makes no equidistribution assertion at modulus Tde. It uses one-site distribution and the positivity of the row sum.

## 3. Long spacings and sparse tag families

One marked column and a second rough column can also be sieved using only the modulus d, with the second tag condition dropped. The same level margin proves, after summing tags, a two-column upper bound

    E[M_a 1_(n_b is z_delta-rough)]
        <= C_eta,delta rho^2 H_a + digital remainder.        (4)

Here the local collision factor is uniformly bounded. The aggregate remainders over all a,b are o(1). Since M_b<=K_eta 1_(n_b is z_delta-rough), discarding a deterministic edge set with at most O(h) outgoing edges at each a costs at most

    O_eta,delta(h rho^2 S)+o(1).                             (5)

The first h and last h grid spacings have this property. Consequently, whenever

    G log G Hbar -> infinity,   h/J=o(Hbar),                 (6)

their deletion preserves the lower bound (1-o(1))rho^2 S^2. Fixed positive Hbar permits h=J/G^3, or any h=o(J). It also permits some fixed macroscopic window [epsilon J,(1-epsilon)J], with epsilon>0 sufficiently small depending on the family and the upper-bound constant; its retained denominator is a positive proportion of rho^2 S^2. The argument does not prove the same for every prescribed macroscopic spacing window.

For candidate numerators there is a sharper sparse-family upper bound than simply forgetting both tags. Put a fixed-power sieve on both columns while keeping the tag at column a. Choose its small-prime cutoff depending on delta and below X^eta, so the one-tag modulus still lies below the available level. The same harmonic summation gives

    N_D <= C_eta,delta (JG/L)^2 Hbar + o(1)
         = O_eta,delta(G^2 Hbar)+o(1),                       (7)

where N_D counts any exact two-candidate kernel attached to the tags, with bounded tag multiplicity. In particular it covers the unique double-prime kernels below. Only one tag is retained in proving (7).

Let q_ab(d,e) be the exact conditional probability of that kernel inside its true coprime rough box, with value zero for an empty box. The genuine box-mass-weighted average over the retained long spacings is exactly N_D/D_coprime,long. From (2), (5) and (7), under (6),

    average_true_boxes q_ab(d,e)
        <<_eta,delta 1/[Hbar (log G)^2].                    (8)

For fixed positive harmonic mass this is O((log G)^-2). For sparse families the Hbar^-1 factor improves the Hbar^-2 loss obtained by using the completely unmarked candidate-pair bound. When Hbar(log G)^2 is small, (8) may give no improvement over q<=1 even though the rough denominator is large.

## 4. The exact homogeneous regions covered

For type 22 take one-prime tags p in (X^eta,X^theta]. Since theta<1/2 and n_a>X, a prime quotient n_a/p is larger than p. Thus each tagged semiprime is represented exactly once. The numerator in (8) is exactly the ordered homogeneous pair mass with both smaller primes <=X^theta, apart from the proved shared-factor deletion.

For type 33 take tags d=rs with X^eta<r<s and rs<=X^theta. A prime quotient is larger than d and hence than r,s. Again the representation is unique. Here (8) bounds the exact double-prime conditional fraction for pairs whose two-smallest-prime products both lie below X^theta.

The unrestricted harmonic tag masses have positive limits, when the indicated ranges are nonempty:

    H_2 -> log(theta/eta),
    H_3 -> (1/2) integral_(eta to theta-eta)
                       log((theta-u)/eta) du/u.

For a column of logarithmic size beta in [1,1.005+o(1)], the corresponding flat candidate integrals from round thirteen are

    K_2^theta(beta) = integral_(eta to min(theta,beta/2))
                                      du/[u(beta-u)],
    K_3^theta(beta) = integral_(eta<=u<v, u+2v<=beta,
                               u+v<=theta)
                                      du dv/[uv(beta-u-v)].

These describe the regions only; no flat-to-true prime transfer has been inserted. The 22 band theta<u<=beta/2 and the 33 region u+v>theta have positive fixed exponent area. In particular balanced triples are excluded from the double-prime-tag construction.

There is a different useful whole-33 statement. Tag a triple by its least prime r. This satisfies r<=n_a^(1/3)<=X^.3351 for large k. If theta>.3351, these single-prime tags lie within the one-site theorem. Use the exact kernel that n_a/r is a squarefree semiprime whose two factors are both larger than r. Each triple then has exactly one tag, and the same Jensen argument covers the complete B33, with the harmless cofactor endpoint and shared-factor exclusions. This is a conditional double-SEMIPRIME estimate. It must not be called a double-prime estimate or used to assert distribution for the product of two smaller factors.

## 5. Sparse cofactor relations can be removed at power cost

Suppose tags in a homogeneous family have exactly r prime factors, r=1 or 2. Let an oriented relation on distinct coprime tags have at most K incoming and K outgoing edges at each tag; it may depend on the column pair. Since de<=X^(2theta)<X^alpha, Tde<X eventually. The deterministic residue bound and 2xy<=x^2+y^2 give, per column pair,

    sum_(related d,e) Pr(d|n_a,e|n_b)
      <= C T^(1-alpha) K sum_(n>X^(r eta)) n^(-2alpha)
      <<_eta T^(1-alpha) K X^[-r eta(2alpha-1)].              (9)

The full-grid bound has an extra O(J^2). Therefore relations with

    K<=X^[r eta(2alpha-1)-epsilon]

have power-saving total rough-tag and candidate mass. The estimates also apply to |d-e|<=X^gamma below that exponent. Unlike the old least-factor 22 estimate, no modulus-above-X correction is needed in this accessible cofactor range. Deleting these pairs does not change (3) or (8).

## 6. Why this does not yet give the requested signed criterion

The denominator recovery is new information about true rough boxes beyond the direct pair-distribution range. It does not recover a signed estimate for their exact factorization kernels. Formula (8) bounds their average using the already-known candidate numerator upper bound (7). Multiplying that conditional bound back by its actual denominator simply returns the same numerator bound. Replacing the denominator by its Jensen lower bound in an upper estimate would reverse the needed inequality.

Moreover a flat-model double-prime fraction has this same order (log G)^-2. An order bound with an unspecified constant does not give the strict comparison to the calibrated kappa_2,kappa_3 constants, and still less the order-G saving required when the whole-prime surplus is bounded. The positive complementary balanced regions remain for the double-prime formulation. The entire-33 least-prime version removes that coverage issue but supplies no signed covariance estimate for its semiprime cofactors. Thus the argument proves (1)-(9), including long-spacing and sparse-family refinements, but neither proves nor disproves 2p2<(c-t)(c-t-1).
