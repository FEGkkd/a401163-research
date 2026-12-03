# Extending the true marked envelope to the available Type I limit

This note keeps the original uniform certified words, cohort, full column grid, and fixed candidate roughness exponent eta. It proves a wider range for the genuine two-quotient formula of round thirteen. It does not estimate the remaining conditional primality probabilities or prove the required full B22/B33 budget.

Write alpha=log(1340594)/log(10^8)=.7659121589..., L=log X, Y=L^(1/3), T=7P, G=product_(p<=Y)(1-1/p)^(-1), and J=|I|=O(L). A tag is either one prime greater than X^eta or the product of two distinct such primes. Products of two tag primes are represented once.

## 1. Every fixed Type I level below alpha/2 remains available

For every fixed theta<alpha/2 and fixed integer A>=0,

    sum_(m<=X^theta, (m,10)=1) tau(m)^A E(m)
      << N exp(-c_(theta,A) sqrt L).                         (1)

Here E is the maximum-residue digital discrepancy. The proof of round9/Stronger-level.md already gives this statement: replace its .37 by theta and choose the fixed divisor-loss exponent delta>0 so that theta(1+delta)<alpha/2 and 1-2alpha+delta<0. The small-denominator contraction and the dyadic large-sieve argument are otherwise identical. The exponent alpha/2 is approximately .3829560794. No additional Fourier property of the alphabet is assumed.

## 2. A convenient explicit enlargement from .25 to .38

Take

    theta=.3825,     D_sieve=X^.002,
    z=X^(.0001/log G),
    rho=product_(Y<p<z)(1-1/p).

At sufficiently large k, z<X^eta, T X^(.38+.002)<X^.3825, and the dimension-two fundamental-lemma parameter is 20 log G. For distinct columns a,b and coprime tags d,e with de<=X^.38, let

    B_ab(d,e)=Pr(d|n_a, e|n_b, n_a and n_b both z-rough).

Then

    sum_(a!=b) sum_(d,e admissible)
        |B_ab(d,e)-rho^2/(de)| = o(1).                     (2)

All four ordered tag-type choices may be included simultaneously. The sum may be restricted to any deterministic long-lag sector or any deterministic tag region. Bounded signed coefficients depending on the exact column and tag indices may be inserted.

To prove (2), imposing the cohort and the two tags leaves one residue modulo Tde. Every sieving prime is coprime to de. Its one or two forbidden roots are exactly those of the untagged two-column sieve; let V_ab be their local product. The fundamental lemma gives main term V_ab/(de), relative error O(G^-20), and remainder controlled by (1). The harmonic sum of all tags up to X^.38 is O_eta(1), and therefore the sum of 1/(de) is O_eta(1).

For u=dem, with m the sieve modulus, the part supported below z is uniquely m. The remaining at most four primes can be assigned to d,e in at most 16 ways. Thus summing all digital errors costs only a fixed divisor-power weight at Tu, not the number of boxes. The sum over column pairs costs O(L^2), absorbed by the stretched-exponential remainder after division by W0~N/T.

The main errors total O((J rho)^2 G^-20)=o(1), since J rho=O(G log G), with a fixed constant depending on .0001. Finally round13/Correlation-audit.md proves

    sum_(a!=b)|V_ab-rho^2|
      << (J rho)^2/(sqrt Y log Y)=o(1).

Its proof uses only the form of the roots and the size of rho; the smaller fixed coefficient .0001 in log z does not change its validity. This proves (2).

## 3. The full fixed Type I exponent is approachable

For any fixed theta<alpha/2, instead use

    z=exp(L/(log G)^2),
    D_sieve=exp(12L/log G),
    Q_k=X^theta/(T D_sieve).

For large k, Q_k=X^(theta-o(1)), z<X^eta, and log(D_sieve)/log(z)=12 log G. The same statement (2) holds with de<=Q_k and this new rho.

Now J rho=O(G(log G)^2), so the fundamental-lemma error is O(G^-10(log G)^4)=o(1), while the collision correction is

    O(G^2(log G)^4/(sqrt Y log Y))=o(1).

Every discrepancy modulus still satisfies Tde D_sieve<=X^theta exactly. Hence neither the arithmetic remainder nor the box-multiplicity argument changes. This is an approaching-range result for each fixed theta; it does not assert a uniform constant at theta=alpha/2.

One must check the collision error when choosing a smaller roughness cutoff. For example z=exp(sqrt L) would give J rho of order G sqrt L, and the quoted collision upper bound would no longer be o(1). Such a choice does not establish the independent-envelope version (2), even though an envelope retaining V_ab could still be considered. The cutoff above avoids that loss.

## 4. Exact candidate interpretation in the wider range

Define q_ab(d,e) as the conditional probability on the actual tagged rough box that both n_a/d and n_b/e are prime, with value zero for an empty box. Then, for every deterministic bounded weight W,

    sum_(a!=b,d,e) W_ab(d,e)
      Pr(d|n_a, e|n_b, both quotients prime)
      =rho^2 sum_(a!=b,d,e) W_ab(d,e) q_ab(d,e)/(de)+o(1). (3)

This follows directly by multiplying each error in (2) by q, whose modulus is at most one. Because the product range has exponent below alpha/2<1/2 and n_i>X, each prime quotient exceeds its entire tag. Hence it is the unique largest prime factor; each indicated P2 or P3 candidate is represented once. Its factors all exceed X^eta. All claims use the original row probabilities.

Shared-factor candidate pairs may be removed on the full grid at the power-saving cost already proved in round13/Factor-pair-audit.md. This makes the coprimality condition compatible with the genuine pair decomposition.

## 5. What the enlargement resolves, and what it leaves

The admissible product of genuine prefix factors has increased from X^.25 to X^.38, or to X^(theta-o(1)) for any fixed theta<alpha/2. This is a genuine enlargement of the set of factorization boxes covered with additive o(1) error. It applies equally to 22, 23, 32, and 33 and to any preselected long-lag sector.

The formula does not imply factorization of q into one-column probabilities. It also leaves an open region of factor exponents outside the available level. In particular, a 22 pair with each least prime in (X^.39,X^.49) is entirely outside the enlarged range; a balanced 33 pair has each two-prime prefix near exponent 2/3. Even perfect treatment of (3) would therefore not control the complete B22 or B33 statistic.

The concrete Fourier data available in the archive give Type I distribution and a lower obstruction to certain global Fourier L1 estimates. They do not give a dispersion or bilinear estimate for the digital weight multiplied by the two residual factorization conditions. No finite-length prime or orbit validation, change of word weights, or remote action is used here.
