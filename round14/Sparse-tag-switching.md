# Large canonical tags: occupied-box separation and the switching limit

Use the genuine uniform cohort W of round10/Counts.md, with W0=|W|=X^(alpha+o(1)), alpha=log(1340594)/log(10^8)=.7659121589..., and J=O(log X) columns. Write L=log X. Every column value is less than X^1.006 for sufficiently large k. Fix the candidate roughness exponent eta>0. A tag is either one prime or a product of two distinct primes, all exceeding X^eta, and tags are restricted to at most X^1.006 so that every harmonic sum is finite. The unordered two-prime product is represented once. Throughout restrict to gcd(d,e)=1; actual shared factors have already been removed at power cost by round13/Factor-pair-audit.md.

For a chosen pair (a,b), let B_ab(d,e) be the actual probability that d|n_a, e|n_b and both values are z-rough. Here z=X^(.01/log G) and rho=product_(Y<p<z)(1-1/p), as in round13. A box is occupied when B_ab(d,e)>0. Any deterministic set P of ordered distinct column pairs is permitted below, including retained long spacings. Empty boxes have conditional prime fraction zero.

## 1. An entropy bound on the occupied harmonic mass

For every word and every column, the number of distinct prime divisors exceeding X^eta is at most K_eta=ceil(1.006/eta). Consequently the number of admissible tags dividing that value is at most K_eta+binom(K_eta,2). For a fixed column pair, there are at most C_eta W0 occupied tag boxes. This counts incidences by words and then forgets repetitions; it does not assume a bound on the multiplicity of words inside one box.

For any threshold D and any subcollection R_ab of tag pairs with de>=D, it follows that

    sum_(occupied (d,e) in R_ab) 1/(de) <= C_eta W0/D.

In particular, for every fixed delta>0 and D=X^(alpha+delta),

    rho^2 sum_((a,b) in P) sum_(occupied (d,e) in R_ab) 1/(de)
      <= C_eta |P| rho^2 W0/D
      = X^(-delta+o(1)).                                      (1)

The constants allow both tag types simultaneously. Roughness, exact prime counts and maximality only remove occupied boxes, so (1) applies to all their restrictions.

This is a statement about the harmonic weight of occupied boxes, not about the probability of the words that occupy them. A box can have a large probability compared with 1/(de).

## 2. Exact separation from a harmonic envelope

Let

    A_R = sum_((a,b) in P) sum_((d,e) in R_ab) B_ab(d,e),
    H_R = sum_((a,b) in P) sum_((d,e) in R_ab) 1/(de).

Using |u-v|=u+v-2min(u,v) and observing that min(B_ab,rho^2/(de)) vanishes on every empty box gives

    sum_P sum_R |B_ab(d,e)-rho^2/(de)|
      = A_R + rho^2 H_R - E_R,
    0 <= E_R <= 2 C_eta |P| rho^2 W0/D.                       (2)

Therefore for de>=X^(alpha+delta) the error term E_R is power-small. The actual and harmonic measures are almost disjoint on such a region, regardless of the unknown value of A_R. This proves an obstruction to an absolute harmonic envelope there. It does not prove that actual composite pairs in the region are rare.

An explicit example uses two one-prime tags r,s in (X^.39,X^.49], with r!=s. Here rs>X^.78 and .78-alpha=.0140878410...>0. Ordinary prime harmonic summation gives, for every column pair,

    sum_(r,s in the band, r!=s) 1/(rs)
      = [log(.49/.39)]^2+o(1).

The omitted equal-prime sum is at most sum_(n>X^.39) n^-2=o(1). This is a canonical semiprime range: whenever n_a/r and n_b/s are prime, they exceed X^.51 and thus exceed their tags. If |P| is comparable to J^2, (2) gives absolute envelope error at least

    ([log(.49/.39)]^2+o(1)) |P| rho^2
      asymp G^2 (log G)^2,

which is incompatible with additive o(1). This applies equally to a fixed positive proportion of long spacings.

## 3. Exact prime fractions and boxes containing at most one word

For all tag sizes, define q_ab(d,e) using the actual rough box: the accepted words have both quotients prime, and each quotient is strictly greater than every prime factor of its tag. This maximality condition is needed outside the small-tag range. Set q=0 for an empty box. Then qB counts the actual canonical candidate pair without repeated representations, with the appropriate type determined by the number of tag factors.

Since q is supported on occupied boxes, (1) implies

    rho^2 sum_P sum_(R_ab) q_ab(d,e)/(de)
      <= X^(-delta+o(1))                                    (3)

on de>=X^(alpha+delta). In contrast, the actual canonical count is exactly sum q_ab B_ab. No bound on it follows from (3). Substituting the harmonic expression for the actual one would require precisely the false large-range envelope.

Uniform row weights give a stronger relative statement. Every nonempty box has B_ab>=1/W0, so pointwise on de>=D,

    q_ab rho^2/(de) <= (rho^2 W0/D) q_ab B_ab.

Consequently the left side of (3) is at most X^(-delta+o(1)) times the actual canonical-pair mass in the same region. This comparison does not need the bound on the number of tags per word. It shows that the harmonic substitution underweights every accepted high-product box by a power; it does not show that the accepted boxes have small actual total mass.

The original cohort condition and the two tag congruences select one residue class modulo Tde. If Tde>X, at most one word in [0,X) lies in this class. Hence B_ab is either zero or 1/W0, and q_ab is either zero or one. In particular de>X is sufficient. Conditional quotient primality then becomes a deterministic test of that unique word; it does not become a small conditional probability.

For example, use type-3 tags each formed from two primes in (X^.27,X^.28]. Then de>X^1.08, while each quotient, when prime, exceeds X^.44 and hence every tag factor. After excluding repeated and shared primes, the full harmonic mass of this rectangle is a fixed positive constant per pair, but the harmonic mass on occupied boxes is power-small. Thus even a completely deterministic q does not supply an upper bound below the target pair budget.

## 4. What the existing distribution proof can extend

The proof of round9/Stronger-level.md works at every fixed level X^Theta with Theta<alpha/2; .37 is a convenient recorded choice. Its two high-denominator exponents remain negative after choosing the fixed divisor-loss exponent sufficiently small. Thus the same stretched-exponential total remainder holds at any such Theta.

Suppose the tags satisfy de<=X^theta and use a fundamental-lemma sieve at level X^lambda. The modulus budget is theta+lambda<alpha/2, absorbing T=X^o(1). For the fixed cutoff z=X^(.01/log G), the stated relative fundamental-lemma error is O(G^(-100lambda)). Summing its main-term error over pairs and tags costs O(G^2(log G)^2), because the tag harmonic sums are O_eta(1). Therefore lambda>.02 suffices for additive o(1). This extends the marked absolute envelope, with the same z, to every

    theta < alpha/2-.02 = .3629560794... .

If the constant in the roughness cutoff may be chosen, take any fixed theta<alpha/2, then choose lambda>0 with theta+lambda<alpha/2 and set z=X^(c/log G) with 0<c<lambda/3. The relative error becomes O(G^(-lambda/c)), so the same argument proves the marked absolute envelope up to de<=X^theta. The order-tail estimate, the harmonic tag bounds and the bounded-decomposition treatment of the digital remainder remain unchanged. At these theta<alpha/2<1/2, a prime quotient exceeds its entire tag, so the original maximality observation also remains valid.

This is a genuine extension beyond .25, but it is still far below the entropy obstruction at alpha and excludes the balanced factor regions.

## 5. Why elementary divisor switching does not supply the missing estimate

Write the canonical factorization n_a=d p, n_b=e q, with p and q the largest primes. The exact relation is

    e q-d p = X 10^a R_(b-a).

Switching to p,q changes the selected residue modulus but supplies no distribution theorem for the digital indicator of the resulting word. There are positive-harmonic regions in which every available nontrivial divisor from each value already has product beyond alpha/2. For semiprimes whose least factors are in (X^.39,X^.49], every nontrivial factor is greater than X^.39; any selection of one factor from each value has product greater than X^.78. For triples with all prime exponents near 1/3, even selecting the least factor from each value gives a product near X^(2/3). Switching from the two-prime prefix to the largest prime therefore cannot put these regions into the existing level.

Similarly, solving the displayed additive equation for one variable or for the word retains either the certified-digit indicator or its exact large-modulus residue test. Dropping that condition produces an interval-weighted correlation problem, whose normalization differs by the factor X/W0. Bounds for the unweighted integer interval alone therefore do not give the needed constants on the actual rows. A circle-method or dispersion argument would have to estimate the resulting sums with the genuine digital weight and exact primality conditions still present.

## Conclusion

The occupied-box bound and the separation identity (2) are valid on the complete tag range and on any selected long spacings. They rigorously rule out a flat harmonic extension into fixed positive-harmonic rectangles above de=X^(alpha+delta). The weaker range extension in Section 4 is valid but leaves balanced 22 and 33 regions untreated. No signed upper bound for the complete B_22 or B_33, and hence no strict comparison with (c-t)(c-t-1), is proved here. The sparsity statement cannot be interpreted as scarcity of actual composite pairs.
