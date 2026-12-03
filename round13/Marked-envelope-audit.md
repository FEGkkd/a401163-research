# Audit of the marked rough envelope

Use the genuine row probability measure, the grid, z=X^(.01/log G), and rho=product_(Y<p<z)(1-1/p) from Correlation-audit.md. The fixed candidate roughness exponent is eta>0. All statements hold for sufficiently large k, so z<X^eta. A tag of type 2 is one prime exceeding X^eta. A tag of type 3 is the product of two distinct primes exceeding X^eta, with the product represented once rather than by ordered factors.

For a!=b and tags d,e of either type, restrict to

    gcd(d,e)=1,  de<=X^.25.

Let

    B_ab(d,e) = Pr(d|n_a, e|n_b, n_a and n_b both z-rough).

Then the proposed stronger envelope is valid:

    sum_(a!=b) sum_(admissible d,e)
        |B_ab(d,e)-rho^2/(de)| = o(1).                       (M1)

The sum can include all four ordered type choices 22,23,32,33. Its constants depend on the fixed eta. Consequently any bounded signed weights W_ab(d,e), fixed as functions of the box indices before averaging rows, may be inserted with additive o(1) total error. The weights may depend on k and on the exact probabilities of the boxes.

## Proof of the absolute error statement

The tags and T are pairwise coprime. Their divisibility conditions select one residue modulo Tde. Every sieving prime p<z is prime to de; consequently conditioning on the tag progression preserves the number nu_ab(p) of forbidden roots. Its value is still one for a collision and two otherwise. For squarefree sieve m, each forbidden CRT class has count

    M/(de m) + error bounded by E(Tde m).

Apply the upper and lower fundamental-lemma coefficients at level X^.1 to the product of the two column values. The main term is V_ab/(de), where V_ab=product_(Y<p<z)(1-nu_ab(p)/p), with relative error O(G^-10). The absolute remainder is bounded by a sum of nu_ab(m) E(Tde m), divided by W0, plus the negligible cohort normalization error.

The harmonic tag sum is bounded independently of k:

    sum_(p in (X^eta,X^.25]) 1/p = O_eta(1),
    sum_(d of either tag type, d<=X^.25) 1/d = O_eta(1).

Therefore summing 1/(de), even without the product and coprimality restrictions, is O_eta(1) per column pair.

There is also no loss proportional to the number of tag boxes in the digital errors. For u=de m, the factor m is precisely the part supported on primes below z. The remaining at most four distinct primes belong to d and e, so there are at most 16 assignments. Each u contributes at most a fixed multiple of tau(u) E(Tu). Since

    T u <= T X^(.25+.1) < X^.37,

the existing weighted distribution theorem bounds the sum by N exp(-c sqrt(L)). After division by W0 and multiplication by O(L^2) column pairs this is o(1).

It follows that the sum in (M1), with rho^2 temporarily replaced by V_ab, is bounded by

    O_eta((J rho)^2 G^-10) + o(1) = o(1).

Replacing V_ab by rho^2 costs at most O_eta(1) times sum_(a!=b)|V_ab-rho^2|, which is o(1) by Correlation-audit.md. This proves (M1). It is an aggregate absolute statement, not a uniform relative asymptotic for every individual box.

## Exact insertion of actual candidate types

Define q_ab(d,e) as the fraction of genuine rows in this tagged rough box for which both n_a/d and n_b/e are prime. Set q_ab(d,e)=0 if the box is empty. This number lies in [0,1]. Multiplying each individual error in (M1) by q cannot increase its absolute value, so

    sum_(a!=b,d,e) W_ab(d,e)
        Pr(d|n_a, e|n_b, both quotients prime)
      = rho^2 sum_(a!=b,d,e) W_ab(d,e) q_ab(d,e)/(de) + o(1). (M2)

The roughness condition in the numerator is automatic here. Indeed n_a>X and d<=X^.25 imply

    n_a/d > X^.75 > d,

and similarly for e. Thus a prime quotient is greater than every tag factor and is distinct from all of them. A one-prime tag gives a squarefree P2 candidate, and a two-prime tag gives a squarefree P3 candidate. Conversely, every such candidate in the prescribed prefix-product range has exactly one representation: divide it by its unique largest prime. There is no repeated tagging of a candidate. If one sums unordered column pairs instead, the label 23 must include both assignments of the P2 and P3 values to the two columns.

Equation (M2) is therefore an exact candidate-pair decomposition up to the proved envelope error. However, q is the conditional fraction on the genuine certified rows. It is not a flat-model fraction and is not known to factor into two one-column fractions. Replacing q by either of those quantities is an additional unproved arithmetic assertion.

## Coprimality and range are separate issues

The full-grid shared-factor estimate in Factor-pair-audit.md applies to all actual candidate pairs, including those outside de<=X^.25. A common prime p>X^eta divides R_(b-a)<X^.005, so each column pair has only O_eta(1) possible p. Counting its original row class modulo Tp by the deterministic digit bound gives total mean at most

    O_eta(L^2 T^(1-alpha) X^(-alpha eta))
      = X^(-alpha eta+o(1)).

Hence shared factors may be removed at fixed power cost on the whole grid. In the prefix-product range of (M2), any common factor would have to lie in both tags, since both largest quotients exceed X^.75 while the other tag is at most X^.25 and the column difference admits no common factor that large. The restriction gcd(d,e)=1 is therefore consistent with this deletion.

This deletion does not extend the distribution estimate beyond its modulus range. In particular, the semiprime band with smaller factor in (X^.39,X^.49) is outside de<=X^.25 even on one side. The envelope leaves all such pairs untouched. Without an estimate on the conditional fractions q and on the complementary prefix-product region, it supplies no strict upper bound for the complete 22+23+32+33 budget and no required negative sign.

## Audit conclusion

The strengthened marked statement and its actual-candidate interpretation are valid, with the empty-box convention and the mixed-type orientation made explicit. The new rigor is the absolute error summed over all pairs and tag tuples, which permits multiplication by the exact conditional double-prime fractions. The remaining obligation is quantitative control of those fractions and of the inaccessible product range; no such sign is obtained here.
