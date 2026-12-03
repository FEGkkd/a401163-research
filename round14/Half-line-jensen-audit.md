# Audit: the whole large-product half-line, and a direct numerator refinement

This supplements Jensen-marked-pairs.md. All boxes and conditional probabilities use the genuine uniform rows. Tags have r=i-1 prime factors for homogeneous type i=2 or 3; their factors exceed X^eta. A tag at column a is admitted to the rough denominator when d|n_a, n_a is z-rough, and Pmax(d)<n_a/d. This last condition is meaningful even when the quotient is composite. Require gcd(d,e)=1 at two distinct columns.

## Whole-half-line probability theorem

Fix gamma<alpha. Provided r eta<alpha/2, choose

    max(gamma/2,r eta)<u<v<alpha/2.

For each column use the same positive family of squarefree r-prime tags, with every factor in (X^(u/r),X^(v/r)]. All such tags lie in (X^u,X^v]. Their harmonic mass tends to

    H_r = [log(v/u)]^r/r! > 0.

For r=2 the removed repeated-prime reciprocal sum is negligible. The fixed threshold eta in these rounds satisfies the necessary r eta<alpha/2.

Every selected tag automatically satisfies Pmax(d)<=d<=X^v<X^(1-v)<n_a/d, because v<alpha/2<1/2. Every pair from this family has de>X^(2u)>X^gamma. Put delta=alpha/2-v and use z=X^[delta/(40 log G)] and its product rho, as in the preceding note. The single-site positive marked asymptotic and Jensen imply that the true coprime rough-box mass of this family is

    >= (1-o(1))(J rho H_r)^2.

It is contained in the denominator D_(i,>gamma) formed from ALL canonical-size-admissible coprime rough-tag boxes with de>X^gamma. Thus

    D_(i,>gamma) >>_eta,gamma (J rho)^2
                  is comparable from below to G^2(log G)^2. (H1)

No upper restriction on de is imposed on D_(i,>gamma), apart from that forced by tag admissibility. The Jensen witness family is only used for a lower bound. The argument does not claim equidistribution for arbitrary large-product subboxes.

The same statement holds upon restricting all pairs to spacings

    epsilon J <= |a-b| <= (1-epsilon)J,

where epsilon>0 is a sufficiently small fixed number depending on the witness family. Indeed the uniform two-column rough upper bound and bounded tag multiplicity bound the omitted endpoint mass by O(epsilon (J rho)^2). Choose epsilon below the positive coefficient H_r^2 in the Jensen lower bound, accounting for its fixed upper-bound constant. The sharper one-mark endpoint estimate gives the same conclusion.

Inside the whole-half-line denominator let q_ab(d,e) be the exact conditional fraction for which BOTH quotients are prime, using zero for an empty box. The canonical-size order condition makes the tags unique for every resulting squarefree P_i candidate: a prime quotient exceeds every tag factor and is the largest prime factor. Thus the sum of box mass times q is at most the complete genuine homogeneous numerator B_ii. The fixed-power two-column sieve gives B_ii=O_eta(G^2). Dividing by (H1) proves

    average_(true boxes, de>X^gamma) q_ab(d,e)
        = O_eta,gamma((log G)^-2),                           (H2)

both on the full grid and on the fixed-width macroscopic sector just specified.

One should explicitly retain the delta-dependent rough cutoff, or independently justify a stronger fundamental-lemma error if the original fixed cutoff is retained arbitrarily near gamma=alpha. The exp(-s) error alone, at the old fixed cutoff, does not automatically give the requisite aggregate precision with vanishing level margin.

## A more direct upper bound in the far half-line

Fix beta_*>1.005 with n_a<=X^beta_* eventually. The following estimates bound the actual double-prime numerator without using its rough-box denominator.

For type 22 the canonical prime tags satisfy d,e<=X^(beta_*/2). If de>X^gamma, then separately

    d,e>X^(gamma-beta_*/2).

If gamma>beta_*/2, both candidates therefore have every factor above that fixed power. The ordinary two-column upper sieve gives

    N_(22,>gamma) <<_gamma G^2,                              (H3)

where the implicit constant can be chosen independently of a smaller original eta. This improves the eta-dependence of the generic candidate bound, while preserving its order.

For type 33, write d=r_1 r_2 with r_1<r_2<q=n_a/d. Then d<n_a^(2/3), and similarly e<X^(2beta_*/3). If de>X^gamma, each tag is larger than X^(gamma-2beta_*/3). Therefore each second-smallest prime is larger than

    X^zeta,  zeta=(gamma-2beta_*/3)/2.

When gamma>2beta_*/3, set zeta'=min(zeta,.01)>0. Each triple contains at most one prime <=X^zeta'. Tag that exceptional prime when present, and otherwise tag 1. Every nontrivial new tag is in (X^eta,X^zeta'], and the product of the two new tags is at most X^.02.

Condition on these small tags and sieve the two values against primes up to X^zeta', omitting the (at most two) tagged primes from the sieve. Dropping their extra restrictions only enlarges the count. The omitted-prime local correction is bounded, and the usual collision correction is uniformly bounded. A Selberg square at support X^.05 has total discrepancy moduli at most T X^(.02+.10)<X^.37. The main term is bounded by a constant depending on zeta' times (G/L)^2 divided by the product of the tags. In the total remainder a modulus can have several tag/sieve decompositions, but at most a fixed divisor power; the weighted distribution theorem absorbs this. Equal nontrivial tags are covered by the shared-candidate-factor power-saving deletion.

The harmonic mass of the new single-column tag set is

    1 + sum_(X^eta<p<=X^zeta') 1/p
      = 1+log_+(zeta'/eta)+o(1).

Summing columns and both tags proves

    N_(33,>gamma)
      <<_gamma G^2 [1+log_+(zeta'/eta)]^2 + o(1).             (H4)

This refinement replaces the crude inverse-power dependence on a tiny eta by logarithmic dependence in the far half-line. It applies to every deterministic spacing sector by positivity. It supplies neither the calibrated leading constant nor a signed saving sufficient for the target quadratic inequality.

## Logical endpoint

The whole-half-line result (H2) is valid and is stronger in coverage than a statement only about de below the direct pair modulus level. It remains a conditional probability order estimate. The required signed criterion concerns its numerator. Equations (H3) and (H4) give direct upper bounds for that numerator, with improved parameter dependence in the indicated ranges, but no inequality against the exact kappa_i benchmarks or the necessary order-G correction follows.
