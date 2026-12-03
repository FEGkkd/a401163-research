# Where the missing single primes would have to go

This is a second identity for the true digital family on the good lengths of Boundary-primes.md. Its coefficients on prime divisors are positive. The sign enters only in the comparison of the genuine digital middle to an evenly weighted unrestricted middle with identical endpoints and CRT condition.

In a cell i let A(w) be its true indicator, B0(w) the constant M_i/F_i times the indicator of flat admissible words, and Delta=A-B0. Both weights have exactly mass M_i. Put

    V_i=Z^(alpha/2) exp(-6Y),     Z=B^(k-2 floor(k/5)).
    D_i=(1/M_i) sum_(a in I) (1/log Z_a) sum_w Delta(w)
                  sum_(p prime, p|n_a(w), V_i<p<n_a(w)) log p.

Then uniformly in all genuine boundary cells on the common good subsequence,

    H_i_true/M_i = kappa G - D_i + o(1).                           (2)

Here H_i_true counts genuine prime incidences in the cell, rather than the size of the interval denoted H_i in the short-interval prime estimate. Each summand in the inner sum marks a genuine prime with a proper cofactor r=n_a/p>Y. Numerically V_i=X^(.6alpha/2+o(1))=X^(.22977...+o(1)); at most four such prime factors occur per integer, and a fixed such prime can occur in at most one column of each row. Indeed p dividing two columns divides R_|b-a|<X^.005.

There is a stronger cutoff for the identity aggregated over *all* cells. Replace V_i everywhere by V=X^(alpha/2) exp(-6Y). Define D by summing the unnormalized marked excess over cells and dividing by W0. Then

    H/W0 = kappa G - D + o(1).                                    (3)

Every mark here satisfies p>X^(.382956...-o(1)), Y<r<<X^(.622044...+o(1)); at most two distinct such primes can divide the same n. These upper endpoints use n<<X^1.005. The range is open at the whole prime n itself. Removing this distinction would make the formula uninformative.

## Divisor estimates and the endpoint of the level

For a middle scale S=Z (or S=X with all cells aggregated), the *unweighted* maximum discrepancy admits the following endpoint form, for Dmax>=S^(1/4) and Dmax<=S^(alpha/2):

    sum_(d<=Dmax, (d,10)=1) E_S(d)
        << |D|^(log_B S) (log S)^C [exp(-c sqrt(log S)) + Dmax S^(-alpha/2)].

To avoid name ambiguity, |D| here denotes the cardinality of the alphabet, and Dmax is the level. Repeat the proof of round9/Stronger-level.md with divisor-weight exponent zero. Reduction to lowest denominators t costs O(log S)/t. Above S^(1/4) the dyadic double-block large-sieve estimate, after the 1/t factor, is O(t S^(-alpha/2)) for t of that size. There is no t^epsilon loss when no divisor weights are inserted. Below S^(1/4) the original exponentially small bound applies. No new estimate on primes is assumed.

In a cell write the middle as z and restrict it to its class mod T. A further unit divisibility condition d|n_a, (d,10P)=1, adds a single class modulo d on z, since the power B^t is invertible. Thus the count of A-words equals (|D|^m/T)/d up to E_Z(Td). Replacing that main mass by M_i introduces an error bounded by E_Z(T)/d. For B0 the error in counting the same class relative to M_i/d is O(M_i/F_i). Terms with (d,10P)>1 vanish. Sum with weights <=O(L) up to V_i. The digit errors are o_A(M_i/L^A) by the displayed endpoint bound at Dmax=T V_i, using log T~Y, and the flat rounding errors are O(L V_i M_i/F_i), negligible as F_i=Z/T+O(1). For (3) apply the same digital estimate on the whole length k, and sum the flat errors over the cells using V<<X^.383 and min F_i=X^(.6-o(1)). The replacement of M=N/T by the exact W0 is harmless. The logarithmic weights and the d=1 errors are absorbed by the exponential margins.

## Prime powers in a cell

The identity log n=sum_(p^e|n) log p includes higher prime powers. Their contribution above V_i is negligible even in each separate cell; this needs more than the trivial global square count.

* For v=p^e in (V_i,Z], e>=2, at most O(|D|^m/v^alpha) true middles meet the single residue: freeze all but floor(log_B v) bottom blocks of z. For the flat weight use O(M_i(1/v+1/F_i)). Each dyadic shell of v has O(sqrt(v) log v) higher powers. Summing gives a power saving relative to M_i (the subpower loss T is harmless).
* When v>Z one residue permits at most one unrestricted middle z. Powers with e>=3 number O(X^.335 log X) up to the maximal n. This beats M_i=X^(.6alpha-o(1)).
* For p^2>Z, write n=j p^2. Then j<<X^.405. Within a cell and a column the n interval has length O(X^.8) and starts above cX. Also n has one fixed unit residue modulo B^t. Necessarily j is a unit there. The square-root congruence for p has at most 8 solutions modulo B^t (at most 4 modulo the 2-power and 2 modulo the 5-power). For each j the p-interval has length O(X^.3/sqrt(j)); hence it contains O(1+X^.1/sqrt(j)) choices in those classes. Their sum is O(X^.405+X^.3025), again smaller by a power than M_i, whose exponent is about .45955. This counts actual incidences n,j,p, so it also covers multiplicities. All logarithmic weights are harmless.
* For (3) at the raised V, the same cellwise upper bounds apply because V>=V_i. Both A and B0 are bounded above by one. Primes dividing 10P have zero counts throughout.

## The identity and its consequence

Within each cell, the signed sum of log n_a is o(M_i), uniformly. The two measures have equal mass and the interval's logarithmic variation is O(X^(-.2)). Subtract small prime-power divisibility up to the cutoff using the level estimate. Remove higher powers above it by the preceding bounds. What remains is exactly the signed difference of whole primes weighted by log n_a, plus the signed marks at *proper* prime divisors p>cutoff. Divide each column by log Z_a and sum; the uniform o(M_i) becomes o(M_i) again because sum_a 1/log Z_a is bounded. Replacing log n_a/log Z_a by 1 in counts costs o(M_i), as in Single-prime.md. The comparison prime count in each cell is (kappa G+o(1))M_i by Boundary-primes.md. This proves (2) and, at the raised cutoff after aggregation, (3).

If H3 fails, the true prime count in EVERY boundary cell is at most its number of genuine rows once k is large. Hence each D_i must belong to [kappa G-1+o(1), kappa G+o(1)] at the same lengths, uniformly over exponentially many prescribed pairs of boundaries. On the same lengths the global D, at its higher prime threshold, must also lie in this interval. Any cell with H_i_true/M_i>1 yields a row with two primes at that length; finding such cells at arbitrarily large lengths proves H3. A single rare cell need not give the whole-cohort ratio the user asked about. For the whole-cohort ratio, (3) and Counts.md show that kappa G-D must become unbounded along a subsequence of the good lengths to prove it by this comparison. No bound of the required sign on D or on the individual D_i follows from the calculation.
