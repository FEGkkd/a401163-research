# All-grid factor restrictions for the three composite pair types

This note uses the genuine equal-weight rows and the fixed roughness exponent eta>0 of round10/Counts.md. It gives rigorous additional restrictions on the 22, 23 and 33 contributions. It does not supply their needed aggregate deficit. Throughout, k tends to infinity, eta is fixed, alpha=log(1340594)/log(10^8)=.7659121589..., X=10^(8k), L=log X, T=7P=X^o(1), and W0~N/T with N=X^alpha. Every constant may depend on eta and the fixed digit alphabet. The grid has O(L) columns. A candidate is squarefree, has one, two or three prime factors, and all its prime factors exceed X^eta.

## 1. A deterministic residue estimate

For 1<=Q<=X and one residue class modulo Q,

    # {w in D^k: w is in that class} <= |D| N Q^(-alpha).

Put ell=floor(log_(10^8) Q). Fix the first k-ell digit blocks. The suffix lies in [0,(10^8)^ell), whose length is at most Q, so there is at most one suffix in a prescribed residue class. There are |D|^(k-ell) prefixes, and (10^8)^ell>Q/10^8. When Q>X the same argument applied to the full interval [0,X) gives at most one word. This estimate does not use the Type I remainder theorem and therefore retains fixed power savings.

## 2. Shared prime factors are negligible on the entire grid

Let S(w) count unordered distinct-column pairs of candidates having a common prime factor. Then

    E S <= C_eta L^2 T^(1-alpha) X^(-alpha eta)
         = X^(-alpha eta+o(1)).

For a<b the exact difference is X 10^a R_(b-a). A common prime p is larger than X^eta and coprime to 10, so it divides R_(b-a), which is less than X^.005. The number of such distinct prime divisors is at most .005/eta: multiply them and compare logarithms. This upper bound may be replaced by any larger constant to avoid endpoint notation.

For each such p, the original row congruence modulo T and p|n_a fix one class modulo Tp. They are coprime moduli because p>Y, and Tp<X for all sufficiently large k. The residue estimate bounds its row probability by C T^(1-alpha) p^(-alpha). Sum over the bounded list of p and then O(L^2) column pairs. Omitting the remaining candidate conditions only increases the count.

Consequently the probability of a row having ANY such pair is at most X^(-alpha eta+o(1)). Deleting all these rows changes the mean number of candidate incidences, prime incidences or candidate pairs by at most O(L^2) times that probability, still X^(-alpha eta+o(1)). All subsequent aggregate pair questions can therefore be restricted to rows whose candidate values have pairwise disjoint prime-factor sets, on the whole grid. This includes 22, 23 and 33 and requires no shortening of the grid.

This is a probabilistic statement for uniform genuine rows, not a claim that every row is coprime. If eta>=.005 the common-prime argument itself excludes the shared primes deterministically for sufficiently large k.

## 3. Sparse relations between least factors, for all three types

For a composite candidate use its unique least prime as its tag. The tag is at most X^.503 for type 2 and at most X^.336 for type 3, for sufficiently large k, since n_a<<X^1.005. Let E be an oriented relation on possible tags, with every tag having at most K outgoing and at most K incoming edges. The relation may depend on k and the column pair. We count only distinct tags here; equal tags are covered by Section 2.

For one column pair, the mean count of candidate pairs with tag relation E is at most

    C K T^(1-alpha) X^[-eta(2alpha-1)]

for types 23 and 33. For type 22 an additional upper bound term is needed:

    C K T X^(.503-alpha).

To prove this, for a relation edge (r,s) with r!=s the two divisibilities and the cohort condition specify a single class modulo Q=Trs. If Q<=X the residue bound, divided by W0, is C T^(1-alpha)(rs)^(-alpha). Summing the elementary inequality

    2 r^(-alpha)s^(-alpha) <= r^(-2alpha)+s^(-2alpha)

and using both degree bounds gives at most

    C K T^(1-alpha) sum_(n>X^eta) n^(-2alpha)
      <= C_eta K T^(1-alpha) X^[-eta(2alpha-1)],

because 2alpha>1. The upper limits on tags are .503+.336=.839<1 for type 23 and .672<1 for type 33, so these types always satisfy Q<X at large k.

For type 22, edges with Q>X allow at most one word per edge. There are at most K X^.503 edges, by the outgoing degree bound and the range of the first tag. Dividing by W0 gives the additional term C K T X^(.503-alpha). This term must not be silently omitted: both least factors of a 22 pair can exceed X^.5.

Summing over the whole grid multiplies these bounds by O(L^2). Since the established eta may be taken <=.1,

    eta(2alpha-1) <= .053183 < alpha-.503=.262912... .

For every fixed epsilon>0, relations with K<=X^[eta(2alpha-1)-epsilon] therefore contribute at most X^(-epsilon+o(1)) in total mean, in addition to the negligible equal-tag contribution. In particular this excludes all distinct least-factor pairs with |r-s|<=X^gamma whenever gamma<eta(2alpha-1). The relation on integer primes has degree at most 2X^gamma+1.

Combined with round12/Many-spacings.md: if the mean prime count is bounded, the required order-G^2 composite-pair mass on a positive proportion of macroscopic grid spacings remains after discarding every pair in these sparse relations and after discarding every shared-factor pair. Thus those forced pairs must use separated least factors and disjoint factor sets. This is consistent with both values being composite.

## 4. What tagging gives within the actual distribution level

There is an additional upper bound useful for partial factor ranges. Fix delta<eta sufficiently small. For distinct prime tags r,s>X^eta with rs<=X^.26, impose r|n_a and s|n_b and sieve both values against primes in (Y,X^delta). Use Selberg weights supported at X^.05. Every resulting discrepancy modulus is at most

    T r s e <= T X^(.26+.10) < X^.37,

where e is the least common multiple of the two sieve divisors. The primes dividing r or s do not occur in the sifting range. Consequently the same bounded exceptional-prime correction as round10 gives the upper main term

    C M/(rs) (G/L)^2.

For any set R of such tag pairs, summing yields

    Pr(candidate pair with least tags in R)
      <= C (G/L)^2 sum_((r,s) in R) 1/(rs)
         + O(exp(-c sqrt L)).

The aggregate error follows because a modulus r s e has at most a fixed divisor-power number of decompositions; after CRT, the maximum-residue discrepancy is multiplied by another fixed divisor power. The weighted level theorem covers all of them. This statement is uniform in the column pair and R. It is an upper bound after dropping the exact factor-count conditions of the complementary factors, so it is not an asymptotic for any of 22, 23 or 33.

The harmonic sum over an unrestricted fixed exponent rectangle is of constant order, not o(1): for example prime reciprocals in [X^u,X^v] sum to log(v/u)+o(1), for fixed 0<u<v. Thus tagging inside the level does not by itself lower the order G^2 after summing O(L^2) pairs. The untagged factor regions also remain: two type-3 least factors can have exponent sum near .67, and a type-2/type-3 pair near .8375, both beyond .37. Averaging the grid spacing does not change these modulus budgets without an additional cancellation theorem.

## 5. The exact tagged-cofactor problems

On the rows left by Section 2, write r=P^-(n_a), s=P^-(n_b). They are distinct. Their two divisibilities select one residue w0 modulo Trs inside the original cohort. Write w=w0+Trs z. With T=7P the two integer quotients become

    n_a/r = P s z + c_a,
    n_b/s = P r z + c_b,
    s c_b-r c_a = n_b-n_a = X 10^a R_(b-a).

These equalities are exact. The permissible z are those with 0<=w0+Trs z<X and with the actual certified word condition w0+Trs z in D^k. The additional requirement that r and s be the least factors means that every prime factor of the first quotient exceeds r, and every prime factor of the second exceeds s; squarefreeness remains in force.

The type 22 kernel asks that BOTH affine quotients be prime. The type 23 kernel asks for one prime quotient and one quotient with exactly two prime factors. The type 33 kernel asks for two quotients with exactly two prime factors. The reversed type 32 is included on exchanging the columns. Summing these unique tags is an exact decomposition after the negligible deletion, not a heuristic independence assumption.

Thus even inside a tagged box, replacing the quotients by their roughness conditions is precisely where the information about exact factor count is lost. Averaging the deterministic value of X 10^a R_(b-a) over grid pairs does not currently evaluate any of these digital-weighted kernels. The congruence identity alone cannot imply an upper bound with a saving over the two-dimensional sieve main order.

## 6. Why an available average-shift theorem does not close the gap

Natalie Evans, [Correlations of Almost Primes](https://arxiv.org/abs/2102.12297), Theorems 1.1 and 1.3, gives semiprime correlation asymptotics for almost all integer shifts in specified long intervals. The first theorem uses a subpower small factor, which is excluded by the present fixed X^eta roughness. The second covers unrestricted semiprimes, but its exceptional set is measured among all integer shifts and the underlying integers carry ordinary interval weight.

The present O(L^2) structured shifts X 10^a R_(40t) can all lie in such an exceptional set; they also come with a certified digital weight and potentially very different sizes for the two numerical columns. None of those theorems bounds the genuine weighted 22 contribution here, and neither addresses the complete 23 and 33 contributions. These are hypothesis failures, not evidence that a suitable new theorem is impossible.

The known restricted-digit prime result [Maynard, Primes with restricted digits](https://arxiv.org/abs/1604.01041) explicitly obtains arithmetic Type II information in addition to Type I distribution. Its theorem for one omitted decimal digit is not a theorem for this certified block alphabet. A successful use of that strategy here would require new bounds involving the actual uniform digit weight and the large factorization variables.

## Scope and audit status

The new proved estimates remove shared factors and sparse least-factor relations across all three pair types. They do not establish an upper bound below (c-t)(c-t-1)/2 for the full composite-pair expectation. Neither H/W0>1 on unbounded scales nor limsup(H/W0)>1 has been obtained in this note. No finite prime or orbit survey was used. This is a same-family provisional analytic check, not an independent-family semantic proof certificate.
