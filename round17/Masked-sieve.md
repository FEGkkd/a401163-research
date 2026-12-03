# Almost every exact interior string retains the full lower sieve

This strengthens the one-in-5000 alternative from Conditional-loss.md. It recovers the full distribution level .38 for averages over any selected set of the exact interior strings, even when that set is chosen after observing the arithmetic. Write v for the m=k/8+O(1) positions above floor(.54k) low slots and use probability Pr over v uniformly in D^m. For every fixed epsilon>0 and B>0,

    Pr{G(A_v)/N < C-epsilon} = O_(epsilon,B)((log X)^(-B)).

The estimate does not give a lower sieve bound for each individual prescribed string.

In fact the exceptional proportion is O_epsilon(exp(-c sqrt(log X))) with c>0 fixed, as justified below.

## Arbitrary masks at the original modulus level

Let b(v) be any function, possibly length-dependent, with |b(v)|<=1. Multiply the genuine-word mass by b(v), retaining its original normalization and writing bbar for its arithmetic mean over v. At every unit modulus d the main term for divisibility is 2N bbar/d. Uniformly in b, for each fixed theta<alpha/2 and every fixed A,B, the sum over d<=X^theta of the absolute discrepancies weighted by tau(d)^B is O(N L^(-A)), L=log X.

For completeness consider one ending and the digit transform at reduced fractions a/t. Removing the fixed height phase and multiplying by the ending slope H does not alter the spacing of the reduced numerators at each t because (t,10)=1. Passing to reduced denominators in additive orthogonality costs a factor O((log X)^C tau(t)^B/t) after summing over multiples of t: use tau(tm)<=tau(t)tau(m) and the standard fixed-divisor-moment harmonic bound. For T<=t<2T choose ell=min(floor(log_Q T²),floor(k/2)). Condition on every digit above position 2ell-1, averaging back with total probability one. All of the bottom ell digits are outside the chosen interior run and remain independent and uniform. In the next ell digits the mask, with the higher digits fixed, is any bounded coefficient on the word; it can depend on all those letters jointly. The two transforms factor. Each coefficient vector has squared l2 norm at most |D|^(-ell), both supported on positions 0,...,Q^ell-1. Apply Cauchy–Schwarz and the additive large sieve to the two transforms; the map a↦Q^ell a permutes reduced numerators for each t. The sum of the absolute products over the dyadic reduced fractions is at most (Q^ell+O(T²)) |D|^(-ell), uniformly in the conditioned high digits and in b. With the denominator cost this is T^(1-2alpha+o(1)) for T<=X^(1/4) and T^(1+o(1)) X^(-alpha/2) thereafter, apart from fixed log powers and constants from integer parts. The latter saves a fixed power up to X^theta. For the lower range start at T>=L^K with K chosen after the desired log saving.

At smaller denominators use the entire bottom floor(.54k) unmasked positions. The contraction argument for the original dictionary applies: digit differences have gcd 2, t>1 is coprime to 10, and every O(1+log t) iterates of the doubled rational orbit include one at a fixed distance from an integer. Hence the bottom transform is O(exp(-c k/(1+log t))). The remaining weighted factor has absolute value at most one. This absorbs all fixed powers of L at t<=L^K. The zeroth frequency is exactly bbar. Combining the ranges proves the claimed uniform masked discrepancy. This application of the large sieve concerns Fourier transforms at reduced rational points; it does not estimate the residual prime-sensitive bilinear sum. [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

For the stronger absolute remainder split the two ranges at T0=exp(a sqrt(L)) with a sufficiently small fixed positive a. The low-range cost is at most L^O(1) T0^(2+o(1)) exp(-c_D L/(1+log T0)), which is O(exp(-c1 sqrt(L))) by choosing a small. The dyadic T^(1-2alpha+o(1)) saving above T0 is also stretched exponential, while the top range already saves a power of X. Fixed log losses are absorbed after decreasing c1.

## Sieve lower bound on rare sets of patterns

Take 0<=b<=1. The lower sieve for rough rows and the tagged upper sieve in Cubic-moment.md now have exactly the same main terms multiplied by bbar; their summed absolute remainder bounds stay O_A(N L^-A) without a bbar factor. Positivity of b is needed here. In the tagged bound fix an exponent mesh after specifying epsilon, use b independently of prime/tag summation, take length to infinity, and then make the mesh loss smaller than epsilon. The standard fundamental-function o(1), sieve product, mesh and ordinary prime reciprocal errors multiply the main masses, hence multiply bbar. The weighted upper rough sieve gives O(N bbar/L)+O_A(N L^-A) rows, which controls all harmless changes between S and 1 and log n and L. Repeated-factor exceptions are bounded absolutely by a fixed negative power of X times N even for arbitrary such masks. Consequently for every fixed delta>0 and A>0, at all sufficiently large k,

    E_v[b(v) G(A_v)] / N >= (C-delta) bbar - O_(delta,A)(L^-A).

Choose b to be the indicator of the patterns with G(A_v)/N<C-epsilon, and use delta=epsilon/2. This proves the probability bound. The ability to choose the bad set itself is essential; the proof never takes a pointwise maximum of the errors over 1/|D|^m-mass cells.

Using the improved Type I error gives O_epsilon(exp(-c2 sqrt(L))) in this argument. The linear sieve errors outside the progression-discrepancy sum are relative to bbar, and are absorbed into the fixed epsilon; no stretched-exponential quantitative estimate for its leading sieve function is required. Logarithms and finitely many grid cells multiply the absolute errors only by log powers or fixed constants.

## A sufficient test on a subfamily of genuine patterns

The conditional gap is d_v=[J(W_v)-J(A_v)]/N. For every fixed B>0, outside O_B(L^-B) of the patterns both G(A_v)/N>=3.403 and J(W_v)/N>=-1.108. The latter follows from the power-saving per-pattern estimate in Interior-eighth.md and the uniform flat limit in Flat-calibration.md. On any such pattern with d_v<=.590, the row minorant gives

    P_(A_v)/N >= (3.403-2*(1.108+.590))/3 = .007/3 > .002.

Both exceptional sets are in fact O(exp(-c3 sqrt(L))) at these fixed margins. Thus for H3 it is enough that the proportion of strings with d_v<=.590 is at least exp(-o(sqrt(log X))) on an unbounded subsequence. Such a proportion dominates the exceptional set for every fixed c3>0. Under failure of H3 the final O_B(L^-B) bound below can likewise be replaced by O(exp(-c4 sqrt(L))). None of these bounds asserts that the requisite favorable strings exist.

Thus a fixed positive fraction c of patterns with d_v<=.590 at infinitely many lengths would yield a fixed prime margin, for example T_k/N_k>=-5+.001c infinitely often. Even a proportion >=L^-B for any fixed B on infinitely many lengths suffices for H3: choose a higher power for the exceptional set, so there is a certified prime-containing fiber at each such length. This weaker density conclusion alone gives no fixed epsilon in T. Conversely under failure of H3 the fraction with d_v<=.595 is O_B(L^-B) for every fixed B: eventually every actual prime mass vanishes, and C/2+lim J(B)/N>.595 with a strict margin. Use the probability bound with an appropriately smaller fixed epsilon and the per-pattern estimate for W_v. These are normalized per-pattern statements on the actual dictionary. No positive lower bound for the frequency of small d_v on fully constrained words is established.
