# Power-saving exceptions for the full-word conditional sieve

Let beta be the relative size of any set of exact interior strings. The bounds improve the stretched-exponential exception in Masked-sieve.md. With the same constants and any fixed epsilon>0,

    Pr[G(A_v)/N<C-epsilon] <<_epsilon X^(-.005).

The proof separates the distribution error that scales with beta from the error that scales with its square root. It still uses the genuine full words.

## Full-word estimate with a sparse mask

Take b to be the indicator of the selected v's. For reduced denominators t<=X^.10, condition on all digits above the bottom floor(.54k) slots. The mask is constant on the remaining full word of low digits. The round-two pair-of-runs argument applies entirely in those slots at the much smaller cutoff X^.10 < X^(.54 alpha/2-o(1)). After grouping the original d<=X^.38 by t|d, the harmonic sum over all multiples still costs only fixed log powers times a fixed power of tau(t)/t. Thus the low-denominator part of the weighted discrepancy is O_A(beta N L^-A) for every fixed A, uniformly in b: the absolute weights of the conditioned contexts sum to beta. This split is in the REDUCED denominator, not in the modulus of divisibility.

For t>X^.10 retain the two ell-block runs of Masked-sieve.md. Conditional on all the digits above them, let beta_c be the expected value of b over the second run. Its coefficient l2 norm is at most |D|^(-ell/2) sqrt(beta_c); this is the exact norm for an indicator. The bottom run has its old l2 norm. Use Cauchy and the large sieve before summing over the conditioned contexts; the mean of sqrt(beta_c) is at most sqrt(beta). Above X^.10 and up to X^.25 the dyadic saving away from log factors is at least X^(-.10(2alpha-1)), while above X^.25 it is at least X^(-alpha/2+.38). The smaller saving exponent exceeds .00295. After all fixed divisor, dyadic and log losses the discrepancy is bounded by N sqrt(beta) X^(-.0025). The same bounds hold for |b|<=1 on a set of relative size beta, with absolute weights in the first estimate. In fact the full-word masked sieve proof also works when the selected pattern comprises the entire top half: the low half used at small denominators is still untouched, and the second run can carry the masked part at large denominators.

The sieve lower bound with a fixed exponent mesh thus gives, for every delta>0 and all large k,

    E_v[b G(A_v)]/N >= (C-delta) beta
                        -O_delta(sqrt(beta) X^(-.0025)+X^(-.049)).

The beta L^-A and ordinary relative sieve errors go into delta beta. The global squareful error is O(X^(-.049)): summing the suffix bound N p^(-2alpha) for p>X^.095 costs O(N X^(-.095(2alpha-1))) before harmless logs; larger squares cost X^(1/2+o(1)). The rough upper bound controls freezing errors with the identical sparse-mask remainder. Fixed log losses fit in the stated high-denominator margin by choosing an intermediate exponent between .0025 and .00295 before multiplying. On the bad set take delta=epsilon/2. Solving epsilon beta/2 <= O(sqrt(beta) X^(-.0025)+X^(-.049)) gives the asserted power bound.

## Conditioning the projected comparison

The Fourier l1 estimate in Interior-eighth.md for any signed unit mask on a fraction beta of the possible middle words gains sqrt(beta) by Parseval on the single run. The nonzero arithmetic modes have a bound X^(-.080+o(1)) after normalization, whereas the window l1 costs X^((1-alpha/2)/8+o(1)) sqrt(beta). Their exponent difference exceeds .0028. The repeated-prime flat Fourier error bound X^(-.095+o(1)) per mode fits the same estimate. Equivalently the projected absolute squareful error is power-small by positivity, O(X^(-.095+(1-alpha)/8+o(1))). The constant mode is exactly the mask mean times J(B). On a fixed-tolerance bad set choose the signs of the deviations. This proves Pr[|J(W_v)-J(B)|>epsilon N] <<_epsilon X^(-.005) using .0025 before squaring. The flat limit is independent of v. These exponents are deliberately conservative.

Consequently all but O(X^(-.005)) of the exact patterns simultaneously have G(A_v)/N>=3.403 and J(W_v)/N>=-1.108. On any such pattern with d_v<=.590, P_(A_v)/N>.002. If the fraction of favorable patterns is at least X^(-.004) on an unbounded subsequence, there are actual prime-containing fibers on that subsequence, proving H3. This sparse sufficient condition does not guarantee a fixed positive fraction of prime log mass in the original family. A lower bound c>0 for the favorable fraction does yield a fixed positive epsilon in the T inequality. Under failure of H3, the sharper bound Pr[d_v<=.595] << X^(-.005) holds for large k by the strict unrounded margin in Masked-sieve.md. We have neither proved that the favorable set has the indicated size nor excluded this concentration under the ordinary cubic phase.
