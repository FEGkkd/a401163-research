# Measuring the deficit without guessing its sign

Take the fixed nonnegative plateau V in Height-probes.md, equal to one everywhere a genuine endpoint can be sampled. Write I=∫V. For one of the two endings and every genuine top word U put

    p_U=(2/5) E[1_prime(n)log n | U]=I−K_V(U,a,k)+o(1).

The errors are uniform in U. The calibrated height-shell sum S_U for F in (1) of Height-probes.md satisfies S_U=−p_U+o(1). Hence any fixed lower bound for |S_U| along infinitely many lengths supplies the original plateau deficit with a possibly smaller fixed ε. This conclusion uses p_U≥0. It does not hold for an uncalibrated gap test.

Here is a squared test that admits many frequencies and no prescribed sign. Let B=Q^h, x_U=P log(1+U/(PB)), T=4B. For any nonempty selected set A of genuine top words and any vector b indexed by A let

    E_A(b) = |A|/T ∫_{T}^{3T}(1−|t−2T|/T)
                  | (1/|A|) Σ_{U∈A} b_U exp(−2πi t x_U) |² dt.

Uniformly in k, a and A, including sets selected from the data,

    (11/12) E_{U∈A}|b_U|² ≤ E_A(b) ≤ (13/12) E_{U∈A}|b_U|².

Indeed the derivative of x=P log(1+u/P) with respect to u=U/B is at least 1/2 on [0,1]. The coordinates of distinct sorted top words are therefore separated by at least 1/(2B) times their distance in ranks. The unit-normalized Fourier transform of the triangular window is exp(±4πiTz)·(sin(πTz)/(πTz))² with value 1 at zero. The sum of absolute off-diagonal Gram entries in a row is at most 2(2B/(πT))² Σ_{j≥1}1/j²=4B²/(3T²)=1/12. The elementary Hermitian row-sum bound gives both estimates for arbitrary complex coefficients. Missing indices only improve the spacing. This proof applies to the actual finite word grid.

Consequently E_A(S)^(1/2) differs from E_A(p)^(1/2) by o(1), uniformly in A, by the upper bound and the triangle inequality for the windowed norm. A fixed lower bound for E_A(S), for even one choice of A and ending per successful length, forces max_U p_U to exceed a fixed positive constant on those lengths, proving the requested deficit. For a whole population A this is stronger than finding a lone good cell. Allowing arbitrary A makes it equivalent to the fixed-deficit criterion (take a singleton in the reverse direction). The value of this formulation is that a positive frequency energy could detect many small oscillatory projections without guessing any individual sign. A lower bound on that energy has not been established.

**Diagonal check.** For the gap probe G of unit integral, the raw K_G(U,a,k)=1+o(1) uniformly although G reads exactly zero primes. Thus its raw E_A(K_G) is at least 11/12−o(1), even on the full genuine grid. Applying a positive diagonal argument to this uncentered energy would give a false prime inference. The calibrated S_U, or equivalently I−K_V at the plateau, is essential. A calculation that drops the off-diagonal terms between different zeros *inside* each S_U is also unjustified. Their signs are a remaining arithmetic obstruction.
