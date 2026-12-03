# Ordinary primes and genuine almost primes in the same exact suffix class

Fix an ending a in {335511,335513}. Use Q=10^8, H=10^6, X=Q^k, L=log X and the round-two dictionary D of cardinality M0=1,340,594, dimension α=log_Q M0. Set b=floor(.56k), h=floor(.002k), m=k-b-h. Let U be any exact genuine h-block top word and B any exact genuine b-block bottom word. The middle integer w occupies m slots. For fixed k,U,B the integers form
     
    n(w)=H(P_k X+U Q^(m+b)+w Q^b+B)+a.

Take P_k equal to the value of the growing pure prefix from round seventeen. If w ranges over D^m, these are genuine descendants of the same pure source. The partial-family assertion allows every 0≤w<Q^m. All constants below are independent of the chosen U,B and ending. They concern sufficiently large k.

**Theorem.** For every U, over one fifth of the B have at least c Q^m/L ordinary prime completions in the partial family. For every B and U there are at least c' |D|^m/L complete genuine words in the same progression with least prime factor above X^.0415 and at most seven prime factors counted with multiplicity. In particular the two conclusions coexist with *exactly the same* U and B on the indicated positive fraction. For each ending, more than one ninth of the B support the two conclusions for at least one tenth of all genuine U. This allows U and B to depend on k. The prime and the genuine almost prime may be different completions.

**Mass on exact suffixes.** Let C=H/φ(H) and F(B)=(CQ^m)^(-1) Σ_{0≤w<Q^m} 1_prime(n(w))log n(w). The smoothed lower estimate in Bottom-primes.md with mask 1 and a fixed bump 0≤W≤1 of integral >.99 gives E_B F(B)>.98. The ordinary Brun–Titchmarsh inequality counts each B in a real interval of length Z=H Q^(k-h) and one reduced class modulo q=H Q^b. Here Z/q=Q^m, φ(q)=q/C, and the maximum log of any endpoint is (1+o(1))L. Thus F(B)≤(2+o(1))/ .438 <4.6. This application is to the long interval starting at the fixed top, uniformly in B; rounding or including one endpoint costs o(1). On putting π=Pr_B(F(B)≥.04), it follows that .98 < .04+(4.6-.04)π. Hence π>1/5, and for these B each prime completion contributes at most (1+o(1))L. Average also over U and apply the same counting bound to the fraction of good U for each B (bounded by 1). The fraction of B with at least 1/10 good U exceeds (1/5−1/10)/(1−1/10)=1/9. [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

**Uniform sieve on the genuine middle.** Write Y=Q^m=X^(.438+o(1)), N_m=|D|^m. For q coprime to ten the slope H Q^b is a unit. Thus for any translation, the round-two all-residue divisor-weighted distribution theorem for D^m applies to the sequence n(w) through X^θ with θ=.166, since .438α/2>.1677. It has density 1/q on each admissible modulus and arbitrarily many powers of log saving on the total error. No deep input on primes in the middle progression itself is needed here. The details of the distribution estimate and its weight are in round six, Reachable-progressions.md.

Let η=.0415, y=.16, S=log_X n=1+o(1). On the η-rough rows use the weight

    g=1−Σ_{p^e ∥ n} e (y−log_X p)_+ /(8y−S).

The denominator is .28+o(1); g≤1. If Ω(n)≥8 the numerator is ≥8y−S, so g≤0. The linear lower sieve with θ/η=4 gives rough log mass/N_m at least (5/θ)log 3+o(1), using the local factor H/φ(H)=5/2. For the one-prime subtraction, fix the exponent t between η and y in a small interval and use the linear upper sieve at the remaining level X^(θ−t) with the usual mesh endpoint loss. Its parameter varies from (.166−.16)/.0415>0 to 3; throughout, the upper function is 2 exp(γ)/s. Summing over the prescribed prime divisors gives, for a single ending, the upper bound

    (5/(.28+o(1))) ∫_η^y (y−t)/(t(θ−t)) dt + o(1)

in the same units. This follows by the marked-prime argument in round seventeen, Cubic-moment.md: the terms of the sieve remainder are absorbed by the fixed divisor weight at levels pe≤X^θ. In applying the sieve to p|n, use e coprime to p (the missing local factor 1+O(1/p) is harmless); roughness still requires n free of all primes ≤X^η, and p>X^η. Take k to infinity before taking the exponent mesh to zero. [Ford, linear sieve functions](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf)

Only repeated marked primes p≤X^y can alter the subtraction with multiplicity. Here p²<Y. Once all but the lowest floor(log_Q p²) middle slots are fixed, at most one of their distinct values can hit the required class modulo p². The slope is invertible. Thus the number of words divisible by p² is O(N_m/p^(2α)), uniformly in U,B. Summing for p>X^η saves a power since 2α>1. Each rough word has bounded Ω, so including repeated marked primes costs o(N_m) in log mass. Repeated larger prime factors are already counted in the sign argument for Ω≥8.

The integral is at most log(y/η)<log 4, because (y−t)/(θ−t)≤1. The difference log(3)/.166−log(4)/.28 is positive (already log 3>1 and log 4<3/2 suffice). Consequently the summed weighted log mass is ≫N_m. Only rows with Ω≤7 can give a positive summand, and each contributes at most O(L). This proves the uniform true-middle assertion.

**Remaining step.** Knowing both counts in one fiber does not supply a common member. In particular the unrestricted middle sample has Q^m members and the genuine subfamily only |D|^m. The ratio is X^(−.438(1−α)+o(1)), about X^−.1025. One whole prime in the latter family for unbounded k would suffice for H3. The matching theorem does not assume the R17 favorable-loss hypothesis or any asymptotic probability of primality among the genuine middles.
