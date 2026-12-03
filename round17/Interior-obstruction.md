# A signed obstruction on the actual digits

Let S be the set of primes which occur as a round-six genuine whole endpoint at ANY length. Its definition does not assert even that it is infinite. Define the completely multiplicative function f*(p)=1 on S, f*(p)=zeta off S. The ordinary test f(p)=zeta for every prime has f(n)=zeta^Omega(n). Replace Re(conj(zeta) f(n)) in J by Re(conj(zeta) f*(n)), with exactly the same rough restriction, g, and log n weights. Denote the result J*.

At length j the words give at most 2Q^(alpha j) candidate endpoints, each between constant multiples of j^3 Q^j. If X^eta<p belongs to S, it comes from some j>=c_eta k for sufficiently large k (one may take eta/2). Therefore

    sum_{p in S, p>X^eta} p^(-alpha) <<_eta sum_{j>=c_eta k} j^(-3alpha)
        <<_eta k^(1-3alpha).

In particular the perturbation is supported on primes having finite reciprocal sum, and even finite alpha-power reciprocal sum. For a composite X^eta-rough n supported at length k, any prime divisor is <X eventually: it has a complementary divisor >=X^eta and n=O(k³X). For each unit modulus p<=X the suffix counting argument gives O_D(N p^(-alpha)) genuine rows that p divides. Indeed after fixing all but floor(log_Q p) final blocks, at most one suffix in its interval solves the congruence; H is a unit. Thus only O_eta(N k^(1-3alpha)) of the genuine rough composite rows can contain ANY such exceptional prime. Multiplication by O_eta(L) costs o(N), since 3alpha>2. This also holds for any proper divisor which itself is a genuine complete endpoint of any length, using the same all-length count, because every endpoint is a decimal unit.

On genuine primes the true rotated phase is 1 and the modified one is -1/2. Consequently

    J*(A) = J(A) - (3/2)P_A + o(N),
    2J*(A) = -G(A) + 3 sum_{j=4,7,10} sum_{A,Omega(n)=j} g(n) log n + o(N).

Each term in the double sum is nonpositive. Hence limsup J*(A)/N <= -C/2 < -1.702, on every sufficiently large length in the limsup sense. Under the flat comparison J*(B)-J(B)=o(N), with a power saving. For each p the number of unrestricted s with p|n is at most X/p+1 per ending. The exceptional primes above X^eta have reciprocal sum O(X^(-eta(1-alpha))) by the alpha-power reciprocal sum; there are at most X^(alpha+o(1)) up to the endpoint height, by the total word counts. The log weight and k-polynomials can be absorbed in these power bounds.

This has a frequency-space consequence. The raw unrestricted sum over s of the absolute perturbation is O(X^(1-eta(1-alpha)+o(1))+X^(alpha+o(1))). This same bound holds for each individual raw Fourier coefficient of the difference. It remains power-small after division by X and summation over all exp(o(log X)) large peaks of Arithmetic-spectrum.md. The modified kernel is still bounded by O_eta(L), so Parseval gives the same tiny-mode estimate. Write M*_k for the real signed, N-normalized intermediate-band contribution for this modification on both genuine words. The flat certificate implies

    limsup M*_k <= -C/2 - lim J(B)/N < -.595.

The ordinary cubic kernel has a sufficient target of -.593 on the SAME average and intermediate band. Thus for a concrete, completely multiplicative modification, the band can sustain a deficit larger than the allowed one, on the true digit law, at every large length and under length averages. The modification preserves the flat limit and all but o(N/L) genuine rough composite rows. The difference on genuine prime rows is precisely the sensitivity of this test. No claim about the sign of M_k for the ordinary cubic kernel follows from this construction. As Interior-eighth.md shows, the modified function even passes an interior one-eighth digit test; the fully constrained digits change what can be detected.
