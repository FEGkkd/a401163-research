# The obstruction requires a positive power of 2 in the conductor

Use the full endpoint measure in a fixed genuine top cell from the conductor test. Write \(m=k-h\) with \(h=\lfloor .002k\rfloor\), \(Z=H Q^m\), and \(X=Q^k\). The normalized full law on the units modulo \(Z\) assigns the probability of a uniformly sampled word \(B\in D^m\) to \(a+HB\bmod Z\). The shift selecting the top cell is a multiple of \(Z\). Write \(C_\chi=\mathbb E\,\overline{\chi(a+HB)}\) for a primitive character of exact conductor \(q\mid Z\). All claims are uniform in the top cell and either endpoint.

**Claim.** In the high-conductor difference of the full and bottom-only models, the sum over
\[
 q=2^A5^C>X^{.49},\qquad 2^A\le X^{.001},\qquad q\nmid H Q^{\lfloor .56k\rfloor}
\]
contributes \(o(1)\) after normalization by \(Z\), including all zero heights and real parts. In particular no pure power of 5 contributes to the remaining obstruction. The bottom-only coefficient vanishes identically in the stated range by summation over uniform lifts from \(H Q^{\lfloor .56k\rfloor}\); the following proof only needs the full law.

## Two projections of the genuine dictionary

Set \(p_0=5^8\). If \(c_j\) counts letters in residue \(j\bmod p_0\), the existing round-two dictionary of \(1,340,594\) letters satisfies
\[
 \max_jc_j=19,\qquad \sum_j c_j^2=7,915,426 .
\]
With \(\eta=.867,\ \rho=.957\), one has \(\max c_j/|D|<p_0^{-\eta}\) and \(\sum c_j^2/|D|^2<p_0^{-\rho}\). The first bounds the probability for one digit to land in a specified residue. The second bounds the probability that the difference of two independent digits lands in **any** specified residue: by Cauchy, \(\sum_j c_j c_{j+t}\le\sum_jc_j^2\) for every \(t\). The standard-library checker reads only the existing certificate, verifies its SHA-256, and verifies these inequalities using integer powers.

    python A401163-round18/five_energy.py A401163-round2/A401163-round2-results.zip

For a word \(B_l\) of \(l\) independent letters and an independent copy \(B_l'\) it follows that, uniformly in \(y\) and \(j\le 8l\),
\[
\Pr(B_l\equiv y\bmod 5^j)\ll (5^j)^{-\eta},\qquad
\Pr(B_l-B_l'\equiv y\bmod 5^j)\ll (5^j)^{-\rho}.
\tag{1}
\]
At each full block the lowest digit (or difference of lowest digits) must meet one class modulo \(5^8\). After conditioning on the actual digit(s), the remaining word (or difference of remaining words) must meet another class modulo \(5^{j-8}\), because \(Q/5^8=2^8\) is a unit at 5. Induction uses the uniform bounds at the new target, which can depend on the conditioned digits. A partial final block costs a constant. Allowing \(j\le8l+O(1)\), multiplying by \(H\), or translating the word changes at most the fixed constant when the corresponding condition is consistent. For the difference statement, distinct affine translations alter the target \(y\).

## Character bounds for the full word

Put \(u=\log_X 2^A,\ v=\log_X 5^C,\ s=u+v\). In the stated range
\[
 0\le u\le .001,\qquad .489\le v\le .699+o(1).
\]
The upper bound follows from \(C\le 6+8m\) and \(\log_{10}5<.699\). By orthogonality over all characters modulo \(q\), their total squared coefficient is at most \(q\) times the probability that two independent full residues agree modulo \(q\). Such agreement implies agreement modulo \(5^C\), hence agreement of the underlying words modulo \(5^{C-6}\). Applying the **second** bound of (1), with both words of length \(m\), gives
\[
\sum_{\chi\bmod q}|C_\chi|^2\ll q(5^C)^{-\rho}.
\tag{2}
\]
In (2) the notation \(C_\chi\) for a nonprimitive character means its coefficient under the same full word distribution.

For a primitive \(\chi\), let \(t=\lceil C/16\rceil,\ K=H Q^t\). Since \(A/(8k)=u/\log_{10}2\le .001/\log_{10}2\) while \(C/(8k)=v/\log_{10}5\ge .489/\log_{10}5\), one has \(A\le 6+8t\). Thus \(d=q/(q,K)\) is a pure power of 5 and \(\log_X d=v/2+O(1/k)\). Also \(q\mid K^2,\ d\mid 5^{8t},\ 2t\le m+3\). Split the **full** word as \(B=x+Q^tz\) with \(x\) of length \(t\) and \(z\) of length \(m-t\).

The principal-unit character argument in [Bottom-primes.md](Bottom-primes.md) gives
\(\chi(a+Hx+Kz)=\chi(a+Hx)e(c_0(a+Hx)^{-1}z/d)\), where \((c_0,d)=1\). By the first bound in (1), the frequency \(c_0(a+Hx)^{-1}\bmod d\) has maximal probability \(O(d^{-\eta})\). By the second bound in (1), the probability that independent high words \(z,z'\) agree modulo \(d\) is \(O(d^{-\rho})\). The latter step uses \(m-t\ge t-3\), so a bounded number of missing blocks costs only a constant. Consequently the discrete Fourier transform \(F(\xi)=\mathbb E_z e(\xi z/d)\) satisfies \(\sum_{\xi\bmod d}|F(\xi)|^2\ll d^{1-\rho}\) by Parseval. Averaging over \(x\) with Cauchy proves
\[
|C_\chi|\ll d^{-(\eta+\rho-1)/2}
       \ll X^{-(\eta+\rho-1)v/4}.
\tag{3}
\]

## Zero-density margins

The same smooth explicit formula, truncation \(T=X^\delta,\ \delta=.00201\), and fixed-modulus density estimate with exponent \(A_0=2.4001\) apply as in [Bottom-primes.md](Bottom-primes.md). For completeness, zero heights above \(T\) are negligible after \(400{,}000\) integrations by parts, since \(Y/Z\le X^{.002+o(1)}\) and there are at most \(Z\) characters of total modulus \(Z\). Induced-character corrections cost \(O(L)\) per character, weighted by \(|C_\chi|\); Cauchy and (2) give \(\sum_{\chi\bmod q}|C_\chi|\ll X^{u+(1-\rho/2)v}\) with \(u+(1-\rho/2)v\le .366+o(1)\). Summing this over \(O(L^2)\) divisors and dividing by \(Z=X^{.998+o(1)}\) gives \(o(1)\). Trivial-zero terms \(O(Z/Y)\) per character are smaller after normalization. [Thorner and Zaman, Theorem 2.1](https://arxiv.org/pdf/2108.10878)

For zeros at real part \(\sigma\ge 1/2\), write \(r=1-\sigma\) and bin with width \(1/\log X\). After division by \(Z\) the exponents from (3) and (2), respectively, are bounded by
\[
 (A_0(s+\delta)-1)r-(\eta+\rho-1)v/4,\qquad
 -r+\{u+(1-\rho)v\}/2+\{\delta+A_0(s+\delta)r\}/2 .
\]
The first expression is used for \(0\le r\le .20\) and the second for \(.20\le r\le .50\). For \(\sigma<1/2\), use \(O(T\log(qT))\) zeros per character and the preceding bound on \(\sum |C_\chi|\); the exponent is at most \(-1/2+u+(1-\rho/2)v+\delta\).

Each expression is affine in each variable individually on the appropriate rectangle in \(u,v,r\), so its maximum occurs at a corner. Taking \(.489\le v\le .699\), the three maxima in order are \(-.0070151598,\ -.0149770799,\ -.1324615\); the checker verifies their exact rational values. Rounding \(v\) and the real-part bins costs \(o(1)\) in the exponents. All have fixed negative slack after the \(O(L^2)\) conductors and \(O(L)\) bins are summed. This proves the claim for genuine reachable tails, with no sieve sign assumption and no claim of a prime in the fully constrained model.
