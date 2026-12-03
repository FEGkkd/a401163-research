# Reachable prime prefixes with a linear number of trailing threes

Write R_n for n decimal threes, and use || for literal concatenation. A positive arrow denotes the transitive closure of the original OMA.S_oeis_a401163.Step. The target R2.H3 asks for prime endpoints reached from pure sources of unbounded lengths.

**Theorem (paper).** Fix A>0. For every sufficiently large integer h, with at most O_A(10^h/h^A) exceptions among the primes 10^h ≤ p < 10^{h+1}, one has

    R_{h+4} →⁺ p || R_b     for every integer b ≥ 600h.

The same good p works for all b. The earlier result for each fixed p had an unspecified tail threshold. Here both the source length and the tail threshold are explicit and grow with the digit length of p.

### Sampling from the pure source

Set Y=10^h, X=Y^16, Q=10^8. Use the already certified set D of 1,340,594 eight-digit blocks, with alpha=log_Q |D| > .76. Freeze the last 3 of R_{h+4}. Pump immediately before it and replay the block paths. This yields n || 3 for every

    n = R_{h+3} || d_1 || ... || d_{2h},    d_i in D.

The pumping operation takes positive length. All n are units modulo ten. Write N=|D|^{2h} and E_m=#{n : m divides n}−N/m for moduli prime to ten. The all-moduli Fourier estimate of round two gives, for every B>0,

    sum_{m≤X^.36, (m,10)=1} 3^{omega(m)} |E_m| ≪_B N/(log X)^B.

The current prefix grows with h. In the Fourier proof its entire contribution is an additive translation by val(R_{h+3})X, which has phase of absolute value one. The estimate and its constants are therefore uniform here. No squarefreeness restriction on m is imposed. The finite certificate and Fourier argument are in round2/Distribution.md and round2/Prescribed-factors.md on the research host.

### Averaging the sieve over two designated prime factors

Use every prime p in [Y,10Y) and every prime s in

    [333333332 × 10^{h−7}, 333333333 × 10^{h−7}).

Thus 33Y<s<34Y, and s starts with eight 3s followed by 2. The prime number theorem for fixed relative intervals gives ≫Y/log Y choices for s, with an absolute constant. Set z=35Y and y=X^.20. For each pair sieve the positive integers v=n/(ps) arising from ps|n, with mass M=N/(ps). The local density for a prime r is 1/r unless r=2 or 5, where it is zero. For (d,10)=1 the remainder is exactly E_{psd}, including d divisible by p or s.

Define T_{p,s} as the sum of mu²(d) 3^{omega(d)}|E_{psd}| over d≤y coprime to ten. Call a pair good if T_{p,s}≤M/(log X)^2. For all pairs, m=psd≤340Y^{5.2}<Y^{5.76}=X^.36 for large h. A fixed such m has at most five distinct prime divisors ≥Y and therefore accounts for at most 25 ordered choices of (p,s). Also omega(d)≤omega(m). Summing T over pairs costs ≪_B N/(log X)^B for arbitrary B. Each bad pair costs at least a fixed multiple of N/(Y²(log X)^2). Thus their number is O_B(Y²/(log Y)^{B−2}). If p has no good s it contributes ≫Y/log Y bad pairs. Choosing B>A+3 proves the exceptional-set bound.

For a good pair, log M is comparable to log X since N=X^alpha and ps is between constant multiples of X^{1/8}. The remainder satisfies condition (12) of the lower linear sieve. Conditions (10) and (11) hold with absolute constants by Mertens' estimate, omitting 2 and 5. Since y=Y^{3.2} and z=35Y, even z³≤y for large h. Equation (14) supplies ≫M/log z surviving v. Each has all its prime factors ≥35Y, so the first two sorted prime factors of n are p and s, each exactly once. The sieve is used only for roughness of v. [Greg Martin, section 3, equations (10)–(14)](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf)

### Legality and the tail length

Factor n as one composite segment while retaining the guard 3. The result is p || s || dec(factors of v) || 3, with the factors in increasing order with multiplicity. All factors of n are ≥Y. As n<10^{17h+3}, it has at most 17 factors for h>3. The sum of their decimal lengths is at most log_10(n)+17. The entire new state, including the guard, has length at most 17h+21.

Freeze p and the first eight digits of s as single prime tokens. The remaining word begins with 2 and ends in 3. Parse it into nonzero digits with their following zero runs. A singleton 1 takes the following atom, if needed, producing legal pieces a·10^j with 1≤a≤19. The final digit ensures there is no leftover singleton 1. Each piece has only factors in {2,3,5,7,11,13,17,19}. Perform the split when some piece is composite. Otherwise the displayed tokenization already exists. For tail length L the total number of factors is ≤4L, since each piece of digit length d has fewer than 4d prime factors by 2^{4d}>10^d.

The certified round-three absorption rules keep the left prefix p and the remaining prime tokens frozen. Starting with eight threes, each absorbed token increases their number by at most eight. We reach p || R_j with 8≤j≤8+32(17h+21)=544h+680. For sufficiently large h, j+30≤600h. The +6 and +7 moves, with p held fixed, now realize every b≥600h. The round-three source files contain the context-parametrized local paths. The round-four FrozenCursor.lean separately checks growth by positive multiples of seven in this same prime-prefix context.

### What the length bound excludes

Whenever a rewrite emits p as the *first sorted factor of a composite segment*, that segment has a second prime factor at least p. Its output alone has at least 2·digits(p) digits. The established strict growth property excludes any later endpoint p || R_b with b<digits(p). This holds even if later moves change the prefix and then recreate it. A sharper sieve for that same emission step cannot reach a sublinear buffer. A different production for the prefix, or a prime-existence argument allowing longer tails, is needed.

The sieve estimate, the averaging, and the full asymptotic theorem here are paper results. The original H3 is open.
