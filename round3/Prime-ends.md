# Isolating the last large prime factor

Let $R_n$ be the decimal repdigit of $n$ threes. Fix an ordinary prime $\ell>3$, and let $P_\ell$ be the largest prime factor of $(10^\ell-1)/9$. From any sufficiently long pure run one can reach

$$R_m\,\Vert\,P_\ell$$

for every sufficiently large $m$ (the threshold may depend on the starting run and on $\ell$). The last token has multiplicative order $\operatorname{ord}_{P_\ell}(10)=\ell$, so in particular $P_\ell\equiv1\pmod\ell$. This supplies an infinite, arithmetically distinguished family of prime tokens at the *rightmost* position. The construction uses the paper normalization of pure prefixes with arbitrary prime-token tails; it needs no estimate for prime factors in a thin digital set.

Indeed, first use the length theorem to reach $R_{s+\ell}$ with $s\ge8$ as large as necessary. Preserve the first $s$ digits as singleton threes and factor the final segment $R_\ell$ as a whole. The repunit $U_\ell=(10^\ell-1)/9$ is greater than one and congruent to $\ell$ modulo 3; hence $3$ does not divide it. Every prime divisor $p$ of $U_\ell$ is coprime to ten, satisfies $10^\ell\equiv1\pmod p$, and does not divide 9. Its order is therefore the prime $\ell$. In particular $p\ge\ell+1$, and the last sorted factor of $R_\ell=3U_\ell$ is exactly $P_\ell$.

Freeze this last token, normalize the portion to its left into a pure run using the already preserved initial threes, and grow that run by sixes and sevens with the same frozen suffix. The strong induction in the normalization proof applies to the **local** word to the left of the frozen prime, since each split certificate extends across a right prime token. Distinct $\ell$ give distinct terminal primes. A fixed programmable prime prefix can likewise be held on the left throughout.

This gives reachable numbers with a known terminal prime and a variable pure prefix. Removing the prefix would decrease the integer, and the construction does not assert that the full concatenation is prime.
