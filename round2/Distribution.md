# A reachable squarefree integer with at most three prime factors

**Paper theorem, with a replayed finite certificate.** Fix an active state whose decimal form is A333B, where A and B are concatenations of prime tokens and the final digit is coprime to ten. There are infinitely many reachable squarefree integers with at most three prime factors. Their least prime factor can tend to infinity. If the process stops on encountering a prime, truncate any witness at its first prime. Consequently, every counterexample to the original conjecture would reach infinitely many squarefree semiprimes or products of three distinct primes. The sieve argument below has not been formalized in Lean.

### Rewritable digit sets

Take Q = 10^8. Start with every nonempty all-7 word of length at most eight. Enumerate splits of each word reached, retaining outputs below Q. The C++ search produces a parent, a cut mask and an output for each new vertex. The independent Python verifier checks 1,367,463 distinct vertices in parent-before-child order. It factors each recorded segment by trial division, checks that some segment is composite, rejects illegal cuts, and reconstructs the output. This certifies a set D of 1,340,594 different eight-digit words. All end in units modulo ten. Their differences have gcd 2. Only the witnessed inclusion is needed.

For any k letters of D, sum the lengths of their all-7 sources. Repeatedly rewrite 333 to 3337 until that many sevens follow A333. Split the run into its designated source words. Replay the k paths one at a time. The untouched sources are prime-tokenizable, as are all completed or partially transformed fragments, so each outside token can be frozen. Zero-step letters can stay in place. This proves reachability of every A333 d₁…dₖ B. Each k gives |D|^k different integers and alpha = log_Q |D| = 0.7659121589… . The isolated words on a path may themselves be prime. The assertion about stopping concerns the entire integer.

### Distribution in progressions

Write X = Q^k and N = |D|^k. A uniformly sampled integer is cX + b + hS, with h = 10^length(B), b the value of B (zero for the empty word), c = h·val(A333), and S a uniform string of k base-Q digits from D. The sampled integers have size between positive fixed multiples of X. Put f(v) = |D|⁻¹ Σ_{a∈D} exp(2πiav) and F_j(v) = ∏_{0≤i<j} f(Q^i v). The coefficient vector of F_j is uniform on |D|^j distinct integers in [0,Q^j), and its squared Euclidean norm is |D|^(-j).

For every fixed θ < α/2 and every C > 0,

    Σ_{d≤X^θ, (d,10)=1} μ²(d) 3^ω(d) |#{n:d|n} − N/d| ≪_C N (log X)^(-C).

Indeed, additive character orthogonality gives a factor 1/d and nonzero frequencies. Reduce each a/d to lowest denominator t>1. Multiplication by h permutes reduced numerators. The fixed translations have absolute phase one. For t|d, summation over multiples costs at most O((log X)^3·3^ω(t)/t), using Σ_{j≤Y}3^ω(j)/j ≤ Σ τ₃(j)/j ≪ (1+log Y)^3.

On a dyadic range T ≤ t < 2T, set l = min(⌊log_Q(T²)⌋, ⌊k/2⌋). Keep the first two l-digit runs in F_k and bound remaining factors by one. Cauchy–Schwarz over reduced fractions bounds the resulting sum by Σ|F_l(a/t)|², because multiplication by Q^l permutes the numerators for each t. The additive large sieve at spacing at least 1/(4T²) bounds this last sum by (Q^l+4T²)|D|^(-l). Including 1/t gives O(T^(1−2α)) for T ≤ X^(1/4) and O(T X^(−α/2)) above that threshold, allowing constant factors for floors. The weight 3^ω(t) costs O_ε(T^ε). Choose ε small relative to both strict exponent margins. Above X^(1/4) one obtains a power saving in X. Between (log X)^K and X^(1/4), choose K sufficiently large to obtain the desired logarithmic saving. [Montgomery and Vaughan, Theorem 1](https://doi.org/10.1112/S0025579300004708)

For the remaining t, equality |f(v)|=1 requires 2v integral, by the gcd of the digit differences. Thus |f(v)| ≤ ρ < 1 uniformly on ||2v|| ≥ 1/(2Q). For a reduced a/t with (t,10)=1 and t>1, ||2a/t|| ≥ 1/t. While its distance to the nearest integer is less than 1/(2Q), it increases by a factor Q on the next iterate. Every run of 2+⌈log_Q t⌉ iterates therefore contracts at least once. The bound exp(−c₀ k/(1+log t)), up to a constant, beats every inverse power of log X for t ≤ 2(log X)^K, including after summation. This completes the weighted remainder estimate.

### Counting prime factors with multiplicity

Use y=X^0.36 and g=2.8. Then 0.36<α/2 and the sampled integers are ≤ y^g for sufficiently large k because 0.36·2.8>1. In the weighted linear sieve of Greaves, use local density ρ(p)/p with ρ(2)=ρ(5)=0, and ρ(p)=1 at other primes. The remainder for moduli divisible by 2 or 5 is zero. Conditions (10) and (11) in Martin's formulation follow by Mertens' estimate for Σ(log p)/p and omission of two primes. Condition (12) is exactly the weighted remainder above. The admissible upper bound on g for r=3 is 3−0.074267>2.8. Equation (18) gives weighted mass ≫N/log X on integers whose modified prime factor count is ≤3. On squarefree integers this count is Ω. The weight W is nonnegative, bounded and satisfies W(v)≪v² near zero. Its argument is log(p_min)/log y. [Martin, section 3, equations (10)–(18)](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf)

Take H = exp((log X)^(1/3)). All terms with p_min ≤ H contribute at most O(N(log H/log y)²) = o(N/log X). If p>H and p² divides a sampled integer, then p²≤C₁X for a constant depending on the contexts. Condition on all but the last j=min(k,⌊log_Q(p²)⌋) blocks. The |D|^j possible completions have distinct residues modulo p² since Q^j≤p² and h is a unit modulo p. The proportion divisible by p² is at most |D|^(−j) ≪ p^(−2α), also when j=k by the factor C₁. Summing even over all integers larger than H gives O(H^(1−2α)) = o(1/log X). The weight is bounded. Removing these two contributions leaves ≫N/log X squarefree integers with at most three prime factors and p_min>H. The digit lengths are disjoint across k.

As a cross-check, the ordinary lower linear sieve in equation (14) gives ≫N/log X integers free of prime factors below X^0.17, since 0.36/0.17>2. These integers have at most five factors with multiplicity since X^(6·0.17) exceeds every fixed multiple of X for large k. This separate argument does not use the weighted three-factor conclusion.

### Consequences and remaining gap

On a composite squarefree P₃ the whole-number move concatenates two or three ordered primes, and n < F(n) < 1000n. The upper bound follows by multiplying their decimal radices, each at most ten times its factor. There is no established decrease of Ω under the subsequent splitting operation. It is sufficient to rule out a terminal-free forward closure containing these squarefree P₂ or P₃ families. The distribution estimate supplies no parity-sensitive correlation that forces Ω=1.
