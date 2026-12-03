# A reachable family with prescribed rightmost prime congruences

Let R_j denote the decimal word of j threes, let || denote concatenation, and use a positive arrow for the transitive closure of the original Step. All occurrences of a word power in a concatenation mean word repetition.

**Theorem.** For each integer A≥1 there are infinitely many distinct primes p congruent to 1 modulo 10^A such that R_11 has a positive path to R_j || p for some j. The stronger multiplicative-order statement in the proof forces this congruence. A second consequence gives a fixed T in {13,713} such that for every H≥1, R_12 has a positive path to R_i || (H copies of 5) || T for some i.

## A decimal multiplication identity produced by legal moves

Use the old round-two parent index to retrieve just these paths. The numeral pairs give the literal source and output. Each path remains legal with any prime-token contexts on both sides.

| Source | Output | Steps |
|---|---|---:|
|77|U = 7825421|13|
|777|V = 4578217|17|
|777|S = 7776217|11|
|77|T₀ = 45782223|13|

Cycle.json records all masks and intermediate states. CycleMacros.lean checks the context-stable paths in the original Step. An independent trial-division checker replays 52 distinct edges. The search matched complements and rotations among existing words. It did not extend the verified interval of starting primes.

For any t≥1 let c be the integer with word U^t || 7777. Put d=7t+4, B=10^d and w=c(B−1). Its decimal word is (c−1) || complement(c−1), where the complement replaces each digit x by 9−x on exactly d digits. Indeed w=(c−1)B+(B−c). Put E=217 and F=4578. Then complement(U)=EF, V=FE, S=7776 || E, and T₀=F || 2223. Consequently

    word(w) = U^t || S || V^(t−1) || T₀.

In particular both c and w can be written using the four certified words and single sevens. From the last three digits of R_11 emit as many individual sevens as needed by 333 → 3337. Keep the original eleven threes. Group the sevens into seeds for the desired blocks and replay their certificates in order. Future positions can remain singleton sevens and previous outputs can be kept as prime tokens from their final split. Thus R_11 reaches R_11 || z_k where z_k has word w^k || c for every k≥0. The identity w+c=cB gives

    (B+1) z_k = c (B^(2k+1)+1).

For example z_0=c. Prefixing another w adds w B^(2k+1) and proves the formula by induction. The recurrence and identity are checked in CycleArithmetic.lean.

## Orders of the largest factors

Fix t, so c and B remain fixed. For 2k+1=5^s write Z_s=z_k and x=B^(5^s). Then

    Z_(s+1)/Z_s = D_s = (x^5+1)/(x+1) = x^4−x^3+x^2−x+1.

The integer D_s is >1 and coprime to x+1. Substitution x≡−1 modulo x+1 makes D_s≡5, while x is divisible by 5. Earlier D_i divide x+1 by the telescoping factorization. Thus the D_i are pairwise coprime. The sequence P⁺(Z_s) is nondecreasing and unbounded, as the growing product contains infinitely many distinct primes. In particular p_s=P⁺(Z_s) tends to infinity. Discard finitely many indices so that p_s does not divide 2B(B+1)c. Now B^(5^s)≡−1 mod p_s, so ord_{p_s}(B)=2·5^{v_s} for some 0≤v_s≤s. In fact v_s tends to infinity. For any M, a prime with v_s≤M divides the one fixed nonzero integer B^(2·5^M)−1.

For the given A choose J≥A with J≡4 mod 6 and take d=10^J. Since 10^4≡4 mod 7 and 10^6≡1 mod 7, t=(d−4)/7 is a positive integer. With n=ord_{p_s}(10) the order-of-a-power identity gives n/gcd(n,d)=2·5^{v_s}. As d=2^J 5^J, valuations give, for v_s≥1,

    n = 2^(J+1) 5^(J+v_s).

Every other prime valuation of n is zero. Fermat's theorem gives n | p_s−1, hence 10^A | p_s−1. The largest factor is literal at the right end when Z_s is factored as one segment, since Step sorts prime factors in increasing order. Z_s is composite for s≥1. Freeze its last token and apply the round-three prefix normalization to everything to its left, starting with the initial threes. This yields the claimed whole state R_j || p_s. Distinct arbitrarily large p_s remain after all exclusions. The proof fixes A,d,t before sending s to infinity.

## Moving the final 1 into a small prime

Right-pad the positive path with one frozen 3 using WordPadding.lean. It starts at R_12 and reaches R_j || p || 3. Make A large and choose one of the certified p. Write p=U' || a || 0^z || 1 where a is a digit from 1 to 9, z≥A−1 is maximal, and U' may be empty. The split

    [R_j || U'] | [a·10^z] | [13]

is legal for z≥1. One may instead freeze eight separate initial threes and factor the remaining nonempty prefix (or omit it if empty). To guarantee enough unfrozen characters whenever needed, enlarge j by a fixed amount using the +6 or +7 left-cursor rules before the split. The middle segment is composite and displays at least z consecutive factors 2 and z consecutive factors 5. Its only possible factor larger than 5 is one 7, precisely for a=7. The final token is 13. Thus the right end is a run of at least z fives followed by T=13 or 713. Since z is unbounded, one single choice of T has unbounded z. For each prescribed H choose a run at least that long, freeze its last H fives and T (tokenized as primes), and absorb the rest after the eight preserved threes by the round-three lemma. This proves the second assertion, with the same source R_12 for all H. Arbitrarily long runs of twos and fives also occur simultaneously just before this last normalization.

## A quantitative incompatibility with the old short-prefix target

The word Z_s has exactly L=d5^s digits. Its factorization c times the product of D_i for 0≤i<s has no factor of L-digit size: D_i < (B^(5^i))^4 ≤ 10^(4L/5), and c<10^d≤10^(4L/5) for s≥1. Hence h=digits(p_s)≤4L/5. The complete state before extraction has L+11 digits. Every subsequent Step strictly increases its integer, so any later state with word R_j || p_s has j+h≥L+11, giving

    j ≥ 11 + h/4.

Padding later cannot put this path into the previously proved prime window j≤h/8. This is an obstruction specific to these paths. The theorem supplies neither primality of the whole endpoint nor a bound j small enough to put it into any other proved window. Also the terminal count in Terminal-factors.md is for a separate family. The present proof gives no simultaneous count in a prescribed progression.

A finer size cost holds for this particular order forcing. Since 10^A divides ord_p(10) and ord_p(10) divides 2d5^s=2L, we have L≥10^A/2. Any subsequent short endpoint R_i || (H fives) || T on that path consequently satisfies i≥10^A/2−H−3. This estimate only concerns the precision forced by the order argument. Extra accidental zeros of p−1 do not imply a larger lower bound by this reasoning.
