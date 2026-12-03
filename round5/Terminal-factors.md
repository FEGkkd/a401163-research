# Many primes can be isolated at the right end from one pure source

Write R_s for s decimal threes. A positive arrow is the original transitive Step relation. Write P⁺(n) for the largest prime factor of n and concatenate decimal words with ||. Fix Q=10^8 and the previously certified dictionary D of 1,340,594 eight-digit blocks. Set α=log_Q |D|=0.7659121589… .

**Theorem (paper).** There is an absolute constant C. On arbitrarily large dyadic intervals [Y,2Y), at least c Y^α/log Y different primes p satisfy

    R_11 →⁺ R_J || p      for every integer J ≥ C log Y.

The source, the window, and the left length J are common to all these primes. Up to changing the absolute constant one may require them to have the same decimal length. More precisely, for each sufficiently large k, one such window meets [(10^{8k})^.37,334·10^{8k}]. This does not assert the bound for every dyadic interval.

### Cost of normalizing the material before the last prime

Start with a pure cursor of eight threes, a word W which is a concatenation of prime tokens, and a frozen prime suffix p. There is a local path, allowing zero steps here, from R_8 || W || p to R_j || p with

    8+length(W) ≤ j ≤ 8+C_0(length(W)+1).

The path uses O(length(W)+1) steps. All operations on the prefix can leave the last prime unchanged. The lower bound follows because the local integer never decreases in digit length. The upper bound sharpens the qualitative normalization in round3/Pure-reduction.md.

Parse the current tail into nonzero digits and their following zero runs. Pair a singleton 1 with the following atom when available. Each ordinary segment has value a·10^v≥2 with a≤19. Each d-digit segment has fewer than 4d prime factors, all in the round-three absorption alphabet. One split, when needed, displays these factors. The certified rules process each in boundedly many moves with an increase of at most eight threes. A terminal singleton 1, if present, is joined to the preceding piece to make E=a·10^e+1, with e≥1 and a≤19 with nonzero units digit. The preceding piece exists: a word of prime tokens cannot equal the one-character word 1. If E is composite, factor it in the same split, then freeze its full list of prime factors while absorbing earlier pieces. If E is prime, freeze it as one token. The already absorbed prefix is never rescanned.

For e≥4, when E is prime pump at most two 7s before E, keeping the threes on the left. Choose their number so that the resulting N=c·10^e+1 is divisible by 3, by digit sum. Here c≤7719, and N>3. Factor N in a single segment. In the composite E case take N=E and use the factors already exposed. If the largest factor q does not end in 1, reparse its full factor list by the ordinary rule and finish. Otherwise q ends in 1. The exponent k of 10 in q−1 is also the exponent in the new word minus 1: q is a prime greater than 1, and its digits contain the first nonzero digit of q−1 that determines this exponent. Write N=tq with t≥2.

If k≥e, then t and q are both 1 modulo 10^e and both exceed 1. Hence N≥(10^e+1)^2, contrary to c<10^e. Thus k<e. Modulo 10^k both factors are 1, giving

    10^{2k} < tq = c·10^e+1 ≤ 10^{e+4},   hence   2k < e+4.

The factor list of N has length at most log_10 N+log_2 N = O(e+1). Reparse only that list. Its ordinary prefix costs O(e+1) before the next exception of exponent k is processed. Once e≥8 the next exponent is at most 3e/4. Between 4 and 7 it decreases strictly. For e≤3 use the finite round-three table for the factors of a·10^e+1 and the recorded 31 rule. Its cost, including any extra threes pumped to preserve a four-digit cursor, is bounded by an absolute constant. Geometric summation proves the cost bounds. TailCost.lean checks the square and exponent estimates over the natural numbers.

### Counting the largest factors without a parity sieve

Let X=Q^k and N=|D|^k=X^α. From R_11 preserve eight initial 3s and use the last three to generate n=333 || d_1 || ... || d_k as the local word. Then 333X≤n<334X. For every modulus m≤334X, the number M_m of these n divisible by m is at most C N/m^α. Indeed, keep all but j=min(k,floor(log_Q m)) of the last blocks fixed. The Q^j possible integer positions for completions occupy an interval of length at most m, and the |D|^j actual completions are distinct. At most one lies in a given residue. Floors cost a fixed constant. When m>X the bound follows from distinctness and m≤334X.

Take δ=.37<α/2. The old digit progression estimate for m≤X^δ gives, by summing over primes and Mertens' first theorem,

    sum_n sum_{p≤X^δ, p divides n} log p = δ N log X + O(N).

The distribution error bound admits an arbitrary logarithmic saving, so it absorbs the extra log p. Remove 2 and 5, which changes the model sum by O(N) and does not change the actual count. All powers beyond the first contribute O(N) in total, even without restricting the primes: use M_{p^r}≤CN p^{−rα} for r≥2, and sum log p·p^{−2α}/(1−p^{−α}) over primes. This converges because 2α>1. Powers larger than 334X occur zero times. The input estimate is derived in round2/Distribution.md from the certified digit dictionary and the additive large sieve. [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708)

Each n with P⁺(n)≤X^δ contributes log n≥log X to the small-prime sum with multiplicity. Thus at least (1−δ−O(1/log X))N words have P⁺(n)>X^δ. This argument uses neither squarefreeness nor the three-almost-primes sieve.

If n is composite, factor it in a single segment, keeping the left cursor. Freeze the last occurrence of p=P⁺(n). The preceding factor string W has length at most log_10(n/p)+log_2(n/p), including when p is repeated. If n itself is prime, use W empty; the pumping path to R_8 || n was already positive. Normalize the left portion using the cost estimate. We have

    R_11 →⁺ R_{j(p,n)} || p,    j(p,n) ≤ 8 + C_1(1+log(n/p)).

For these n, log n = O(log p). Cover [X^δ,334X] by O(log X) dyadic windows. One receives at least cN/log X words. A single prime p in that window receives at most C N/Y^α words by the completion bound. Therefore at least c' Y^α/log Y distinct last primes occur, since log X is comparable to log Y. The left lengths are uniformly O(log Y). The context-preserving +6 and +7 paths increase each to every J at least 30 above its initial left length, with the same fixed source and frozen p. This synchronizes J without another pigeonhole loss.

### What would close the gap

For this particular extraction, the cost above is comparable, up to constants and an additive constant, to log(n/p). A sublinear buffer j=o(digits(p)) requires, and along an unbounded sequence is supplied by, log(n/p)=o(log p). A bounded buffer requires a bounded cofactor. Even a sufficiently short buffer must be paired with a whole prime R_a || p for the same p. Our counting theorem gives no such intersection. If H3 fails, the theorem and left padding imply that on the above windows all of this polynomial-sized family of primes has *only composite* R_a || p for all a≥C log Y+O(1): pad by a fixed number of threes to start above the failed H3 threshold and then use the common-J bound.
