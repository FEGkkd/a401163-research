# A controlled change to the terminal family

**Sixth-round correction.** The proposed d=18 family cannot enter the h/8 window. Factoring in decimal base gives h≤20L/33+1 and j≥10+13L/33. The earlier h/10 lower bound below is valid but misses this stronger obstruction. See the sixth-round Cyclotomic-correction.md for the decomposition and a replacement family.

The 1/4 lower bound in Cyclotomic-suffixes.md comes from the ratio between a whole input with d·5^s digits and its largest algebraic factor. To separate this issue from the primality of an entire endpoint, the same four verified words give a different explicit infinite sequence. Take t=2, d=18, B=10^18, and c the word U U 7777. For each s≥1 generate

    M_s = c (B^(11^s)+1)/(B+1),       L_s = 18·11^s.

This is an integer with exactly L_s digits. The source is R_11 as before. Put x=B^(11^i). The multiplier (x^11+1)/(x+1) is >1, is 11 modulo x+1 and is coprime to x+1: B≡1 mod 11 so x+1≡2 mod 11. Thus these multipliers are pairwise coprime, and the largest prime factor p_s of M_s tends to infinity. Apart from finitely many s, its order for the base B is 2·11^v with v tending to infinity, by exactly the finite-divisor argument used for the base-five family. R_11 therefore has a positive path to R_j || p_s. The lemma on sorting and the old normalization apply to each of these inputs.

Here each multiplier is less than x^10 and the last one is asymptotic to 10^(10L_s/11). Consequently the analogous upper bound h_s=digits(p_s)≤10L_s/11 forces only j≥11+h_s/10 by growth. The interval h_s/10≤j≤h_s/8 is not ruled out by this bound. A necessary test for an individual last factor to enter the old window is h_s≥8(L_s+11)/9: if this holds for large s, that factor must lie in the *last* multiplier since every earlier one and c have far fewer digits. One would still have to control the actual absorption cost and match an entire prime.

This gives a concrete target for a different factor-extraction approach. Pairwise coprimality proves growth of p_s, but gives no lower bound approaching (8/9)L_s for its digit length. Neither a giant prime factor nor its intersection with the padding-prime family is established. Extending a bounded search over s cannot prove these assertions.
