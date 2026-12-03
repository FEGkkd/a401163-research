# Correction to the fifth-round exponent-eleven proposal

The obstruction in round5/Next-family.md was understated. Use its notation. From R_11 one writes R_11 || Z_s where Z_s = c(10^L+1)/(10^d+1), L=d ell^s. Here t≥1, d=7t+4, and c is t copies of 7825421 followed by 7777. The earlier four paths supply the word. Let h be the number of decimal digits of its largest prime factor. After its extraction and normalization to R_j || p, strict increase gives j+h≥L+11.

## The obstruction for d=18, ell=11

Already 3|L yields 10^L+1=(v+1)(v²−v+1) with v=10^(L/3). No factor of Z_s other than one from c can have more than 2L/3 digits, so the hoped-for j≤h/8 cannot occur. The sharper ceiling comes from writing the actual decimal-base cyclotomic factors. For each a=1,...,s the three factors have indices 4·11^a, 12·11^a, 36·11^a. Indeed the indices dividing 2L but not L have the form 4e with e|9·11^s. Removing 10^18+1 deletes precisely the terms with 11-adic exponent zero. The degrees of the three factors are respectively 20, 40, 120 times 11^(a−1).

For completeness, at each stage set x=10^(11^(a−1)). The three integer factors are f44(x), f132(x), and f132(x³), with the explicit polynomials in BaseFactors.lean, all monic with coefficients in {−1,0,1}. The kernel verifies their product times x^18+1 is x^198+1. Each value is positive and less than 2 times its leading monomial since x≥10. With D=120·11^(s−1)=20L/33, each factor of Z_s in this decomposition and c is <2·10^D. Hence

    h ≤ D+1,      j ≥ 10 + 13L/33,      j ≥ (13h+187)/20.

In particular the h/8 target is impossible throughout this family. The largest algebraic component can actually exceed 10^D: with y=10^(6·11^(s−1)), it is (y^22−y^11+1)/(y²−y+1)>y^20=10^D. This explains the extra digit in the ceiling. Its degree does not give a lower bound for its largest prime factor.

## Replacing the parameters

A direct replacement d=ell=11 has a second subtlety. The factors Phi_(2·11^k)(10) for 2≤k≤s+1 all contain 11 exactly once, by v_11(10^(11^k)+1)=1+k. The stripped factors are pairwise coprime since their prime divisors have distinct orders 2·11^k. Also c=78254217777 is a multiple of 3, so surrounding the entire unchanged Z_s by threes can never produce a prime.

There is a uniform repair of both issues. Take any prime ell≡4 mod 21, ell>11, choose d=ell, t=(ell−4)/7, and B=10^ell. For example ell=67 gives t=9. Dirichlet's theorem supplies arbitrarily large such ell. Since 3|t and the digit sum of c is 29t+28, c≡1 mod 3. The odd geometric quotient (B^(ell^s)+1)/(B+1) is congruent to 1 modulo 3. Thus Z_s≡1 mod 3, and any pure-three padding on either side preserves that residue.

For fixed ell the exact decimal polynomial factorization is

    Z_s = c · product_{k=2}^{s+1} Phi_(2·ell^k)(10).

For the k-th factor put y=10^(ell^(k−1)); it equals (y^ell+1)/(y+1), an integer between y^(ell−1)/2 and y^(ell−1). It is coprime to y+1 because it is ell modulo y+1, while y+1≡11 mod ell by Fermat. Consequently each prime divisor has order exactly 2·ell^k for base ten. The displayed factors are pairwise coprime; after omitting the finitely many primes of c this gives unbounded largest prime factors as s grows, which the earlier normalization puts at the right edge.

The last component has exactly (1−1/ell)L digits, and all earlier components and c are smaller. The degree ceiling therefore gives j≥11+h/(ell−1). By varying ell, the coefficient in this particular lower bound can be made arbitrarily small. This removes the hidden low-degree split at the polynomial level. It does not bound j from above or show a large enough prime divisor of an individual component. The R_j || p approach still needs both good size and primality for the whole padded integer.
