# A sufficient condition on the largest prime factor

Let R_g reach n in positive length, with g>=s+30 and s>=5. Suppose n=mq is composite and q is a largest prime factor, m>1, and all primes dividing m are greater than 5. Assume F(m)=U d, where U is a canonical decimal word of value at least 2 and d is one digit. Suppose q=R_a r and Q=R_b r are prime, r is prime, a>=8, and

    b-a >= 34 + 24*(4 digits(U)+25).

Then R_s has a positive path to the whole prime Q.

Indeed, the full factorization of n reaches v=F(m)q because q is largest (a tie makes no difference). Apply optional_prefix with j=4. The new start R4 U d q has the form for the bounded crossing. After it and the finite reset, the actual state is R_(J+a-k-1) r. With J0=4+24*(4 digits(U)+25), the assumed bound b-a>=J0+30 implies the conductor increment b-a-J+k+1 is at least 30. The start of the conductor has length at least five. The resulting number is Q itself. Finish.lean checks the composition of a positive reset, the frozen tail and the conductor. The existence and quantitative length of the finite reset for these inputs are the paper proof in Moving-prime.md.

For each prescribed bound on s, it is enough to find one such actual n. No condition is placed on how many earlier factors m has. For squarefree P3 or P4 numbers, digits(U) is at most digits(m)+2; this follows by summing the factor digit lengths. This gives a concrete target concerning the size and decimal form of the largest prime factor relative to its cofactor.

The fixed-modulus sieve in Moving-prime.md places all its chosen primes *before* the rough cofactor. It does not supply the last-factor hypothesis: any primes in that increasing cofactor will eventually exceed the preselected ones. A lower bound for the number of target primes q in the integers or for the number of distinct largest prime factors arising from the dictionary alone gives no lower bound on the intersection. The real obstruction now has a positional formulation, even though the marked prefix can be advanced by an arbitrary finite number of factors.
