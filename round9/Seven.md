# A fixed cofactor for the largest-prime step

Let R_j be the decimal word of j threes, with value (10^j-1)/3. An arrow with a plus stands for a nonempty finite path of the original Step. Let B=10^8, X=B^k and h=8k. The round-two certificate defines a set D of 1,340,594 eight-digit words with unit last digit. Any w in D^k can be written immediately after an active 333 by a positive path. Outside prime tokens stay frozen at each step. Here and below a word concatenation preserves its prescribed digit widths.

## The leading digit

The seed R_4 leads to 2 followed by exactly 44 threes. Keep the last 3 and rewrite the first 333 through 3337, 4771, 22771, 211771, 2331371. The respective cuts are [333], [3337], [4,7,71], [22,7,71], [2,117,71]. Holding the leading 2 and trailing 3 fixed, factor 331371 as 3^4 times 4091, with 4091 prime. After the four threes, split 40913 as 40|9|13. This gives the prime tokens 2,2,2,5,3,3,13. The certified absorption paths for 2, 5 and 13 grow the run by 8, 7 and 7 respectively. The two literal threes add one digit each. Thus its length becomes 4+24+7+2+7=44. Seed.lean checks the entire path including all cuts, factorizations and contexts.

For a>=44, appending a-44 frozen threes gives R_(a-40) ->+ 2||R_a. For a>=s+70 and s>=5 the conductor also gives R_s ->+ R_(a-40). Retaining the final three threes as cursor and emitting w gives R_(a-40) ->+ n_a=2||R_a||w. Thus all such n_a, for all allowed positions and all certified words, have the same root R_s. Reach.lean verifies both the variable seed path and its conductor extension. The invocation for every w uses the previous external digit certificate and its prime-context argument.

## Exact multiplication and termination

There are (1/7+o(1))|D|^k tails satisfying w=-2X mod 7 by the existing level estimate. Put r=(2X+w)/7. Since 2X/7 <= r < 3X/7, it has exactly h digits. It is coprime to 10. Define L_a=R_a X+r, whose digits are R_a||r. The carry identity 7R_a+2=2*10^a+R_a gives simultaneously for every a

    7 L_a = (2*10^a+R_a)X+w = n_a.

Suppose L_a and L_b are prime for the same certified w, with a>=s+70 and b-a>=40. Put q=L_a. Then q>7 and the complete ordered prime-factor list of n_a is [7,q]. The single-segment Step gives 7||q. The round-eight optional-prefix theorem applied to the path from R_(a-40) through that Step permits the root R_s to reach 3337||q. Absorb 3337 to R_10 while freezing q. Apply the conductor with frozen q and gap b-a>=10+30, obtaining R_(b-a)||q=L_b, a whole prime. This gives H3 if such coincidences occur for a sequence s tending to infinity. It requires only two hits on the same tail. For a prime base as in the literal three-prime window of round eight, three spaced hits a0<a1<a2 give base L_(a0), largest factor L_(a1), and final prime L_(a2).

Aligned.lean verifies the carry identity, sorted factors and whole move, the prefix absorption, and a conditional implication to the exact R2.H3. Its hypotheses include the path to 7q and both primalities. No claim of primality for a certified w is hidden in the lemma. If a path ever encounters a whole prime earlier, its prefix already meets H3.

## Why the leading 2 matters

Suppose unit numbers n and q both begin with runs of g and a threes, and n=mq, with e=digits(n)-digits(q)>=0. Write 3n=10^digits(n)(1+u), and likewise 3q=10^digits(q)(1+v). The first omitted tails give |u|<=2*10^(-g), |v|<=2*10^(-a). Therefore |m-10^e|<=5*10^(e-min(g,a)) for g,a>=1. If both prefixes have length at least e+1, integrality forces m=10^e, and the unit condition forces m=1. In particular fixed m>1 and arbitrarily long matching initial runs of threes cannot occur with this unmodified front: e is bounded when m is fixed. Recoding the first digit as 2 yields the exact fixed multiplier 7 instead.

The current obstruction is the occurrence of prime values on a single certified word, at two sufficiently separated positions, on unbounded roots. The construction needs no estimate on a variable cofactor or its digits.
