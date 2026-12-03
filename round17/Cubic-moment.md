# A test with one fixed multiplicative phase

Use the original two reachable round-six endpoints, total mass 2N. Write Q=10^8, X=Q^k, L=log X, N=1340594^k, alpha=log_Q 1340594. Every supported n has S=log_X n=1+O(log L/L). P_A denotes the true log-weighted prime mass. Round six gives T_k=P_A-5N+o(N), since proper prime powers have negligible mass. All length averages use normalization by the appropriate N_k before averaging.

Put eta=.095, y=.36, theta=.38. Restrict to n with least prime divisor greater than X^eta. Write j=Omega(n), with multiplicity, and x_1,...,x_j for the log_X prime factors. Define

    g(n) = 1 - sum_i (y-x_i)_+/(4y-S),
    G(A) = sum_A g(n) log n,    J(A) = sum_A g(n) log n Re(zeta^(j-1)),

on that restriction, with zeta=exp(2 pi i/3). The denominator tends uniformly to .44. There are at most ten factors for all sufficiently large k. A prime has g=1. For j>=4, the sum of positive parts is >=jy-S>=4y-S, hence g<=0. The projector 1+2 Re(zeta^(j-1)) equals 3 when j is 1 modulo 3 and zero otherwise. This gives the exact identity on these rows

    3P_A = G(A)+2J(A) -3 sum_{j=4,7,10} sum_{A,Omega(n)=j} g(n) log n.

The last subtracted sum is nonpositive. For example a four-factor row satisfies (4y-S)g=-sum_i(x_i-y)_+, so its contribution to that sum vanishes if all four factors are <=X^.36. There is no unidentified joint law or independence assumption in the identity.

## Untwisted lower bound on genuine endpoints

For every unit modulus d, the two endpoint divisible masses have local main term 2N/d; no endpoint is divisible by 2 or 5. The previous all-residue, divisor-weighted estimate is available through X^.38< X^(alpha/2), with arbitrary powers of logarithmic saving after summation. The dimension-one density product at X^eta is (5/2)e^(-gamma)/(eta L)(1+o(1)). The lower linear sieve has f(4)=2 e^gamma log(3)/4 at level X^.38. Thus the log mass of the rough rows is at least [(10/theta)log(3)+o(1)]N. The upper linear sieve also gives O(N/L) rows, allowing log n to be replaced by L and 4y-S by .44 in these normalized estimates. The functions g and their absolute values are bounded at fixed eta. [Ford, linear sieve functions](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf)

For the subtraction mark each prime p with exponent t in (eta,y). After prescribing p|n, sieve the quotient by primes through X^eta except 2,5; the local mass expected at an additional squarefree e is 2N/(pe). For t in a cell [a,b], use cofactor level X^(theta-b). At s=(theta-b)/eta<=3 the upper function is 2e^gamma/s. The two normalized upper main terms together are 10/(p L (theta-b)). Summing absolute remainder terms before passing to the limit costs only a fixed divisor-power factor by grouping at pe<=X^theta. Repeated marks affect only rows divisible by p² with p>X^eta, whose total weighted mass is o(N) by the round-six suffix estimate (alpha>1/2). Partial summation of the ordinary reciprocal prime sums gives dt/t. Bound the weight (y-t)_+ from above in each cell, take k to infinity and then shrink the mesh.

Consequently liminf G(A)/N is at least

    C = (10/.38)log 3 - (10/.44) integral_{.095}^{.36} (.36-t)/[t(.38-t)] dt
      = [5500 log(3/2)-2500 log 2+4500 log(19/18)-250 log(64/57)]/209
      > 3.404.

For the strict rational bound approximate log((1+t)/(1-t)) by 2(t+t³/3+t⁵/5+t⁷/7+t⁹/9), with error between zero and 2t¹¹/[11(1-t²)]. A kernel-checked rational inequality appears in CubicBudget.lean. The decimal value of C is approximately 3.404472.

If the limsup of the normalized length averages of J(A) is at least -1.70, the corresponding limsup for P_A/N is at least (C-3.40)/3 > .001. Hence infinitely many individual k have T_k/N_k >= -5+.001 after absorbing the o(1) term. For each such k a certified true whole endpoint is prime and its pure source length g(k) is unbounded. The same implication holds from an individual-length limsup. The bound on J(A) is open.

## Cost of the negative ten-factor term in J(A)

There is a quantitative saving on the actual phase, independent of any sign conjecture. On a rough ten-factor row, S=1+o(1) forces every exponent <=1-9eta+o(1)<y. Thus Re(zeta^9)=1 and g=-6y/(4y-S). Any three-element subset I has excess b_I=sum_{i in I}(x_i-eta)>=0; its average over all 120 subsets equals 3(S-10eta)/10=.015+o(1). With w=.020,
    
    sum_{|I|=3} (w-b_I)_+ >= 120(w-.015-o(1)).

Use the true upper cofactor sieve on every tagged unordered triple of distinct primes with b_I<w; squareful rough rows have negligible mass. The level remaining is >=theta-3eta-w=.075, so the same upper function applies (at most one in this range). Dividing by 3! for order, bounding t_i>=eta and the remaining level below by .075, gives an upper bound (in units N) for the ten-factor log mass of

    10 w^4 / [120 * 3! * 4! * eta^3 * (theta-3eta-w) * (w-.015)].

Here w^4/4! is the integral of (w-sum u_i)_+ over the nonnegative three-dimensional orthant, and all moduli are inside the weighted level by the same cell argument. Multiplying by 6y/(4y-1) bounds the magnitude of this negative contribution to J(A) by less than .0015 N in the limsup. The ten-factor bound is supplementary; it is not added again to the preceding prime minorant.

The same triple tags bound the upper end of the four- and seven-factor losses. If the largest factor exponent in a j-factor row exceeds 1-(j-1)eta-delta, the remaining j-1 factors have total excess above eta at most delta+o(1). Mark any three of these factors. Each tagged triple then belongs to a simplex of volume delta^3/6 and there are binom(j-1,3) choices per row. The upper bound for the normalized log mass is 10 delta^3/[36 binom(j-1,3) eta^3 (theta-3eta-delta)], provided the last denominator is positive and the largest factor is unique in this range. Boundary o(1) is absorbed by first enlarging delta by an arbitrary fixed amount and taking the limits in order. For j=4, delta=.035 (largest exponent >.68), the negative J loss is <.19N in limsup, since |g|<=(.715-.36)/.44+o(1). For j=7, delta=.020 (largest >.410), it is <.0046N, since |g|<=(3y+.43-y)/.44+o(1). In both windows just one factor can exceed y, directly by the remaining excess. The corresponding interior losses remain open.
