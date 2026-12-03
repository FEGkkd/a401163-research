# Direct bound on the signed five-factor loss above the horizontal strip

Let u=.17, v=.21, theta=.38 and L=log X. In this note the five-factor class consists of the genuine U-rough composite endpoints with five prime factors. Squareful exceptions have power-small total weight. For each remaining row put x_i=(log p_i)/L and S=sum_i x_i=1+O(log L/L). Its contribution after removing the horizontal strip is exactly -L W, where W=sum_{x_i>v}x_i. Each such cofactor exceeds U. We prove

    limsup_k (L/N) sum_{five-factor rows} W
    <= (10/19) [70 log(200/153)-63 log(7/6)-44 log(51/44)] < 1.34.

## A nonnegative function of a single factor

Put h(x)=max(0, x 1_{x>v}+7(1/5-x)). On five-factor rows one has sum_i h(x_i)>=W+7(1-S). The total number of such rows is O(N/L) by the upper linear sieve at X^.17, so the error from S-1 costs o(N). All their x_i exceed .17. On this range h(x)=7/5-7x for .17<x<.20, h(x)=7/5-6x for .21<x<7/30, and it is zero on the remaining range (the original strict v convention is used at .21). The two intervals fit strictly within the digital level even after retaining a positive fixed amount of level to sieve the cofactor.

The sum of the nonnegative h over the five-factor rows is at most its sum over all U-rough genuine rows. In a fixed mark cell [t,t+e] within these two intervals, use the upper linear sieve on n/p at residual level X^(theta-t-e), after imposing p|n. Test primes through U except 2 and 5. The upper sieve function F(s)=2 exp(gamma)/s applies throughout, since 0<(theta-7/30)/u <=s<3 for sufficiently fine cells, up to an arbitrarily small loss at cell edges. Adding both endpoint incidences gives main upper 10 N/(p L (theta-t-e)). After aggregation the discrepancy moduli are <=X^theta and have divisor-power multiplicity. The harmonic sum of mark primes tends to the integral dt/t; first fix the mesh, let k grow, then refine. This proves the marked loss bound by

    10 integral_{.17}^{.20} (7/5-7t)/[t(.38-t)] dt
    +10 integral_{.21}^{7/30} (7/5-6t)/[t(.38-t)] dt.

Partial fractions give the displayed logarithmic constant, approximately 1.338992. For a rational certificate let P(y)=2(y+y^3/3+y^5/5) and E(y)=2y^7/[7(1-y^2)]. For 0<y<1, P(y)<=log((1+y)/(1-y))<=P(y)+E(y). Use the upper bound at 47/353 and lower bounds at 1/13 and 7/95. The final comparison is in CutoffBudget.lean. The decimal value plays no role.

## What remains of the -5 budget

The rational certificate gives the sharper strict bound 1.339. Thus even a complementary limsup of exactly -3.66 leaves a margin exceeding .001 in the limsup for T_k/N_k. For the original unfiltered complement this would give infinitely many lengths with, for example, epsilon=.0005. No bound of -3.66 for the complement is established here.

Let V5 denote the signed negative term just bounded, after the original horizontal strip is removed. It is a subset of true uncentered rows; the entire unfiltered flat signed sum is o(N). Thus if T_k/N approaches -5, the complementary signed contribution (T_k-V5)/N has limsup at most -5 plus the displayed constant, less than -3.66 along those lengths. Conversely limsup (T_k-V5)/N > -3.66 is sufficient to cross the original target. The filter in Rough-filtration.md leaves these five-factor rows in place for eta<u and small delta, because their cofactor has exponent at least 4u. This budget remains valid for normalized length averages. The five-factor estimate by itself leaves the complementary inequality open.
