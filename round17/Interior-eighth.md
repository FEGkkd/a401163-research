# The cubic signed test on an interior eighth of the certified digits

Use the two endpoint maps and the normalization of round six. Let Q=10^8, X=Q^k, N=|D|^k=X^alpha, H=10^6, and n_i(s)=H(P_k X+s)+a_i. Digits here mean base-Q blocks, numbered from zero starting at the least significant end. Set h=floor(.54 k), m=floor(k/8), B=Q^h and C=Q^m. Starting from the flat comparison measure on s=0,...,X-1, retain exactly the words whose m blocks in positions h,...,h+m-1 lie in D, and multiply their weights by (Q/|D|)^m. Write W for this measure on the two endpoint maps. Its mass per ending is N; all other slots are unrestricted.

Set eta=.095, y=.36, S=log_X n. On n with least prime factor >X^eta define

    g(n)=1-sum over prime factors with multiplicity of (y-log_X p)_+ /(4y-S),
    J(W)=sum_n W(n) log n g(n) Re(exp(2 pi i (Omega(n)-1)/3)).

All sums defining G and J in this note are restricted to these rough integers. Then

    J(W)-J(flat)=O(N X^(-.002))

for sufficiently large k. The estimates also apply after replacing the real phase by 1 or by any fixed function of Omega, since only ten factor counts occur. In particular the prime-log mass on this projected digit law is (5+o(1))N by the flat prime number theorem. At the cubic signed boundary, the flat certificate in this round supplies a lower bound greater than -1.70 for J(W)/N. Reachability in the original problem is established for the complete word, which has seven additional eighths of certified slots.

## The Fourier cost of the specified run

Use Fourier coefficients on Z/XZ normalized by 1/X. For the density multiplier of W relative to the flat law the constant coefficient equals one. All nonzero coefficients arise from frequencies on Z/(BC)Z, through inflation. For a frequency t on that group their values up to conjugation are

    (B^(-1) sum_{v<B} e(tv/(BC))) (|D|^(-m) sum_{w in D^m} e(tw/C)).

Here e(x)=exp(2 pi i x). The first factor vanishes at every nontrivial rational frequency of denominator dividing B. All other frequencies have reduced denominator q dividing BC but not B: at least one of the 2- or 5-adic exponents exceeds 8h. Consequently

    X^(.54 log_10 2-o(1)) <= q <= X^(.665+o(1)).

For each residue t modulo C, sum the absolute first factors over its B lifts modulo BC. The elementary geometric-sum bound by min(1,1/(2B||t/(BC)||)) gives O(1+log B) uniformly, by ordering the distances to the nearest integer. On Z/CZ the second factor has sum of squares C/|D|^m by Parseval. Cauchy now bounds the full Fourier l1 norm by

    O(log X) C/|D|^(m/2) = X^((1-alpha/2)/8+o(1)),     (1-alpha/2)/8 < .0772.

This estimate uses the actual alphabet cardinality and the free lower blocks.

## Uniform arithmetic estimate at the surviving denominators

It suffices to bound each nonzero Fourier mode of the flat arithmetic numerator by X^(1-.080+o(1)) before multiplication by N/X. In the arithmetic variable n, impose n congruent to a_i modulo H by the H additive characters. Each lift of a reduced mode a/q in s has a rational phase (a+jq)/(Hq) up to sign and a constant translation. Its reduced denominator q' lies between q and Hq and is supported on 2 and 5.

On squarefree rough n with Omega(n)=j<=10, expand into ordered j-tuples of primes divided by j!. In this expansion g consists of a constant and a sum of j single prime weights (y-log_X p)_+. The remaining common weight is a smooth function of n with total variation bounded by a power of log X on the support; 4y-S stays bounded away from zero. Partial summation in the common height reduces to any subinterval of the original n interval. The individual prime weight is bounded and piecewise smooth. To remove the distinctness restriction, overlaps in an unrestricted tuple have a square prime factor p^2 with p>X^.095. The number of such possible n up to O(P_k X) is O(X^(1-.095+o(1))) by summing the elementary bound O(P_k X/p^2), since the count up to the global upper endpoint is a floor. Bounded tuple multiplicity and log weights are absorbed. Directly on W the density multiplier costs at most X^((1-alpha)/8+o(1)), leaving a power saving there too. The same handling accounts for original squareful rows.

Split all prime variables into dyadic boxes, of which there are (log X)^O(1). For a box meeting the support, let t_i be the base-X logarithms of the dyadic prime scales: their sum is 1+O(log log X/log X). Two alternatives cover every such box.

* If some scale is >=X^.835, condition on every other prime. Their product is coprime to the smooth denominator q', so the resulting prime sum still has denominator q'. On the remaining prime scale V apply the classical exact-rational Vaughan estimate O((V/sqrt(q')+V^(4/5)+sqrt(Vq'))(log V)^C) for log-weighted primes. Partial summation gives the same power saving for the ordinary prime indicator, including heights clipped by the product interval and the piecewise smooth individual tag. Because V>=X^(.835-o(1)), the three respective savings in powers of X are at least .0812-o(1), .167-o(1), and .085-o(1). Summing the other tuple variables costs at most their dyadic scales times log powers. All scales multiply to X^(1+o(1)). [Montgomery and Vaughan, section 17.2](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf)
* Otherwise split the tuple scales into two groups whose exponent sums are both at least .165-o(1). If an individual exponent is at least .165 use it and its complement; if all are smaller, accumulate factors until first crossing .165, producing an exponent below .33. The two independent group coefficients inherit the single-prime tag and are bounded by fixed divisor powers. For dyadic group sizes R,M the standard Cauchy/geometric sum gives a bound RM(log X)^C (1/R+1/M+1/q'+q'/(RM))^(1/2). To see this for the clipped product interval, square after Cauchy in the first variable and intersect the two allowed first-variable intervals for each pair of second variables. Bound the remaining exponential sum by min(O(R),1/||d a'/q'||), with d the difference of the second factors. Use Cauchy on the two divisor-weighted coefficients at fixed d and the standard divisor-square moment bound. Summing the minima along progressions of length q' costs O((M/q'+1)(R+q' log(2q'))); the diagonal costs O(R) before restoring the coefficient norms. The exponent saving exceeds .081-o(1), since q' >= X^(.54 log_10 2-o(1)) and q' <= X^(.665+o(1)).

The case j=1 belongs to the first alternative. Together the two estimates give the stated uniform exponent .080 with slack. After paying the Fourier norm, the net exponent saving exceeds .002. The constants in the proof concern this single fixed-width window with its stated free margins.

The sieve lower bound for G can also be made directly on W. Condition on all slots above the h free low digits. In each such cylinder n_i(s) has a full free interval of B choices in s. For every modulus d coprime to 10, its mass at d|n equals the cylinder mass times (1/d+O(1/B)), uniformly in the cylinder; nonunits have no multiples. Summing the divisor-power-weighted error through X^.38 still saves a positive power. The dimension-one sieve used for the cubic lower bound therefore applies to W itself.

## Stability under changes at all prime endpoints

Let E be the union over all lengths of the prime endpoints of the two complete, certified families. Set zeta=exp(2 pi i/3). Define a completely multiplicative f* by f*(p)=1 for p in E and f*(p)=zeta for every other prime. Replace the real cubic cosine in J by Re(conj(zeta) f*(n)) and call the new sum J*. The projected law obeys J*(W)=J(flat)+O(N X^(-.002)) too.

Indeed at length j there are at most 2|D|^j exceptional candidates of size comparable to j^3 Q^j, up to fixed constants. Consequently E has counting function O(T^(alpha+o(1))) up to T and its reciprocal tail above T is O(T^(alpha-1+o(1))) by dyadic summation. The two summands in J and J* agree unless some exceptional prime p divides n. On rough n its size exceeds X^.095 and the absolute weight change is O(log X). For p<=B each conditional free low interval has divisible fraction <=1/p+1/B<=2/p. Thus the affected mass is at most N X^(-.095(1-alpha)+o(1)). For p>B dominate the projected weight by the flat weight times X^((1-alpha)/8+o(1)). In each endpoint congruence the flat unweighted number of multiples is O(X/p+1). The reciprocal tail and the count of exceptional primes <=O(P_k X) bound the normalized mass of this part by

    X^((1-alpha)/8+o(1)) [B^(alpha-1+o(1)) + X^(alpha-1+o(1))].

Both savings exceed .002, also after log weights. This proves the assertion independently of the primality status of any individual complete endpoint. Thus even this linearly long verified digit projection cannot discriminate the original cubic arithmetic from the multiplicative character modified at all complete prime endpoints.

## Individual certified patterns in the same run

For v in D^m let W_v keep the interior pattern exactly equal to v, with flat weight multiplied by C so that each ending still has mass N. Their uniform average is W. Then

    mean_{v in D^m} |J(W_v)-J(flat)| = O(N X^(-.002)),
    mean_{v in D^m} |J*(W_v)-J(flat)| = O(N X^(-.002)).

For the first line choose any real numbers |b_v|<=1, and form the signed weighted average of W_v with coefficients b_v/|D|^m. Its density relative to flat is (C/|D|^m)b_v on each selected pattern. Its constant Fourier coefficient is the average of the b_v. In the second factor of the Fourier calculation above, replace the uniform sum over certified patterns by the sum with coefficients b_v. Its exact squared l2 norm on Z/CZ is C sum_v |b_v|^2/|D|^(2m), still at most C/|D|^m. The Dirichlet factor, denominator support and arithmetic mode estimates are unchanged. If tuple overlaps are handled in physical space, the absolute signed density is dominated by W. This proves the O(N X^(-.002)) discrepancy from the average of b_v times J(flat), uniformly in b_v. Choosing each b_v as the sign of J(W_v)-J(flat) gives the first assertion. For the second, the average of the absolute change from modifying the completely multiplicative function is bounded by the exceptional-prime mass for W already estimated above, multiplied by O(log X).

By Markov's inequality, outside a proportion O(X^(-.001)) of the exact certified patterns, both normalized signed moments differ from J(flat)/N by at most X^(-.001). This is simultaneous for each good v after averaging over its unrestricted exterior slots. No uniformity for a fixed fully certified exterior word is implied.

For a fixed tolerance epsilon>0 the exceptional proportion in the ordinary signed test is O_epsilon(X^(-.0055)). Indeed for a mask supported on a proportion beta of the patterns, the squared run norm has the additional factor beta. The uniform signed Fourier discrepancy with that mask is at most N sqrt(beta) X^(-.080+(1-alpha/2)/8+o(1)). Take its signs on the deviation set and zero elsewhere. Then epsilon beta <= sqrt(beta) X^(-.080+(1-alpha/2)/8+o(1)); twice the strict exponent margin exceeds .0055. The aggregate prime-overlap handling occurs already in each unrestricted Fourier mode with saving .095, inside the quoted .080 estimate. For fixed tolerances the same rate holds for the perturbed projection by the stronger power savings in the exceptional-prime bound above.
