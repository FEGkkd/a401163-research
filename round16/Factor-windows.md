# Which parts of the sixth-round signed sum survive

Write Q=10^8, X=Q^k, L=log X, N=|D|^k, H=10^6, u=.17 and U=X^u. A is the indicator of the two complete reachable endpoint families, B is their unrestricted-digit comparison with multiplier N/X, and Delta=A-B. The endpoints have height H P_k X+O(HX), with P_k comparable to L^3, and total mass 2N under either measure. All endpoints are units modulo 10. Let alpha=log_Q(|D|). Every exponent below alpha/2 in a distribution estimate is fixed and strictly below the limit. Constants may depend on the exponent gap and fixed logarithmic error powers.

## Local inputs and the flat signed cost

For a unit modulus e the total genuine mass at e|n is 2N/e plus error; the flat mass is 2N/e+O(N/X). Orthogonality applied to each translated digit word gives the same maximum-residue discrepancy as round 14, since H is a unit modulo e. In particular, up to X^Theta, its sum weighted by any fixed divisor-function power is O_A(N L^(-A)) for all A if Theta<alpha/2. This statement applies to nonsquarefree moduli as well. Moduli with a 2 or 5 factor give no divisible endpoints. In the proofs below the number of assignments of factors with a given product is at most a fixed divisor-function power.

For a unit integer r let c_U(r)=sum_{d|r,d>U} mu(d). For every real R>=0 of size X^O(1),

    sum_{r<=R,(r,10)=1} c_U(r)/r = O_A(L^(-A)).

Indeed write r=dl and sum on l. For U<d<=R/l, the sum of mu(d)/d over integers coprime to 10 is O_A(L^(-A-2)) by the classical zero-free-region Mertens estimate and partial summation. Omitting the two fixed Euler factors preserves that bound. Sum 1/l=O(L). The same argument holds on differences of initial intervals with arbitrary endpoints.

Consider a fixed axis-parallel rectangle in (r,m), both variables >U, in the original bilinear sum. For each r and each of the two translated residue classes, use the prime number theorem for Lambda in the single reduced class n/r modulo H, on the intersection of the m-interval with the endpoint-height interval divided by r. This class is determined by r and the fixed ending. Two endpoint PNT estimates give error O_A((H P_k X/r)L^(-A)) before comparison weighting whenever the interval meets the support, since m>U and m<=X^O(1). Thus short clipped intervals require no relative PNT claim. After multiplying by N/X and summing |c_U(r)|<=tau(r), the error is O_A(N L^(-A)) after increasing the saving. In the main term exchange the ordinary height integral with the r-sum: for each height the m-range imposes just another interval on r, and the harmonic c_U(r) sum above applies. The flat signed contribution is O_A(N L^(-A)) per rectangle, uniformly. The same holds in aggregate over any fixed logarithmic power of rectangles. It does not evaluate the signed digital contribution. The factor 5 of the full identity is the positive flat prime-log mass on the two endpoint classes, not five units of flat bilinear mass assigned to a specific rectangle.

## Horizontal strip: cancellation already for the true words

For any fixed Theta<alpha/2 with Theta>2u, set W=X^(Theta-u). For U<m<=W every n=rm in the support has r>U. The divisor identity gives c_U(r)=-sum_{d|r,d<=U}mu(d). For each such unit m, the expected genuine sum over r is therefore

    -(2N/m) sum_{d<=U,(d,10)=1} mu(d)/d

plus the digital remainder. The harmonic Mertens sum is smaller than every power of 1/L. All md have size at most X^Theta. Hence the sum of the absolute values of those remainders over m, with weight Lambda(m), is O_A(N L^(-A)), by grouping at e=md and using the weighted discrepancy. We obtain

    sum_{U<m<=W} Lambda(m) |sum_r c_U(r) A(rm)| = O_A(N L^(-A)).

It follows for arbitrary preselected subsets of the m's, not just a bin selected independently of the sign. The same statement holds for B. At Theta=.38 this removes (.17,.21] in the exponent of m. It does not assert that the positive and negative parts separately are small.

More generally, in the negative small-d representation above, take U<m<=X^(Theta-delta) with fixed 0<delta and Theta-delta<1-u. For each m, all terms d<=min(U,X^Theta/m) together have the same absolute aggregate bound, because that cutoff is >=X^min(u,delta). The remaining terms have d>X^Theta/m and keep the exact sign -mu(d). This is a product cutoff on md. It does not allow taking both d and m independently as large as X^Theta inside the controlled discrepancy.

## Two compensating windows with the original signed coefficients

For V=X^v and W=X^w with 0<v,w<Theta, use the exact identity

    Lambda = mu_(<=V)*log - mu_(<=V)*Lambda_(<=W)*1
             + Lambda_(<=W) + mu_(>V)*1*Lambda_(>W).

Here star is Dirichlet convolution. Pair with Delta. In the first term freeze log(n/d) to log(H P_k X/d), using |log(n/(H P_k X))|=O(1/P_k). Its total cost is O(N L/P_k)=o(N), since the unweighted sum of divisible masses up to V under A+B is O(NL). The frozen term is negligible by the weighted level theorem. In the second term every dm<=X^Theta is within that theorem as well. The third term vanishes on the support. Rearranging using the sixth-round identity gives

    T_k = sum_{d>V,m>W} mu(d) Lambda(m) sum_l Delta(dml)
        - sum_{d<=V,m<=W,dm>X^Theta} mu(d) Lambda(m) sum_l Delta(dml)
        + o(N).

If v+w<=Theta the second window is empty. In particular one may replace both .17 cutoffs by Theta/2. Choosing v=w=.375, Theta=.38 instead yields two distinct tests. The first has both signed factors above X^.375 and the remaining integer l<=X^(.25+o(1)). In the second both factors are at most X^.375, each exceeds X^.005, and l has exponent between .25+o(1) and .62+o(1) up to endpoint errors. Suppressing the second window would lose an unestimated signed quantity. These factors are d,m in the expansion r=dl; a claim that the original r- and m-marginals separately vanish would be stronger.

## Alternative symmetric two- or three-group reduction

Let Z be an upper bound comparable to H(P_k+1)X on all endpoints and z=sqrt(Z). The exact two-term Heath-Brown identity on n<=Z is

    Lambda = 2 mu_(<=z)*log - mu_(<=z)*mu_(<=z)*1*log.

Indeed multiplying Lambda by the convolution square of the Dirichlet identity minus mu_(<=z)*1 produces a convolution supported on integers >z^2. This decomposition is an alternative description of T_k+o(N) after pairing against Delta.

Let D0=X^Theta with 1/3<=Theta<alpha/2. Call a tuple outer if there is an atom with complementary product d<=D0. That atom is unique since n>D0^2, and it cannot be a truncated mu atom because n/D0>z. Thus it is a '1' or 'log' variable. For fixed values of all the other atoms the large free variable is unrestricted. If it has weight 1, the coefficients at each d are bounded by tau(d)^C L and the full weighted Type I estimate applies directly. If it has weight log, write log(n/d)=log(H P_k X/d)+log(n/(H P_k X)). The first term works as before. The second needs care for divisor-power weights. Here are details avoiding a loss of powers of log X.

For every COMMON initial or terminal interval I of heights and every fixed A,C, one has uniformly

    sum_{d<=D0,(d,10)=1} tau(d)^C
      |sum_{n in I,d|n} Delta(n) - (1/d) sum_{n in I} Delta(n)|
        <<_{A,C} N L^(-A).

For A(n) separately at each ending, partition the words into cylinders fixing the first h=ceil(C1 log L) blocks. Each full cylinder has the same digit-discrepancy bound on its free k-h blocks with enough fixed level margin. There are polynomially many in L, with total masses N, and the translation phases are harmless. The intersection with I has at most two partial cylinders. Bound each remainder there by divisibility in the full cylinder plus its mass/d, and then apply the full-cylinder bound; its mass is N/|D|^h. Since sum_{d<=D0} tau(d)^C/d is at most a fixed power of L, a large C1 suffices. For B, ordinary interval congruence counting directly costs at most O((N/X) X^(Theta+o(1))). This proves the claim. It preserves the actual marginal interval mass in the main term.

Integrate that estimate for terminal intervals against dt/t on the whole endpoint range (length of the integral O(1/P_k)). The remaining common-mass coefficient for the j-th convolution, j=1,2, is

    sum_{d<=D0,(d,10)=1} ((mu_(<=z))^(*j)*1^(*(j-1)))(d)/d.

It is O_A(L^(-A)). Expand mu_(<=z)=mu-mu_(>z). With no tail factor the convolution is mu. For h>=1 tails it becomes, apart from the binomial coefficient and sign, (mu_(>z))^(*h)*1^(*(h-1)). The harmonic sum in one tail variable is uniformly superlog-small by Mertens and all the other sums have at most logarithmic powers. For the present choice z>D0 the tail cases even vanish identically at d<=D0. This treats the possible logarithmic atom without assuming that the true middle digits are uniformly distributed inside the interval. In fact the centered-interval argument can be bypassed here: z>D0 means the aggregate coefficient for a free log is exactly mu(d), bounded by one, so the freezing error is already O(NL/P_k).

All surviving atoms have size <n/D0. Write t_i=log(atom)/log n and b=log(D0)/log n=Theta+O(log L/L), so the t_i are nonnegative and sum to one. If a subcollection has sum in [b,1-b], group it and its complement to produce two balanced products. Otherwise all initial atoms have exponent <b. Merge any two current blocks with combined exponent <b, until none remain. No subset exponent is in the forbidden middle interval, so the sum of each pair of remaining blocks exceeds 1-b. Four or more blocks would have their smallest two sum at most 1/2, impossible; two or fewer also cannot sum to one using exponents <b. Consequently exactly three remain, each in (1-2b,b). A deterministic choice of merges or a first admissible subset gives a disjoint partition that retains the signed atom coefficients and the resulting group restrictions. This grouping does not establish uniform arbitrary-coefficient bilinear estimates; the selection inequalities can correlate the weights. With Theta=1/3 the three-group alternative is empty for large k since n>X and b<1/3. At Theta=.38 it isolates balanced two-group products around [.38,.62] and a possible three-group configuration near (.24,.38). The little-o exponent shifts are due to polynomial-log endpoint height. This is a localization of the residual, not a bound on its sign.
