# A uniform construction for every prime prefix

**Theorem (paper).** There is an absolute C such that for all sufficiently large h, every prime 10^h≤p<10^{h+1} and every integer b≥C h log h satisfy

    R_{h+4} →⁺ p || R_b.

This complements the smaller 600h threshold for almost all primes. It uses only the three original four-digit blocks and their checked reachability. No eight-digit search or large-sieve estimate is needed. The logarithm without a subscript is natural.

### Uniform residue estimate from three digits

Let Q=10^4, D={3737,7117,7711}, and f(v) be the average of exp(2πi d v) over d in D. The differences 3380 and 3974 have gcd 2. All digits in D are odd, so |f(v)| is a continuous function of x=2v modulo one; it equals one only at x=0. Compactness supplies a fixed rho<1 for the region ||x||≥1/(2Q).

Fix Y=10^h, a modulus 1<t≤Y^6 coprime to ten, and use J=ceil(log_Q(4Y^6))+1. For a nonzero residue a modulo t, let y_i be the representative in [−1/2,1/2) of 2Q^i a/t. Write Q y_i=d_i+y_{i+1}, with integer d_i. If |y_i|<1/(2Q) then d_i=0. At all other positions the corresponding Fourier factor is at most rho and d_i has at most Q+2 possible values.

The list d_0,...,d_{J−1} determines y_0 to an interval of width Q^{-J} by Q^J y_0=sum d_i Q^{J−1−i}+y_J. Distinct grid points are at least 1/t apart, since multiplication by 2 permutes the residues. The coding is injective. The all-zero list can encode only a=0, since the integer 0 has this code. Thus for a nonzero a there is at least one position where |y_i|≥1/(2Q). There are at most binom(J,s)(Q+2)^s residues with exactly s such positions, by specifying the positions and their codes. A tie at a boundary does not affect the upper bound.

Write F_j(v)=prod_{i<j} f(Q^i v). On the nonzero residues, every multiplication by Q^J is a permutation. Applying Hölder with equal exponents r to the r successive factors of length J gives

    sum_{a=1}^{t−1} |F_{rJ}(a/t)|
        ≤ sum_{a=1}^{t−1} |F_J(a/t)|^r
        ≤ (1+(Q+2)rho^r)^J−1.

Take r=ceil(c log log Y), with a fixed c sufficiently large that the last expression is at most (log Y)^{-8} for all large Y. Since J=O(log Y), such a c exists. Set k=rJ=O(h log h), N=3^k. By exact Fourier inversion, for every residue a modulo any t≤Y^6 coprime to ten, the number of translated k-block words in that residue is N/t times 1+O((log Y)^{-8}), uniformly in the translation, t, and a. For t=1 the count is exact. Uniform *relative* error permits summation of the sieve errors after two factors have been prescribed.

### From equidistribution to reachability

Start with R_{h+4}, freeze its last 3, and repeatedly use the checked three-letter insertion lemma before this guard. The sampled states are n || 3, where n=R_{h+3} || w with w any word of k blocks from D. Different words have different values.

Fix p in the stated range and any prime s in the marker interval [333333332·10^{h−7},333333333·10^{h−7}). The prime number theorem gives such s for all sufficiently large h. In the sequence v=n/(ps) coming from ps|n, use mass M=N/(ps), z=35Y and sieve level y=Y^{3.2}. For every d≤y prime to ten we have psd≤340Y^{5.2}≤Y^6. Even when d shares a factor with ps, its remainder is at most O(M (log Y)^{-8}/d). For multiples of 2 or 5 the local density and actual count are both zero. The sum of mu²(d) 3^{omega(d)} times the absolute remainders is at most O(M (log Y)^{-5}), since sum_{d≤y}3^{omega(d)}/d≪(log y)^3 (majorize by the ternary divisor function). Also log M is comparable to h log h. Hence condition (12) of the linear sieve holds. The densities are the same for every p,s, and z³≤y eventually. Its lower bound (14) gives a surviving v with all prime factors ≥35Y. [Greg Martin, section 3](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf)

Divide and sort as in Reachable-prefixes.md. The number n has O(h log h) decimal digits. The digit length of its prime-factor concatenation is at most log_10 n+log_2 n, also O(h log h). The guard deals with every exceptional ending in 1. The eight leading threes of s absorb the remaining O(h log h) small prime tokens while keeping p fixed. The resulting tail has at most C_0 h log h threes with an absolute C_0. Increase C to allow the conductor's additional 30 digits. This gives the claimed statement for every prime p and every indicated b.

The proof controls a prefix of the reachable integer. Primality of the entire reachable integer, or an unbounded pure-source path to a different prime, remains open.
