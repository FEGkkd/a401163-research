# An explicit comparator on a polynomial range of cofactors

On the good k of Boundary-primes.md one can evaluate the flat marked-prime masses on each cofactor separately, including throughout 1<=r<=X^.02. This uses the genuine primes of the comparison, not a random prime model. Keep the same boundary cells and the full presieve. No extra distribution statement for prime values of *certified* middles is asserted here.

For any collection J of integers 1<=r<=X^.02 with gcd(r,10P)=1, consider for the flat weights B0(w) the normalized sum of log p/log Z_a over factorizations n_a(w)=r p with p prime and r in J, summed over columns. Uniformly in the cell and in J the result is

    K_k G sum_(r in J) 1/r + o(1),     K_k=sum_(a in I) 1/log Z_a.

In particular r=1 recovers the whole prime mass. For 1<r<=Y^(1+delta), all admissible r are primes, and the flat part of the small-cofactor statistic in Small-cofactors.md equals (kappa log(1+delta)+o(1))G. The digital upper bound there is a separate argument.

For the proof, in a fixed cell and column write b for the reduced class of n modulo q=P B^t. At each individual r coprime to q, p runs in the reduced class b/r modulo q inside an interval of length H_i/r and height x/r, up to endpoint conventions. The good-scale zero-free statement is unchanged because q stays fixed. Thorner-Zaman Corollary 3.1 applies uniformly with epsilon=.002: for tau=log(r)/log X in [0,.02] the needed exponent margin is .60-tau-(1.005-tau)*(7/12+.002)>0. Both sides have negligible subpower factors. The relative error is smaller than every inverse power of L as before. Thus the flat log-prime mass for this r before the division by log Z_a is (1+o_A(L^-A)) M_i G/r. The sum of 1/r is at most O(L), and K_k is bounded, so the final normalized additive error is o(1). This yields the assertion simultaneously for arbitrary subsets J without independence assumptions. [Thorner and Zaman, Corollary 3.1](https://arxiv.org/pdf/2108.10878)

For example let R=floor(X^.02) and take every proper admissible cofactor up to R. Write S for the product of all p<=Y. For large k, S<R. Inclusion-exclusion and H_floor(R/d)=log(R/d)+gamma+O(d/R) give

    G sum_(2<=r<=R, gcd(r,S)=1) 1/r
      = log R + gamma + sum_(p<=Y) log(p)/(p-1) - G + o(1).

The remainder is O(G 2^pi(Y)/R). The logarithmic derivative of the finite Euler product yields the positive correction sum. Multiplying this expression by the exact K_k evaluates the normalized comparator with additive o(1). Replacing K_k by its limit kappa at this stage would lose additive precision because the bracket grows like log R. On these cofactor layers the open term can therefore be specified by prime counts on the *genuine* middles compared to an explicit harmonic law.
