# An explicit upper bound for two prime quotients on genuine rows

Write theta for any fixed number less than alpha/2=.382956..., eta for the fixed round-nine candidate roughness, L=log X, G=product_(p<=Y)(1-1/p)^-1 and J=|I|. An ordered target pair a!=b has difference Delta=X 10^min(a,b) R_|a-b| up to sign. Count only genuine, uniform certified words. Remove candidate pairs with a shared prime; by round13/Factor-pair-audit.md the total cost is X^(-alpha eta+o(1)). When marking some of their factors, we can therefore require that the squarefree tags d,e be coprime and that every tag prime be coprime to R_|a-b|. Indeed a tag prime dividing the repdigit would divide both values.

Here is a positive sieve estimate also valid for partial tags. Let d,e together have at most four prime factors, all >X^eta, including the possibility d=1 or e=1. Set tau=log(de)/L and R=X^((theta-tau)/2). Fix any delta>0 and restrict to tau<=theta-delta. A fixed ordered tag tuple can be used with bounded multiplicity (for example a prime ordering and its two column assignments). Choose any deterministic subcollection of target pairs and tag tuples. Its normalized sum of probabilities of d|n_a, e|n_b and BOTH quotients having no prime factor <=R is at most

    (8 G^2/L^2) sum_{a,b,d,e in the subcollection} 1/[de (theta-tau)^2] + o(1).     (1)

The error is absolute AFTER summing over the grid and tags, with eta,theta,delta fixed. For full canonical tags in this region both quotients exceed X^(1-theta)>R, so simultaneous quotient primality satisfies the test. This is a genuine upper estimate with explicit constant, even when individual tag boxes have poor relative statistics.

## Proof using the two linear forms

The base conditions on w give one residue mod Tde; parameterizing the progression gives quotients with slopes P e and P d, T=7P. Sieve the two quotients. For each p>Y there are two forbidden residues except at p dividing the gap repdigit or de, when there is one. At a tag prime this is a further valuation test, so an added factor p in the sieve MULTIPLIES the base modulus. The assumption on the gap makes the other quotient a unit. Omit p<=Y, including 2,5, as actual word values are already units there. Put nu(p)=0 for those omitted primes. A squarefree sieve modulus m gives at most nu(m) residue classes at Tde m, each of mass M/(de m) plus true digital error E(Tde m).

Use the Selberg square with weight support <=R, hence remainder moduli <=Tde R^2=T X^theta. Its optimal main term in units M/(de) is 1/H(R), where

    H(R)=sum_(l<=R) mu(l)^2 product_(p|l) nu(p)/(p-nu(p)).

The optimizing coefficients have size at most a fixed divisor power, e.g. by the standard Selberg diagonalization. On expanding the square and summing absolute remainders, group by u=de[l_1,l_2]. The number of assignments, including overlaps of a tag with a sieve divisor, is at most tau(u)^O(1). Multiply by O(L^2) column pairs. The round-nine proof extends the weighted digital level to every fixed exponent below alpha/2; choose one strictly between theta and alpha/2 to absorb T. The remainder divided by W0 is smaller than every inverse power of L. Replacing the ideal mass M by W0 only incurs the same type of loss. [Ford, Selberg sieve lecture notes](https://ford126.web.illinois.edu/sieve2023.pdf)

For clarity the exact leading constant follows from an elementary convolution. Let g be the summand of H, extended multiplicatively and supported on squarefree integers, and f=g*(mu/id)*(mu/id). At a prime the nonconstant Euler coefficients of f are g(p)-2/p, 1/p^2-2g(p)/p, g(p)/p^2. Away from p<=Y and from the gap and tag primes they are all O(1/p^2). The total absolute mass of f and its first absolute log moment are bounded by a fixed power of log L, uniformly: the primes <=Y cost O(G^2) in the absolute Euler product, the reciprocal sum over gap primes above Y is O(1), and their log-weighted sum is O(log L) on splitting at L^2 and using log R_|a-b|=O(L). The at most four large tag primes are harmless. Thus the harmonic divisor sum sum_(m<=x) tau(m)/m=log^2(x)/2+O(log(2x)) gives

    H(R)= (log R)^2/(2 G^2 S_ab,de) + O(L (log L)^C),
    S_ab,de=product_(p>Y) (1-nu(p)/p)/(1-1/p)^2.

Indeed sum f(h)=1/(G^2 S_ab,de); replacing log^2(R/h) costs O(log R sum |f(h)|(1+log h)), also covering h>R. The product S_ab,de is bounded above and bounded away from zero uniformly. Since log R>=delta L/2, inversion gives an error tending to zero faster than every inverse power of G in relative terms. Inserting log R=(theta-tau)L/2 gives the factor 8 in (1).

Finally S_ab,de differs from the untagged singular factor by a multiplicative 1+O_eta(X^-eta). Round thirteen proved that the average absolute difference of the latter from one is O(1/(sqrt Y log Y)+1/(Y log Y)), uniformly when summed over all ordered pairs and divided by J^2. The proof applies to all p>Y, including those above the sieve support in the convolution constant. The harmonic sum of eligible tags at one pair is O_eta(1); hence replacing S by one costs o(1) even after multiplying by G^2 and taking arbitrary deterministic subcollections. This establishes (1).

In a positive-harmonic box with maximal tau bounded below theta, combine (1) with the marked rough denominator at z=X^(c0/log G), with c0 small enough for the chosen margin. The averaged double-prime fraction is at most (8 exp(2 gamma_E)+o(1)) [log z/(L(theta-tau_max))]^2, using Mertens and a denominator of the expected order J^2 rho^2. Here the same relative upper constant applies when using the maximum of (theta-tau)^(-2) throughout a box. It does not hold pointwise on every nonempty tuple. Sparse or irregular subsets require retaining their actual denominator errors. Within a tag box the independent numerical-prime reference has factors 1/[(beta_a-log_X d)(beta_b-log_X e)] in the corresponding normalized density. The leading Selberg factor 8/(theta-tau)^2 is substantially larger. A new one-sided estimate is required for a sharp comparison.
