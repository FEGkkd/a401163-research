# Counting primes on the genuine round-nine rows

All logs are natural. Keep B=10^8, X=B^k, L=log X, h=8k, Y=L^(1/3), P the product of primes <=Y except 2 and 5, T=7P, N=1340594^k, alpha=log_X N. The old set W consists of the genuine k-block words w in D^k satisfying w=7c-2X modulo T. Here c=1 modulo 3 and 3c=X modulo every other prime in P. Its size W0 is (1+o(1))M, M=N/T, with relative error smaller than every inverse power of L. Define R_a=(10^a-1)/3, r=(2X+w)/7, n_a=R_a X+r, s=5+floor(log(k+1)). The grid I consists of a=s+70+40j<=h/200, j>=0. Every n_a is prime to the product of primes <=Y. Every 7n_a is reached from the same pure R_s, and two prime columns on one word give a positive path to a whole prime by round nine.

Let C count all (w,a) on this precise cohort and grid for which n_a is squarefree, has at most three prime factors and its least prime exceeds X^eta, where eta>0 is the sufficiently small constant already fixed in round nine. Let H count prime incidences. Every prime here counts in C. The round-nine lower bound is uniform per column, so C >> M log Y.

## A matching upper bound and typical rows

For a fixed tuple of j=1 or 2 distinct columns, upper-bound the number of words such that their values all avoid primes in (Y,X^delta), with delta fixed small enough below eta. For p in this range each column forbids a single residue mod p. In a pair the roots coincide exactly when p divides R_|a-b|, since n_b-n_a=X 10^a R_(b-a) for b>a and p does not divide 10X. Let nu(p) be the number of distinct forbidden residues. For squarefree d supported on these primes the count satisfying a forbidden residue at every p|d is M nu(d)/d plus an error bounded by nu(d)E(Td), with E the round-nine maximum digital discrepancy. This follows by CRT and includes all residue classes, not only the zero class. Here nu is multiplicative on squarefree numbers.

For j=2 the exceptional primes contribute bounded harmonic mass uniformly in the columns. Indeed sum_(Y<p<=L^2) 1/p=log 6+o(1) by Mertens; larger primes dividing R_|a-b|<X^.005 contribute O(1/L) because there are O(L) such factors. Therefore product_(Y<p<X^delta) (1-nu(p)/p)^(-1) is comparable to (L/log Y)^j with uniform constants. The comparisons include a fixed power of delta.

Here are details of an upper-bound Selberg sieve. With R=X^.05, its denominator is the sum over squarefree d<=R on those primes of product_(p|d) nu(p)/(p-nu(p)). The unrestricted Euler product is as above. Under its normalized measure a prime occurs with probability nu(p)/p, giving mean log d <=j delta L+O(1). Choose delta<min(eta,.01); Markov retains at least half the product at d<=R. The Selberg square majorant has main term M divided by the denominator. The optimal coefficients satisfy |lambda_d|<=product_(p|d)(1-nu(p)/p)^(-1)<=2^omega(d) for large k. In its expanded square, grouping by the lcm e and the at most nu(e) choices of residues costs at most 16^omega(e). Because e<=R^2, the old weighted level theorem gives error O(N exp(-c sqrt(L)))=o_A(M L^(-A)). This proves at most O(M (log Y/L)^j) surviving words, uniformly. The classical Selberg upper bound and the denominator formula follow by diagonalizing the square of divisor weights with lambda_1=1.

In particular C is bounded above by O(M log Y). If Z(w) counts the candidates on a word, its first moment is comparable to log Y, and its second moment is O((log Y)^2), after normalizing by W0. Cauchy-Schwarz applied above half the mean shows a fixed positive proportion of genuine words carry at least c log Y candidates. This also holds if the grid is shortened to a fixed positive fraction of its length. In particular, take its initial part of width <eta h/2. Then every pair of these rough candidates on each such word is coprime, since any common prime would divide R_|a-b|<X^eta. This conclusion concerns actual reachable multiples and allows all the individual columns to be composite.

## Exact target size

Since log Y=(log log X)/3, uniformly at large k,

    (H/C) log log X is comparable to H/W0.

Thus the requested divergence is equivalent to an unbounded average number of individual prime columns per genuine word. Finding strictly more than W0 prime incidences for arbitrarily large k already proves H3. Incidence.lean checks the strict threshold against the original R2.H3; equality alone allows one prime per word.

With Z_a=R_a X, put kappa=log(201/200)/(40 log 10). Riemann summation, or integral comparison of the decreasing reciprocal function on the step-40 grid, gives sum_a 1/log Z_a=kappa+O((s+1)/L). Here log Z_a=L+a log 10-log 3+O(10^(-a)). This quantitative error times log Y tends to zero. The grid constant is small, fixed, and positive.
