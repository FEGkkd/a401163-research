# An additive-accuracy identity for the full arithmetic pair statistic

Use the genuine uniform rows W in round10/Counts.md, with W0=|W|, N=X^alpha, M=N/T, I the J~const*L columns, L=log X, G comparable to log L. The same word w occurs at every column n_i(w)=R_i X+(2X+w)/7. Write C_i for the indicator of a squarefree candidate with at most three prime factors above X^eta, and B_i^(2), B_i^(3) for the two exact composite types. Let C(w)=sum C_i. On all sufficiently large lengths E C^4=O(G^4): expand in terms of 1,2,3,4 distinct columns and apply round12/True-pairs.md.

## Six ordinary prime congruences identify a word

Let D be the primes X^.17<p<=X^.18; m=J sum_(p in D) 1/p is asymptotic to J log(.18/.17). An auxiliary incidence is an (i,p) with p|n_i. Let S(w) count such incidences on the row. No such p occurs in two columns since it would divide R_(b-a)<X^.005. At any single column there are at most five of them because n_i<<X^1.005. Thus S<=5J deterministically. Direct calculation on the genuine distribution gives

    E S=m+o_A(L^-A),   Var S=m+o(1).

Indeed any fixed incidence imposes one residue modulo Tp. Two different primes, in the same column or different columns, impose one class at Tpq. The old weighted distribution level X^.37 covers all these Tpq. Summation over p,q costs divisor multiplicity at a fixed pq and at most O(J^2) assignments of columns, all absorbed by the stretched-exponential remainder. For the same prime, two distinct columns have zero joint mass. In E[S(S-1)] the main sum is m^2-J^2 sum_D 1/p^2=m^2+o(1). The single- versus ideal-row mass normalization has superlog accuracy. No estimate for a product of six prime moduli was invoked.

Put V=S/m. Then V is bounded and E[(V-1)^2]=O(1/J); the Lipschitz bound for x^6 on this bounded interval gives ||V^6-1||_2=O(J^-1/2). Also E[V^6]=1+O(1/J) by the linear Taylor term, since E[V-1] is superlog small. These are consequences of the first TWO moments.

Choose any deterministic set of target column pairs (for example all macroscopic spacings), and a nonnegative mask f_ab(w)<=C_a C_b. It can select the ACTUAL 22, either orientation of 23, or 33, using full primality and factorization. Put F=sum f_ab over ordered distinct pairs. Since |F|<=C(C-1), Cauchy-Schwarz gives

    |E[F V^6]-E F| << G^2/sqrt L=o(1).

In each pair summand of the expansion, retain only ordered auxiliary six-tuples on six distinct columns different from a,b. The discarded tuples number O(J^5) per target pair per row: any equality of auxiliary columns or match with a target fixes a column choice and there are <=5 prime choices there. After dividing by m^6 the cost is O(E F/J). For the corresponding sum of single candidate indicators the same argument gives error O(G/sqrt L). This is small enough to square the candidate mean, since c=O(G). These estimates hold simultaneously for arbitrary bounded target masks dominated as above.

For an ordered six-tuple (i_j,p_j) on distinct allowed columns and distinct primes in D, solve

    w = 7c0-2X modulo T,
    w = -2X-7R_(i_j)X modulo p_j   for j=1,...,6,

where c0 is the old CRT residue. Take the least nonnegative solution w*. The modulus T product p_j exceeds X^1.02; hence there is at most one word in [0,X). A tuple with any repeated prime at distinct sites contributes zero. Define its contribution to a target (a,b) to be zero unless w*<X and the k digits in base B really are the certified blocks; otherwise its contribution is f_ab(w*). This gives a sum over column numbers and ordinary primes, with NO original integration variable w or unresolved row multiplicity.

Explicitly define Fstar as the sum of these contributions over all chosen target pairs and their allowed tuples, divided by W0 m^6. Then Fstar=E F+O(G^2/sqrt L). For cstar sum single C_a by the analogous six-tuples excluding a, with the same normalization; cstar=c+O(G/sqrt L). Choosing F to count ordered composite pairs gives, for each fixed t,

    (c-t)(c-t-1)-2p2 = (cstar-t)(cstar-t-1)-Fstar+o(1).

A fixed positive surplus on the right on unbounded good lengths would prove the desired inequality on that subsequence. With no target mask, the normalized distinct-column six-tuple count is 1+O(1/J); its formal product main sum differs from 1 by O(1/J) for repeated columns and a negligible inverse-square-prime tail for repeated prime labels. This is aggregate normalization, not independence for individual six-tuples. In fact the formula evaluates the true fraction of CRT solutions with certified digits. Using 1/(product p_j) per single tuple or ignoring the digital test has no justification; individual tuple moduli already exceed the numerical interval. There is no sign estimate for the CRT sum with the two target factorizations retained. No enumeration of this sum was run.
