# How much can an extra prime modulus change the original loss?

A digital large-sieve estimate controls residue variation of the ACTUAL signed kernel on every exact R17 pattern. No independence between factor count, primality and certified digits is assumed.

Fix one ending and an interior string v as in R17, and use probability measure mu on its genuine completions (thus divide this ending's A_v mass by N). The bottom b=floor(.54k) positions are independent true alphabet slots, disjoint from the mask. The same proof applies with additional restrictions on the higher digits which leave those slots independent, or with bottom slots completely unrestricted as under W_v. Let R=X^delta with 0<delta<.135 fixed and M run over primes in [R,2R]. For any complex K on the incidences, write m=E_mu K, m_{M,a}=M E_mu[K 1_{n=a mod M}]. Then

    average_M (1/M) sum_{a mod M} |m_{M,a}-m|²
           <= R^(-(2alpha-1)+o(1)) E_mu |K|².

The constants are uniform in v and in K. The normalization here is exactly M for every cell and includes nonunits. This assertion is useful for rough cubic and prime observables even when their unsplit means remain unknown.

Proof. Let F(theta)=E_mu e(theta n). For T comparable to R, the two-independent-run argument from round two using ell=floor(log_Q(T²)) slots in each run gives

    sum_{T<=t<2T,(t,10)=1} sum_{a mod t}* |F(a/t)|
        << T^(2(1-alpha)+o(1)).

Indeed the two l2 norms of the coefficient vectors are |D|^(-ell/2), and Cauchy followed by the additive large sieve gives (Q^ell+O(T²)) |D|^(-ell). Translation and the fixed endpoint slope H cause no loss, since H and Q permute the reduced numerators. The two runs fit in the clean bottom slots. For T comparable to R², one run suffices to show

    sum_{T<=t<2T,(t,10)=1} sum_{a mod t}* |F(a/t)|²
        << T^(2(1-alpha)+o(1)).

In the latter case ell=4 log_Q R+O(1)<b by the strict threshold on delta. The unused digit transform has magnitude at most one. The estimate for the first inequality used the same maximum total length 4 log_Q R+O(1). Both bounds hold for W_v as well since its low-slot squared norm is even smaller.

Consider the Gram matrix in L²(mu) of the exponentials e(a n/M) over all 1<=a<M and M in the band. Entries are F(a/M-b/M'). Diagonal entries equal one. In any diagonal block with the same M, the maximum absolute off-diagonal row sum is no greater than the first displayed rational-point bound at T~R, since every nonzero difference in that row is distinct modulo M. Hermitian symmetry gives the same column bound, so the operator norm of these off-diagonal terms is O(R^(2(1-alpha)+o(1))). For distinct M,M', the difference has exact denominator MM', and for each ORDERED pair of moduli the pair of nonzero numerators injects into reduced numerators modulo MM' by CRT. The modulus MM' admits at most two orderings. Consequently the squared Hilbert-Schmidt norm of the between-block entries is at most twice the second rational-point estimate at T~R², summing a fixed number of dyadic ranges. Its square root is again O(R^(2(1-alpha)+o(1))). This bounds the full Gram operator norm by 1+O(R^(2(1-alpha)+o(1))).

Duality bounds the sum of squared absolute values of the coefficients E_mu[K e(an/M)] over all nonconstant characters by that norm times E_mu|K|². For each M, finite Parseval identifies its nonconstant sum exactly with (1/M) sum_a |m_{M,a}-m|². Divide by the number of primes in the band, asymptotic to R/log R. This gives the claim. [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

For the two endings and each A_v,W_v use the cubic K or its counterpart: |K|=O(L), and the genuine uniform upper rough sieve even gives E|K|²=O(L). In a cell indexed by a on n_0 the second endpoint uses a+2, which permutes all residues. Apply the variance bound to the four separate terms of the normalized loss and use Cauchy. Except in the two special residues, replacing M by phi(M)=M-1 scales the entire cell loss by 1-1/M, which introduces only an O(1/M) shift at any fixed bounded threshold (or bound the mean square directly). The special cells can be set aside at total fraction O(1/R). Thus at R=X^.01, for every v the fraction of pairs (M,a) changing its loss d_v by more than any fixed positive amount is O(X^(-.0053+o(1))); any exponent strictly below .01(2alpha-1) is permissible. In particular, a fraction >=X^(-.004) of all (v,M,a) with cell loss <=.588 would force (1-o(1))X^(-.004) or more of the actual v to have loss <=.590, which still dominates R17's O(X^(-.005)) exceptions. This proves H3 conditionally, without any special arithmetic equidistribution input on these larger moduli. It does not establish the required lower fraction. Conversely mere random refinements into such residue classes cannot create a substantial new favorable population when the original losses are uniformly too high. For the much smaller R used in Residue-branches.md the independent sieve and prime estimates instead certify even individual adaptively chosen cells on most v.
