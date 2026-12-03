# Distribution of the cofactor of one genuine prime

Use the round-six twin family. Write Q=10^8, X=Q^k, N=1340594^k, alpha=log_X N, H=10^6, g=3+ceil(3 log_10(k+1)), P=val(R_g), x0=HPX. Here P is of order (log X)^3. A(n) indicates the reachable words n=H(PX+s)+a_i, with s in D^k and a_i either 335511 or 335513. There are 2N different n, all coprime to ten, in [x0,x0(1+O(1/P))]. Define W(r)=sum over primes p of (log p)A(rp). In particular W(1) counts only whole primes with logarithmic weight.

**Theorem.** Let eta,delta be positive constants with eta+delta<alpha/2. Set z=X^eta, R=x0/z and D0=X^delta. Then

    sum_(d<=D0) |sum_(r<=R,d|r) (W(r)-5N 1_((r,10)=1)/r)| = o(N).

**Divisor estimates for A.** For unit e put A_e=sum_(e|n)A(n). The level estimate gives sum_(e<=X^theta,unit) |A_e-2N/e| <<_B N/(log X)^B for each fixed theta<alpha/2, B>0. The estimate holds for all unit denominators including nonsquarefree ones. It follows by reducing each nonzero additive character to its denominator t, summing 1/e over multiples of t, and using the two Fourier blocks and small-denominator contraction of round2/Distribution.md. A_e=0 on nonunits. Also A_v << N/v^alpha for v<=X coprime to 10 by fixing all but the last floor(log_Q v) blocks in each twin. For v>X there are at most two, since the varying s has length X and H is invertible mod v.

**Proof.** Take a unit d<=D0. Summing log(n/d)=sum_(p^a|n/d) log p over relevant n gives A_d log(x0/d) plus O(A_d/P), of aggregate size O(N log X/P)=o(N) for these errors. Remove terms p^a<=z. The main contribution removed is (2N/d) sum_(p^a<=z,p∤10)(log p)/p^a. Summing errors over d is bounded by sum_(e<=D0 z) log(e)|A_e-2N/e|: for each e the decompositions e=d p^a have total weight at most log e. This is o(N). Partial summation of the quantitative prime number theorem, or its von Mangoldt version, gives the prime-power main sum log z-K+O_B((log z)^(-B)), with K=EulerGamma+log 2+log(5)/4. The constant follows from the constant term of -zeta'/zeta at 1 and omission of the Euler factors at 2 and 5. Its error summed against 1/d is o(1).

Remove p^a>z with a>=2. The number of such prime powers up to V is O(sqrt(V) log V). In dyadic intervals z<v=p^a<=X use A_v << N/v^alpha, then sum dyadic contributions; above X use A_v<=2 up to X^(1+o(1)). Multiplying by X^o(1) covers the log weights and number of divisors d of each n, even with the condition d p^a|n dropped to d|n and p^a|n. The total is O(X^o(1)(N z^(.5-alpha)+X^(.5+o(1))))=o(N).

The remaining sum is over primes p>z with d|(n/p). Replacing p>z by r=n/p<=R changes only z<=p<=z(1+O(1/P)). Sum the nonnegative bound (log p) A_(dp) over d and those p. The level estimate still applies and summing the main term costs O(N log X (log z/P + log z/z))=o(N), by counting integers in that interval. Thus the dth main term is (2N/d)(log(R/d)+K), with o(N) total absolute error.

For harmonics over units, inclusion-exclusion at 2 and 5 gives sum_(u<=T,(u,10)=1) 1/u = (2/5)(log T+K)+O(1/T). Substitution T=R/d gives the claimed comparator. The total endpoint error is O(N D0/R)=o(N). Nonunit d have both sides zero.

**A concrete prime-sensitive deficit.** The d=1 instance gives

    sum_(2<=r<=R) [W(r)-5N 1_((r,10)=1)/r] = 5N-W(1)+o(N).

If for infinitely many k the proper-cofactor excess on the left is at most (5-epsilon)N, H3 follows. If H3 fails, every sufficiently large k has W(1)=0. These alternatives only use implications about this particular family.

**Limitation of the divisor tests.** For lambda(u)=(-1)^Omega(u), put W0(r)=(5N/r)1_((r,10)=1)(1-lambda(r)). This nonnegative model has W0(1)=0 and obeys the theorem's divisor tests even for D0<=R^(1-epsilon). For a unit d its discrepancy equals -(5N/d)lambda(d) times sum_(u<=R/d,(u,10)=1) lambda(u)/u. That sum is O_B(log^(-B)(R/d)). One elementary deduction uses lambda(n)=sum_(a²|n) mu(n/a²), the quantitative PNT bound for sums of mu(n)/n, and absolute convergence of sum a^-2. Omitting 2,5 in the Liouville sum multiplies its Dirichlet series by (1+2^-s)(1+5^-s), a finite Dirichlet polynomial. Summing over d proves the assertion. This model has not been identified with actual cofactors. Dilation.md gives exact opposite signs on a different reachable family.

**Sharpening the previous Type II support.** For U=X^.17 and Delta=A minus its flat comparator, higher powers m=p^a>U, a>=2 in the sixth-round signed sum contribute at most N X^(-.17(alpha-.5)+o(1)) plus X^(.5+o(1)). For the flat comparator the elementary bounds per twin are O(N/v+N/X) for v<=X and O(N/X) for v>X, hence the same upper bounds hold. The divisor coefficient is <=tau(n); use the prime-power removal above. For m>U, extending the r-sum to all r does nothing because c_U vanishes for r<=U. The convolution identity gives sum_r c_U(r)Delta(rm)=Delta(m)-sum_(d<=U)mu(d) sum_(md|n)Delta(n). The first term vanishes if m<=X^.21. Sum against Lambda(m) in the strip U<m<=X^.21: each e=md<=X^.38 receives weight in absolute value at most log e. The level estimate applies since .38<alpha/2. This strip therefore contributes o(N) and the remaining prime columns m>X^.21 still require a signed estimate.
