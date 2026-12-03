# Many composite columns on a single reachable tail

With the notation of Seven.md set alpha=log_B(1340594)>0.765, N=|D|^k, L=log X, and s=5+floor(log(k+1)). For all sufficiently large k there is a single w in D^k, w=-2X modulo 7, and at least c log log X different exponents a in [s+70,h/200], separated by at least 40, for which L_a is squarefree with between two and four prime factors. More precisely it has one prime p between 11 and H=exp(L^(1/3)/2) and all its other prime factors exceed z=exp(L^(1/3)). The constant c is absolute for this fixed alphabet. For every such a, the *multiple* 7L_a is reachable from the common R_s.

## Distribution available without a primality hypothesis

For a unit modulus e let E(e)=max_c |#{w in D^k: w=c mod e}-N/e|. For every fixed A and every fixed J,

    sum_(e<=X^.37, gcd(e,10)=1) tau(e)^J E(e) << N/(log X)^A.

This uses the two-block large-sieve proof and small-denominator contraction in round2/Distribution.md. For clarity, reducing frequencies to primitive denominators t|e introduces the multiplier sum_(e=tj) tau(e)^J/e << tau(t)^J (log X)^O_J(1)/t by submultiplicativity and the elementary divisor-power moment (majorize tau(j)^J by tau_(2^J)(j) for integer J). The rest of that proof uses tau(t)^J <<_epsilon t^epsilon, allowing any fixed J, .37<alpha/2 and 2alpha>1. Taking the maximum over residues only removes phase factors; nonsquarefree e are included. The proof uses no primality weights.

## Average over a small marked prime

Take a fixed a in the stated range and tag a prime 11<=p<=H dividing L_a. The multiset to sieve consists of v=L_a/p for the corresponding w. Requiring d|v is exactly one congruence

    w = -2X - 7 R_a X (mod 7pd).

This already imposes the necessary condition modulo 7. For d coprime to 10 the main term is M_p/d where M_p=N/(7p). For d divisible by 2 or 5 the count vanishes, since w, r, L_a, and v all end in units. Thus the density parameter rho(p') equals 1 at every prime except 2 and 5, where it equals 0, including the cases p'=7 and p'=p in the unit rule. The uniform local density hypotheses in Martin (10)-(11) follow from Mertens with two fixed primes omitted.

Set y=X^.36. Define T_p=sum_(d<=y,unit) mu(d)^2 3^omega(d) E(7pd). Group by e=7pd, absorbing the number of possible p and the weight into a fixed power of tau(e). Since 7Hy<X^.37,

    sum_p T_p <<_A N L^(-A).

Remove bad p with T_p>M_p L^(-3). Their total M_p is negligible to every fixed inverse logarithmic power by increasing A. For each good p the remainder condition (12) holds, including the d=1 error on the raw cardinality. The variables satisfy v <= L_a << X^1.005 < y^2.8. With g=2.8<3-.074267, (18) of Greaves as stated in Martin gives a mass >> M_p/L on v with modified factor count at most three, with bounded weight W(log Pmin(v)/log y). The same fixed sieve parameters work for all good p and a. The weight near zero is O(u^2). Since v>1 for large k, removing Pmin(v)<=z costs at most O(M_p L^(-4/3)) per good p. Summing uses sum_(11<=p<=H) 1/p=(1/3)log log X+O(1), by Mertens. Thus the surviving weighted mass is >> N log log X/L. [Martin, section 3, conditions (10)-(18)](https://personal.math.ubc.ca/~gerg/papers/downloads/UBLAPPR.pdf)

## Remove square divisors, then choose the common word

On survivors p is the unique prime <=z dividing L_a and p^2 does not divide L_a. For a prime t>z with t^2<=X, the condition t^2|L_a implies one congruence on w modulo t^2. Fixing all but the last floor(log_B(t^2)) letters permits at most one completion in that class, giving O(N/t^(2alpha)). Summing this over t>z costs O(N z^(1-2alpha)). For t^2>X the same congruence permits at most one w in [0,X), while t<=sqrt(L_a)<<X^.5025. These losses are o_A(N/L^A) since alpha>.5025. The tag uniqueness bounds the total weighted square loss by a constant times these counts; one cannot insert an independent factor H here. On squarefree v its modified count equals Omega(v). The surviving weights are bounded above, so for this a there are >> N log log X/L different w with 2<=Omega(L_a)<=4.

Take one progression of step 40 beginning at s+70. It has asymptotically a positive constant times L elements. Sum the uniform bound for each a and divide by at most N possible words. This proves the claimed multiplicity on one word for every sufficiently large k. The tags need not coincide. Every counted column has the explicit proper divisor p. This supplies no instance of the two-prime hypothesis in Seven.md.

## A first-moment target involving only one prime at a time

Let A_k be a set of exponents a>=s(k)+70 separated by at least 40. Let W_k be the genuine words w=-2X mod 7. If for infinitely many k

    sum_(a in A_k) #{w in W_k: L_a(w) prime} > |W_k|,

then H3 follows by pigeonhole and Seven.md, with any s(k) tending to infinity. This criterion needs an aggregate lower bound for single primes. It imposes no fixed pair of prime forms and no common almost-prime tag.

For scale only, there is an explicit sufficient marginal estimate. Use the grid of spacing 40 in [s+70, C h] with s=o(h). If for every such a, along infinitely many common k, the single-prime count is at least c0 |W_k|/log(X*10^a) for a fixed positive c0, the sum of reciprocals tends to log(1+C)/(40 log 10). Taking fixed C with c0 log(1+C)>40 log 10 suffices. Large C places most of this grid outside the proved sieve range. Neither the marginal estimate nor its aggregate version follows from Type I. The first-moment target is sufficient, not claimed necessary.
