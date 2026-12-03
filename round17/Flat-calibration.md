# Calibration on the actual comparison measure

Let B=(N/X) per unrestricted tail in each endpoint progression. For the original E=T_k-V5, the exact arithmetic target is P_A+|V5|-5N+o(N). It is sufficient but stronger than asking for any fixed positive lower prime density to demand its lower bound -3.66 N, with the round-six goal T. In the flat model the expected five-factor marked contribution is unusually small. Fix the marked prime, count it last by fixed-modulus PNT with its four unmarked primes held fixed. The limiting value for the logarithmically marked five-prime mass in units of N is

    b5 = (5/4!) integral_{t_i>.17, sum t_i<.79} dt_1 dt_2 dt_3 dt_4 / (t_1 t_2 t_3 t_4).

The sum bound means the remaining mark has exponent >.21. Dividing by 4! counts each possible marked prime once. The positive simplex has volume .11^4/4!; the product of its four coordinates is between .17^4 and (.79/4)^4 by AM–GM. Thus .00083<b5<.00153. This is a calibration of the flat comparator, not an upper bound on genuine five-factor endpoints.

For the cubic weights let D_j(s) be the unordered j-prime exponent density at total mass s, namely (1/j!) integral prod 1/x_i over the simplex sum x_i=s, x_i>eta, in the first j-1 coordinates. For j>=2, after multiplying by s=sum x_i, use symmetry in the j coordinates to cancel one denominator. It gives F_j(s)=s D_j(s)=integral_{(j-1)eta}^{s-eta}F_{j-1}(b)db/b. The integral is zero when its upper endpoint is smaller than its lower endpoint. F_1=1 above eta, zero below; individual boundary assignments do not affect the integrals. The F_j are nonnegative and increasing. Each flat class has log mass 5F_j(1)N+o(N), from fixing all but the last prime, counting the last by PNT in the fixed ending modulo H, and ordinary reciprocal prime summation. The interval in n has relative width comparable to k^(-3), so endpoint PNT errors with arbitrary log savings suffice; boundary strips in exponent space have vanishing volume. Repeated rough primes cost o(N).

For j>=2 the flat log-weighted sum of the additive mark in g for class j, divided by 5N, tends to

    H_j = integral_eta^min(y,1-(j-1)eta) (y-t) F_{j-1}(1-t) / [t(1-t)] dt.

The symmetry factor is absorbed by selecting one of j marks. For j=1 the mark vanishes. Therefore the limit for the jth contribution to G(B)/N is 5(F_j(1)-H_j/.44); for J(B) multiply this by +1 for j=1 modulo 3 and by -1/2 otherwise.

The program flat_certificate.py bounds these integrals using only integer floor/ceiling divisions on a grid of mesh 1/12800. The lower and upper step envelopes propagate the monotone numerator F_j and bound 1/t separately by the respective endpoint. In the tag integral the entire integrand is decreasing up to y<1/2. Every outward rounding uses a fixed scale of 10^14. This verifies analytic constants and performs no search over starting values, words, or endpoints. The resulting flat limits satisfy

    15.116 < lim G(B)/N < 15.160,   -1.107 < lim J(B)/N < -1.077.

For the ordinary cubic phase, the target from Cubic-moment.md is compatible with this comparator. Write M_k for the real part of the centered sum in the intermediate Fourier modes of Arithmetic-spectrum.md, normalized by N and summed over the two endings. Then J(A)/N=J(B)/N+M_k+o(1). In particular a limsup of normalized dyadic-length averages of M_k at least -.593 would imply H3. This is a sufficient correlation estimate; the tested integrals provide no lower bound on M_k.
