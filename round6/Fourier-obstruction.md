# The old uniform digit dictionary fails a global Fourier bound for primes

Write e(x)=exp(2πix), Q=10^8, M=1340594, f(y)=M^(−1) sum_{d in D}e(dy), F_k(y)=product_{i=0}^{k−1} f(Q^i y), and X=Q^k. Here D is exactly the archived eight-digit dictionary, not the set of all possible reachable blocks. For every real theta,

    sum_{a<X} |F_k((a+theta)/X)| ≥ Lambda^k,
    Lambda=(Q/M) sqrt(40^3/5576) > Q^.300.

Its exponent is approximately .30032891664. This rules out using the global upper bounds X^(1/5+o(1)) or X^(23/80+o(1)) for this uniform product. These exponents arise, under their respective digit hypotheses, in Maynard's two restricted-digit arguments. His sharper result for an interval of base digits does not apply to an arbitrary set of the same size. [Maynard, section 8 and proof of Theorem 1.1](https://arxiv.org/pdf/1510.07711) [Maynard, section 16](https://arxiv.org/pdf/1604.01041)

## A finite certificate valid at every frequency shift

Take r=1000 and b=18423. In the coset b+j(Q/r), exactly the following j belong to D:

    234 252 273 301 315 321 325 331 333 336 370 373 424 427 433 477 533 536 552 564
    565 574 579 591 616 617 655 657 678 713 714 721 754 757 763 764 774 782 791 797

This set J has size t=40. Its additive energy E modulo r is 5576, obtained by squaring the counts of each pair sum and adding. The script fourier-witness.py reindexes the round-two archive and reproduces the exact coset. The final threshold is tested by the integer inequality (Q²t³)^5 > Q³(M²E)^5.

For g(a)=f((a+theta)/Q), project onto this digit coset by averaging g(a+l r) with the phases e(−bl/(Q/r)) over 0≤l<Q/r. The triangle inequality shows this operator cannot increase the sum of absolute values. Orthogonality leaves e(b(a+theta)/Q) S(a)/M where S(a)=sum_{j in J}e(j(a+theta)/r). Summing over a mod r gives sum |S|²=rt and sum |S|⁴≤rE. The last inequality uses the triangle inequality because congruent pair sums can carry different phases for nonintegral theta. Hölder now gives sum |S|≥r sqrt(t³/E). Repeating each of the r magnitudes Q/r times proves the one-digit bound.

For the induction write a=v+c Q^(k−1). The first low-denominator factors are independent of c, and the sum over c of the remaining |f| is the one-digit bound with shift (v+theta)/Q^(k−1). This proves the stated inequality by induction. Even Fourier inversion and the mere support size M^k force an exponent at least 1−alpha=.234087... for any probability weights on these digital words; the stronger .300 certificate concerns the specified uniform weights.

For the reachable twin pair the suffix slope H=10^6 is not invertible modulo X. Use the natural enlarged grid mod HX. The normalized union transform equals a phase times F_k(Hy) times the average of the phases at the two suffixes. More generally fix m distinct equal-length suffixes a_i modulo H. For each grid index v mod X, sum over all lifts v+jX. The mean squared magnitude of the suffix average over j mod H is exactly 1/m by character orthogonality, uniformly in v and any common sampling shift. Its mean absolute magnitude is at least 1/m since its modulus is at most one. Thus the enlarged-grid Fourier sum is at least (H/m)Lambda^k. Prepending literal fixed or growing threes is a translation for each k and does not change magnitudes.

The obstruction is specific: it rules out this input to a global absolute-value estimate. It does not bound the Fourier sum on just the minor arcs, remove the possibility of signed cancellation against primes, or preclude a different distribution on reachable words.
