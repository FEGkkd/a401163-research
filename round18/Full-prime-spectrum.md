# A signed zero sum for the genuine endpoint prime count

Use Q,H,D,X,α,a,P_k from Bottom-primes.md. Fix h=floor(.002k) genuine top blocks U, b=floor(.56k), q0=HQ^b, Z=HQ^(k−h). The top cell has size Z in the integers; Y is its left endpoint, of order k³X. Fix a real, smooth, nonnegative W supported compactly in (0,1), with I=∫W>0. Put f(n)=W((n−Y)/Z), and f̃(s)=∫ f(x)x^(s−1)dx. Let ν be the distribution modulo Z of a+H times the lower k−h blocks when *every one of them* is drawn independently from D; the top and the pure prefix vanish modulo Z. For primitive χ of exact conductor q|Z put Cχ=Σ ν(c) conjugate(χ(c)). Let T=X^.00201. Define the real quantity

    K(U,a,k) = Re Σ_{q|Z, q∤q0, q>X^.49} Σ_{χ primitive mod q} Cχ
                  · Σ_{L(ρ,χ)=0, .40<Re(ρ)<.935, |Im(ρ)|≤T} f̃(ρ)/Z .

Nontrivial zeros are counted with multiplicity. This uses a finite set of characters and zeros for each k. Then, uniformly in U and the ending a,

    E_full[1_prime(n) log n f(n)] /(5/2) = I − K(U,a,k) + o(1).       (*)

No positivity or equidistribution of the signed zero sum is assumed. A fixed positive deficit K≤I−ε for one choice of genuine U and one ending along infinitely many k implies H3. If H3 fails, K=I+o(1) uniformly in both choices. For the pure source lengths g(k) of round seventeen one has g(k)→∞, so failure of H3 makes every such genuine endpoint composite for all sufficiently large k. The fixed ε criterion may give many primes within its cell, while H3 itself requires only one. The formula does not prove this deficit.

## Separate the projected family

In the comparison law, take the lowest b blocks genuine, all intervening blocks uniform, and the same fixed top. Its measure on the units modulo Z is the uniform lift of its reduction modulo q0: the fibers have Z/q0 elements, all units. For any character of conductor q|q0 the two coefficients are identical, since the genuine laws project identically. For q∤q0 the comparison coefficient is zero by character orthogonality on the kernel of the surjection from the units modulo Z to the units modulo q0. For either law the orthogonality normalization for the Λ sum is (5/2)/Z times the sum of coefficient times the corresponding character sum over n. This holds also when there is exactly one n per final residue in the interval.

The corresponding prime-log expectation divided by 5/2 for the comparison law tends uniformly to I by Bottom-primes.md. Prime powers can be ignored in both: on the genuine family each single word has mass |D|^{−(k−h)} and there are at most X^(.5+o(1)) prime powers of exponent at least two in the range. This costs X^(.5−.998α+o(1)). The projected family has the prime-power bound proved in Bottom-primes.md. Thus the remaining difference is a sum of genuine character coefficients over q∤q0.

For each q≤X^.4, use the uniform reduced-class prime number theorem (3.2) in Thorner–Zaman and the same partial summation over a smooth cell as in Bottom-primes.md. To obtain *exact* conductor q, impose (n,10)=1 on all sums then use divisorial Möbius inversion. The main terms cancel for q>1; the errors remain o(1) even when summed over all the O(log²X) possible q and their divisors. This argument applies to the full law since its total mass is one. [Thorner and Zaman, (2.1) and (3.2)](https://arxiv.org/pdf/2108.10878)

## A conductor bound for every genuine block

For X^.4<q=2^A5^B dividing Z put t=ceil(max(A,B)/16), Dq=q/gcd(q,HQ^t), s=log_X q, e=log_X Dq. The digit argument and primitive-character linearization in Bottom-primes.md apply with all the k−h slots genuine and no internal mask: 2t≤k−h+O(1). Consequently

    |Cχ| ≪ X^{−(α−1/2)e},       Σ_{χ mod q}|Cχ|² ≪ q^{1−α}.

There are two lower bounds for e. With u=max(A,B)/(8k), the larger of A,B belongs to a prime p with log_10(p)>.30. Its surviving p-adic exponent in Dq gives e≥.30u/2−O(1/k). Also s−e≤u/2+O(1/k) by the size of HQ^t, and u≤1+O(1/k). Hence

    e ≥ max(3s/13, s−.5)−O(1/k).

This inequality controls unbalanced powers of 2 and 5, including conductors whose size alone does not determine divisibility by q0. In particular one cannot infer q|q0 from q≤X^.56.

## Which zeros survive?

The normalization here always divides by Z, including the high-conductor terms. Passing from the induced to the primitive character in each Λ sum affects only powers of 2 or 5, costing O(log X) per character. Cauchy and the displayed second-moment bound give Σ|Cχ|≪q^{1−α/2}; after division by Z and summation over q|Z the total is o(1). In the primitive smoothed explicit formula the nontrivial zero sum has a minus sign. The trivial-zero terms are negligible by the same first-moment estimate. The integration-by-parts bound for f̃ and per-character zero count in Bottom-primes.md apply at this larger modulus too: T/(Y/Z)≥X^(.00001−o(1)), and taking 400000 integrations bounds the entire normalized tail by o(1), even with the trivial total coefficient bound Z. The smooth W is fixed before k tends to infinity.

Write r=1−Re(ρ), δ=.00201, A0=2.4001, α0=.7659. The zero density theorem and the two coefficient bounds give the following upper exponents, up to o(1), for bins with 0≤r≤1/2 and |Im ρ|≤T:

    E∞ = (A0(s+δ)−1)r − (α0−1/2) max(3s/13,s−.5),
    E₂ = −r + (1−α0)s/2 + (δ+A0(s+δ)r)/2.

As in Bottom-primes.md, use bins of width 1/log X in real part, the log-free density of all zeros up to T for the first bound and Cauchy on the counts per character for the second. The number of (q,bin) pairs is polylogarithmic. For s between .4 and .49, use E∞ on 0≤r≤.15 and E₂ on .15≤r≤.5. The respective maxima are less than −.0029 and −.0030; the corner calculations use rational constants. For zeros to the left of 1/2 in this small-conductor range the trivial count per character and Σ|Cχ| save a power since −.5+.49(1−α0/2)+δ<0.

For .49≤s≤1+O(1/k) and 0≤r≤.065, E∞ is negative with a fixed margin. It is affine in each variable separately on the two rectangles cut at s=.65, so check s=.49,.65,1 and r=0,.065. The largest exponent is below −.0031. At the other end, Re(ρ)≤.37 loses at most X^{−.63+(1−α0/2)+δ+o(1)} for each q, including the per-character O(T log X) zero count. This exponent is less than −.0109. The boundaries of the ranges cost no main term. These estimates yield (*) with the minus sign from the explicit formula. The auxiliary script spectrum_bounds.py checks the rational margins and does not enumerate zeros or endpoints.

There is a further saving on the left. The primitive functional equation, together with complex conjugation, sends each zero ρ to 1−conjugate(ρ) of the same character with the same multiplicity and height. For a bin of real parts near β≤.40, apply the density bound to its reflection near 1−β. The second-moment argument then gives exponent at most β−1+(1−α0)s/2+(δ+A0(s+δ)β)/2+o(1). This is maximized at s=1, β=.40, where it is less than −.00095. This proves the stated cutoff .40.

One can further omit every conductor of size .49≤s≤.55 for which e≥.47s. Use E∞ with e in place of its lower bound for r≤.20 and E₂ for r≥.20. Both save more than .002 in this range, with the left-half-plane zeros handled by the trivial first moment since s≤.55. In particular neither pure powers of 2 nor pure powers of 5 in this range are needed: for a pure prime power e=s/2+O(1/k). The formula displayed above retains these negligible terms for simpler notation.

The true single-block collision count modulo 5^8 gives a further exclusion: all q with 2^v₂(q)≤X^.001 together contribute o(1), including any subset of their zeros in the displayed strip. Since the 2-part of Z is at most X^(.301+o(1)), any remaining q>X^.49 also has 5-part at least X^(.189−o(1)). Thus both prime-power components must grow by a power of X. See Five-power.md and its rational replay five_energy.py.

The unbounded mixed-conductor interval and the signed contributions of zeros within the surviving strip remain open. An estimate for the actual digital coefficients against those actual zero sums, or a construction reaching a prime by a different form, would advance H3. The individual absolute-value estimates above leave a positive power at some interior parameters.
