# Mixed digital energies reduce the original signed zero sum

In the notation of round eighteen, the contribution to the original \(K(U,a,k)\) from the union

    q ≤ X^.530,     2^v₂(q) ≤ X^.028,     5^v₅(q) ≤ X^.240

is \(o(1)\), uniformly in the genuine top word and both endings. The same is true of all remaining zeros with \(\Re\rho\ge.906\). The bounds hold after taking the absolute value of each individual summand in the indicated part. Thus a signed obstruction of order one must have conductors passing **all three** strict lower bounds and zeros in the smaller strip \(.40<\Re\rho<.906\). The estimates below leave this signed sum open.

## A block estimate at every CRT aspect ratio

Put \(x=A/(8k),y=B/(8k)\) for \(q=2^A5^B\), and let \(l=\log_{10}2,\ h=\log_{10}5\), so \(s=lx+hy=\log_X q\). Let \(a_0=.7659,\ b_2=.8659,\ b_5=.9578\) and put

    E(x,y) = a₀ min(x,y) + b₂ l (x−y)₊ + b₅ h (y−x)₊.

The dictionary has \(M=1,340,594\) different digits. For a one-letter projection with residue counts \(c_j\), the exact values of \(\sum c_j^2\) at \(2^8,5^8,10^8\) are respectively \(14,762,666,920,\ 7,915,426,\ M\). Dividing by \(M^2\) gives an upper bound on the probability that a difference of two independent letters hits **any** one residue, by Cauchy applied to \(\sum c_jc_{j+t}\). These bounds are at most \((2^8)^{-b_2},(5^8)^{-b_5},Q^{-a_0}\), respectively.

For two independent words \(w,w'\) of length \(j\), the probability of \(w-w'=z\bmod q\) is \(O(X^{-E(x,y)})\), uniformly in \(z\) and \(q\mid Q^{j+O(1)}\), with a fixed implied extension in the number of blocks. Strip the lowest block, requiring the letter difference to hit a given class modulo \(\gcd(q,Q)\). After its two letters are fixed, dividing by that gcd gives another prescribed class for the remaining word difference, since \(Q/\gcd(q,Q)\) is a unit modulo \(q/\gcd(q,Q)\). Iterate, losing a bounded constant at at most two partially exhausted prime exponents and at any bounded number of missing blocks. There are \(\min(A,B)/8+O(1)\) joint stages and \(|A-B|/8+O(1)\) single-prime stages. Multiplication by \(H=10^6\) affects only boundedly many exponents.

The resulting character second moment is

    ∑χ mod q |Cχ|² ≪ X^{s−E(x,y)}.                                      (1)

Indeed full-character orthogonality gives exactly \(\varphi(q)\) times the collision probability of the two independent endpoint residues.

For the individual primitive character bound put \(t=\lceil\max(A,B)/16\rceil,\ J=H Q^t,\ d=q/\gcd(q,J)\), and split a full word into a low word \(w\) and an independent high word \(z\) after \(t\) digits. The primitive-character linearization of round eighteen turns the high average into its additive Fourier transform \(F(\xi)=\mathbb E_z e(\xi z/d)\) at \(\xi=c_0(a+Hw)^{-1}\bmod d,\ (c_0,d)=1\), times a unit complex factor depending on \(w\). Both word lengths suffice for the preceding collision estimate at \(d\), since \(d\mid Q^t\) and \(k-\lfloor .002k\rfloor-t\ge t-O(1)\). Write

    T₀ = max(x,y)/2,   u=(x−T₀)₊,   v=(y−T₀)₊,   G=E(u,v)−(lu+hv)/2.

The normalized prime exponents in \(d\) are \(u,v\) up to \(O(1/k)\). Inversion and multiplication by a unit permute units, so for the frequency distribution \(P\), \(\sum_\xi P(\xi)^2\ll X^{-E(u,v)}\). Parseval gives \(\sum_\xi |F(\xi)|^2\ll d X^{-E(u,v)}\). Apply ordinary Cauchy to the counting-measure sum \(\sum_\xi P(\xi)|F(\xi)|\) to obtain

    |Cχ| ≪ X^{−G}.                                                       (2)

This uses the collision estimates on both sides of the split.

## Fixed-modulus zero bound

Use the normalization and explicit-formula estimates from round eighteen, with \(\delta=.00201,\ A_0=2.4001,\ r=1-\Re\rho\). For \(\Re\rho\ge1/2\), (2) and (1) respectively give the exponents

    (A₀(s+δ)−1) r−G,    −r + (s−E(x,y)+δ+A₀(s+δ)r)/2.                 (3)

For \(\Re\rho<1/2\), the per-character count and (1) give the exponent \(-.5+s-E(x,y)/2+\delta\). All exponents have an additional \(o(1)\), uniformly. The density input is the fixed-modulus estimate (2.1) of [Thorner and Zaman](https://arxiv.org/pdf/2108.10878), used with the same real-part bins and height cutoff as in [round eighteen](../A401163-round18/Full-prime-spectrum.md).

The exact rational verification below covers the parameter regions \(s\ge.49\) and \(s\le.530\) or \(lx\le.028\) or \(hy\le.240\), with the lower bound on \(s\) imposed in each case. We have \(0\le x,y\le1\) for large \(k\). Replace \(l,h\) by \(.30103,.69897\) for the finite calculation. The error in each logarithm is less than \(10^{-7}\), certified via the series \(2\operatorname{atanh}((n-1)/(n+1))=\log n\) for \(n=2,10\). All three exponents change by less than \(10^{-6}\) for \(x,y\in[0,1]\) and \(0\le r\le1/2\), by direct substitution. The rational calculation relaxes each parameter cutoff outwards by \(10^{-5}\) and requires a negative margin of at least \(10^{-5}\).

Partition the unit square into boxes of side \(1/25\) and cut by the four angular sectors separated by \(y=x/2,x,2x\). On each resulting polygon \(G,E,s\) are affine. For a fixed \(r\), so are the expressions (3). Clip also to the conductor cutoffs. At the vertices let \(D=A_0(s+\delta), V=s-E(x,y)\). Every vertex has \(1<D<2\). For margin \(m=10^{-5}\) the sufficient conditions on a switching value \(r_*\) are

    max_vertices (V+δ+2m)/(2−D) ≤ r* ≤ min_vertices (G−m)/(D−1).

The checker verifies exact nonempty intersections with \([0,1/2]\), and checks the left-half bound at all vertices. Below \(r_*\) the first exponent of (3) supplies the margin, above it the second supplies it. At the midpoint of the admissible switching interval the largest right-half exponents on the three clipped regions are respectively below \(-.00052,-.00072,-.00382\). The fixed margins absorb the logarithm approximations, all \(O(1/k)\) rounding and the polylogarithmic number of bins and divisors.

Finally, on all remaining conductors \(s\ge.530\), check the first exponent of (3) on \(0\le r\le.094\). It is affine in \(x,y\) on each angular sector at fixed \(r\), and affine in \(r\) for fixed \(x,y\). Using the four sectors clipped only by the unit square and \(s\ge.52999\), the greatest rational vertex value at the two \(r\) endpoints is below \(-.00088\). This proves the new uniform upper edge of the real-part strip.

    python A401163-round19/mixed_energy.py A401163-round2/A401163-round2-results.zip
