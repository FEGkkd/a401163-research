# A common suffix after factoring both endpoints

Assume n in the sifted family of Dilation.md is composite, and write n=p1 ... ps with p1<=...<=ps, all primes greater than 5. Write v for the full decimal concatenation p1||...||ps and t for its number of digits. The two reachable integers n and 3n have legal whole-number moves to v and 3*10^t+v respectively. All their large prime factors initially agree exactly. After the moves, the two new endpoints have

    gcd(v,3*10^t+v)=gcd(v,3*10^t)=gcd(v,3) in {1,3}.

Indeed the last digit of v is the last digit of ps, so v is coprime to 10. Each source therefore reaches a pair with no common prime divisor greater than three, whenever the original lower member has yet to be prime. Individual members of this new pair can remain composite and can have different small factors. Their common suffix is available for further contextual rewrites in either branch.

Prefix.lean formalizes independent choices of the seven-digit prefix images for every nonempty Boolean list and every fixed prime-token tail. Refactor.lean verifies the Liouville sign identity, sorted factor-list insertion, both whole-number moves, and the gcd calculation for arbitrary decimal length with a last digit coprime to 10. Deciding how to exploit this common suffix to produce a whole prime remains open. In particular this is a new relation between two intermediate states in H3, with no hypothesis on the distribution of primes.
