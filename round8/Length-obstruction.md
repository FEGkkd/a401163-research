# A necessary size test for the last-factor strategy

The concrete finishing path in Last-factor.md starts at R4||F(m)||R_a||r and ends at R_b||r. Every legal positive step preserves or increases the decimal length. Consequently every path between these two endpoints requires

    b-a >= 4+digits(F(m)).

This is a necessary condition even if the reset bound in Moving-prime.md is drastically sharpened. Indeed, replacing a composite by its sorted prime factors cannot reduce the digit length: if the factors have total length L, their product is less than 10^L. The other segments are unchanged. Further, digits(F(m))>=digits(m) by the same argument.

The particular fourth-round Maynard construction guarantees b<=digits(r)/8. Hence a putative successful use of THIS window must have 8 digits(m) <= digits(r)-32, in particular the terminal prime is extremely large relative to m. For n=mq, q=R_a||r, this entails q >= c n^(8/9) for an absolute c>0 (indeed the four extra digits give slack). For example, log10(m)<digits(m)<=digits(r)/8-4 <= (log10(q)+1)/8-4. The existing full-dictionary Type I control extends only through powers below alpha/2=.382956... of X with n=X^(1+o(1)). It does not address the required large prime as a prescribed divisor. The inequality says nothing against other ways of reaching a prime, other prime windows, or a proof averaging much larger divisors.
