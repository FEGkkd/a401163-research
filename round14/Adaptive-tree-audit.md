# Audit of an adaptive full-domain two-site upper bound

This note audits the proposed stopping-tree method on the actual uniform certified words. It does not replace canonical tags by a harmonic model beyond the digital distribution level. Instead it chooses a shorter prime prefix that always stays inside that level.

Fix theta<alpha/2 and a homogeneous type i in {2,3}. Delete the actual candidate pairs with shared prime factors, at the established power cost. Both remaining values are squarefree products of exactly i primes above X^eta. Sort their 2i prime factors increasingly, retaining the column label of each prime.

## The stopping rule is valid on the full factor domain

Start with tau=0. Mark the current least remaining prime p when

    log_X p <= (theta-tau)/2,

and update tau by adding log_X p. Stop when the condition fails. The largest prime factor at each site exceeds X^(1/i), and 1/i>theta/2, so it can never be marked. There are at most 2i-2 marks, with at most i-1 at either site. Every accepted mark leaves

    theta-tau_new >= (theta-tau_old)/2.

Therefore, at termination,

    theta-tau >= theta/2^(2i-2),
    R=X^((theta-tau)/2) >= X^(theta/2^(2i-1)).

Let d,e be the marked products at the two sites. Then de=X^tau, and every prime factor of either quotient n_a/d,n_b/e exceeds R. The ordered list and its side labels are uniquely determined by the actual pair. This covers balanced values and pairs whose canonical products exceed X.

For an upper bound, sum sieve supersets over all allowed lists. A list need not be the initial list of the prime factors of every word in its sieve superset; consequently such supersets can overlap. This is harmless for an upper bound. No assertion that these supersets partition the word space is needed.

## Sieve constants and accumulated error

The two divided forms have sieve dimension two. At a prime above Y the root count is two, except that it is one when the prime divides de or the column gap, assuming gcd(de,gap)=1. The discarded shared-factor pairs guarantee this coprimality on actual input. Primes at most Y are omitted because the genuine words already avoid them. For 2 and 5 this omission is a statement about the digital support, not a claim that the unrestricted progression has no roots.

Take Selberg weights supported at R. For every leaf, their expanded congruence moduli are

    Tde [l,l'] <= Tde R^2 = T X^theta.

When a prime of l or l' also divides d or e, its congruence must be lifted; the displayed modulus includes this extra prime power. The existing weighted digital remainder theorem allows these nonsquarefree moduli. Grouping all leaves and divisor pairs by u=de[l,l'] costs only tau(u)^O(1): there are at most four marked primes, and their increasing order fixes the permutation. Thus the total digital remainder is still stretched-exponentially small, before the harmless polynomial number of column choices.

Writing S for the two-form singular correction, the sieve denominator is

    (log R)^2/(2 G^2 S) * (1+O(polylog(L)/L)).

One verification sets a(r)=mu^2(r) product_(p|r) nu(p)/(p-nu(p)) and h=a*(mu/id)*(mu/id). At ordinary primes h(p)=O(p^-2); at excluded primes p<=Y, h(p)=-2/p; and at exceptional gap or tag primes h(p)=-1/p+O(p^-2). The higher local terms are O(p^-2) and O(p^-3). The absolute mass of h is O(G^2), and its fixed logarithmic moments are O(G^2 polylog(L)). For gap primes split at L^2 and use sum_(p|gap, p>Y) log p=O(L); the four tag primes contribute only power-small errors to each fixed moment. Convolution with tau(n)/n then proves the asserted relative error uniformly, because log R is bounded below by a fixed positive multiple of L.

The leaf upper main term is consequently

    8 G^2 S / [de L^2 (theta-log_X(de))^2].

Summing over leaves preserves additive o(1) after all column pairs: the total tag harmonic mass is O_eta(1), and the remaining margin is bounded below uniformly. The extra singular factors from the marked primes are 1+O_eta(X^-eta). Replacing the gap singular factor by one is valid after summing the column pairs, by the round13 full-prime order-tail estimate. The denominator weight is bounded by a constant depending on theta and i, so no near-boundary singularity invalidates that averaging.

## The finite integral upper bound

For each side-label word sigma of length l<=2i-2, with at most i-1 occurrences of either label, let D_sigma be the region

    eta<u1<...<ul,
    uj <= (theta-u1-...-u_(j-1))/2  for 1<=j<=l.

The region itself does not depend on the labels; the labels specify how the marked primes are allocated to the two values. The empty word contributes 1/theta^2. Ordinary PNT and partial summation yield the full-domain bound

    B_ii <= 8 G^2 |P|/L^2 * T_i(theta,eta) + o(1),

    T_i(theta,eta)
      = sum_sigma integral_(D_sigma)
          du1...dul / [u1...ul (theta-u1-...-ul)^2].

Here P is any deterministic selected set of ordered column pairs; for the full grid, |P|=J(J-1). Ignoring the gap-coprimality restriction when passing to the integral only increases the upper bound. Repeated prime labels have power-small harmonic weight. The fixed lower bound eta and the fixed remaining-margin bound make all integrands and the needed partial-summation errors uniform. The approximation error is smaller than every inverse power of L, so multiplying by G^2 preserves additive o(1).

No flaw was found in this full-domain upper bound. It is distinct from an invalid extension of the canonical harmonic envelope: its marked products always satisfy de<X^theta.

## The leading constants remain too large for calibration

To diagnose the constants, let eta decrease after the fixed-eta asymptotic, and put Z=log(1/eta), m=2i-2. For maximal-length leaves there are binom(m,i-1) side-label words. Near the origin all recursion constraints are inactive, and the denominator is theta^-2+O_theta(sum uj). The excluded boundary region has at least one variable bounded away from zero, so contributes O_theta(Z^(m-1)). Therefore

    T_i(theta,eta)
      = Z^(2i-2) / [theta^2 ((i-1)!)^2]
        + O_theta(Z^(2i-3)).

All shorter leaves have lower logarithmic degree. Meanwhile the calibrated flat constants satisfy

    kappa_i = kappa Z^(i-1)/(i-1)! + O(Z^(i-2)).

Let j0=lim J/L=.005/(40 log 10). The ratio of the adaptive upper constant to kappa_i^2 thus tends to

    8 (j0/kappa)^2/theta^2.

Even at theta approaching alpha/2 this is about 54.8, corresponding to a factor about 7.4 after taking square roots in the homogeneous budget. This eta-asymptotic is a constant diagnostic, not a change of eta with k. It shows that reducing eta cannot make this majorant approach the calibrated constants. The empty leaf alone also contributes 8j0^2/theta^2.

The majorant discards the remaining exact factor counts and, on many leaves, the condition that the marked list really consists of the initial prime factors. Keeping those restrictions could improve the constant, but their effect is not evaluated by the present Selberg calculation. Increasing theta to the available limiting level gives only a modest improvement. This establishes a genuine full-domain O(G^2) estimate without the required strict signed comparison.
