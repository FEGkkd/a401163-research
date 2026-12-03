# Seventh-round reproduction

Run reproduce.sh from /home/ubuntu/math/a401163 on the existing Ubuntu installation. It uses the pinned formal-conjectures mathlib, previously compiled imports in the problem directory and the original round2/edges8.bin parent table. The table itself and the toolchain are already in that workspace. Their content is not embedded in this archive.

dilation.py searches local rewrites from the single composite seed 333 through seven decimal digits, producing two local paths. Independently, Dilation.lean checks each edge with its contextual prefix and suffix against the original Step definition. carry.py computes the finite alphabet count by iterating over input letters and all incoming carries. inverse-count.py uses output letters, possible outgoing carries and division by three to independently reproduce all nine matrix entries and the gcd. The two programs read the same pre-existing, previously verified parent table. The original initial-prime range was not rescanned.

Prefix.lean proves a positive path for an arbitrary sequence of independent Boolean choices on the initial triples and for every fixed prime-token tail. Refactor.lean checks the Liouville identity, the ordered-factor relation for the whole-number moves and the gcd identity. The finite digital alphabet and its counting argument, the analytic sieve, cofactor distribution and boundary estimates are paper arguments with the indicated external results. The full general paired alphabet/prime-count argument is not encoded in Lean.

The target remains OMA.S_oeis_a401163.main. The official checker on its untouched open proof returns exit 1 with “REJECTED: lint: forbidden: 'sorry'”. The new Lean files have no proof placeholders. No complete proof or disproof was submitted.
