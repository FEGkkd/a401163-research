# Round 19 verification

The Ubuntu work was carried out in /home/ubuntu/math/a401163/round19. The preceding round's SHA256SUMS matched before continuing. The scripts in this directory reindex the archived round-two dictionary and check rational inequalities. No new finite search of trajectories or initial primes was run. The desk's open-title search returned batch #184059. When its API recovered, GitHub listed all three changed paths in that PR, all under reductions/, including reductions/oeis-a401163.R1.lean.

Run bash round19/reproduce.sh in the original Ubuntu tree. The final run exited zero. Five new auxiliary Lean declarations were kernel checked, covering the signed-margin implication, normalized mass implication, 19% arithmetic, sieve margin and elementary constants. Each uses only propext, Classical.choice, and Quot.sound. The dictionary extrema, squared occupancy counts, polygon maxima, genuine-prefix curvature margins and the twist bounds were checked with integers or rational arithmetic. The two density strips used respectively 187 and 117 polygons. Their largest upper exponents were −0.0252425653 and −0.0000148551. Checks of the analytic estimates and their quantifiers are written mathematical arguments and same-family independent review, not full Lean formalizations.

The original tools/oma.sh check oeis-a401163 returned 1, rejecting the unchanged unsolved proof skeleton for its original sorry. The true positive-mass bound, H3, and the official main remain open. There was no GitHub push or solution PR.

The initial named lease attempt returned queue_state_unavailable. A later --exact attempt obtained a live lease for A401163. Recorded platform notes:

- Plan 1066617.
- The previously unposted round-18 exact-fiber, spectrum and proper-divisor notes were accepted as 1066640, 1066643 and 1066644, respectively.
- The new 60%-bottom theorem and the calibrated signed-cancellation results were accepted as 1067149 and 1067152, respectively.

The official release used missing_lemma and returned exit 0 with {"ok":true}. No other problem was claimed. The preceding round's archived record is left as the historical statement of that round's status at the time.
