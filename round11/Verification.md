# Verification in /home/ubuntu/math/a401163

On 2026-12-03 (Asia/Shanghai), bash round11/reproduce.sh returned 0 on the existing pinned Lean 4.33.1 installation. The module imports the prior Incidence module. Lean reported only propext, Classical.choice, Quot.sound on each of the following and the source check in the replay script passed:

    A401163.RoundEleven.divides_cofactor
    A401163.RoundEleven.signed_upper
    A401163.RoundEleven.prime_band_tests

These results verify the cofactor coprimality test, the finite signed-sandwich inequality and the divisor tests on a band of prime cofactors. The distributional estimates, positive tail bound and numerical-measure construction are paper arguments. Separate same-family reviews checked the marked-moment cofactor sieve and the balanced-semiprime construction, including exact raw/log matching and the limits of its scope. No bounded search on any starting integers or digit lengths was done.

The official tools/oma.sh check oeis-a401163 was run on the existing original target. Its exit code was 1 with the message "REJECTED: lint: forbidden: 'sorry'". The three new lemmas are auxiliary. The original definitions and dependencies were unchanged. The platform PR title search found #184059, already recorded in round ten; the per-file PR information could not be independently refreshed this round. No new solution or reduction PR was opened. This round records partial analytic results through the platform research notes.

The named lease for oeis-a401163 was obtained on Ubuntu. The platform acknowledged plan 1043854, rough cofactor transfer 1045087, high factor count bound 1045088, and the benchmark and balanced-semiprime obstruction 1045116. The command releasing only oeis-a401163 with missing_lemma returned exit code 0 and {"ok":true}. No other problem was claimed.
