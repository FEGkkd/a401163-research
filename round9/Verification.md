# Verification on Ubuntu, 2026-12-03 (Asia/Shanghai)

In /home/ubuntu/math/a401163, bash round9/reproduce.sh exited 0. It compiled Seed, Aligned, Reach and Deficit in order using the pinned Lean 4.33.1 toolchain and existing Mathlib/project dependencies. The nine printed declarations listed below reported exactly propext, Classical.choice and Quot.sound. No forbidden placeholder, extra axiom, native_decide or unsafe declaration was found in the four new sources.

    A401163.RoundNine.seed
    A401163.RoundNine.seven_columns
    A401163.RoundNine.largest_pair
    A401163.RoundNine.close_two
    A401163.RoundNine.h3_of_seven_columns
    A401163.RoundNine.extend_seed
    A401163.RoundNine.leading_two
    A401163.RoundNine.failure_cutoff
    A401163.RoundNine.failure_row

The pinned original statement, definitions and dependencies were not edited. The official tools/oma.sh check oeis-a401163 on that target exited 1 with the message "REJECTED: lint: forbidden: 'sorry'" from the existing unfilled original proof. No solution PR was filed. The local R2.H3 imported in Aligned and Deficit retains its original quantification over all lower bounds N and a positive Step path.

The original certification of the D alphabet underlies the statement for every digit word. No old finite initial-prime survey was replayed. The new finite computation comprised a targeted search from the single composite local cursor 333. Every edge used in the resulting seed was then proved by the Lean kernel. The analytic theorems are paper proofs. Independent mathematical review checked the common residue progression including 49, the two decimal primes, the divisor weights, the growing sieve dimension bound, and the order of removing small factors and repeated factors. In the strengthened result the polynomial roughness cutoff must precede square removal.

The PR search found open #184059 touching the R1 reduction for this problem among three files, without a proof of A401163. The session's pending-rejections query for FEGkkd returned zero. A later request for the current upstream R2 file returned HTTP 429, and a bounded git fetch timed out. This round has no confirmed change to the upstream status of R2. All new work went to the problem's research notes.
