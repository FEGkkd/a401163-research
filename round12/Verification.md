# Ubuntu verification and research receipts

Work was performed in /home/ubuntu/math/a401163/round12 on 2026-12-03 (Asia/Shanghai). The existing round-nine certified rows, round-ten good lengths and round-eleven proper-excess transfer were used. There was no finite search through starting values, digit lengths or trajectories.

The replay "bash round12/reproduce.sh" exited 0 on the pinned Lean 4.33.1 environment on Ubuntu. Only propext, Classical.choice and Quot.sound were reported for each of the five declarations:

    A401163.RoundTwelve.distinct_band_factors
    A401163.RoundTwelve.edge_square_bound
    A401163.RoundTwelve.discarded_rows
    A401163.RoundTwelve.factorial_moment
    A401163.RoundTwelve.prime_mean_of_pair_bound

The source check in the replay passed. The new files import the earlier verified modules without changing definitions. The coprimality consequence, finite-sum inequalities and scalar pair threshold above are the kernel-checked part. The analytic sieve bounds and numerical comparisons are mathematical arguments, with same-family mathematical review of the fixed-tuple sieve, spacing estimates, sparse factor graph, and flat and certified-support redistributions. The profile error counts use nonsquarefree moduli Tuvd when exact valuations are tested. On actual W a comparison probability can put slightly greater than uniform mass on donor words. It cannot be substituted for unweighted counting in H3.

The official "tools/oma.sh check oeis-a401163" exited 1 on the pre-existing original main with "REJECTED: lint: forbidden: 'sorry'". No solution or reduction PR was opened. The open PR title search returned #184059 (the earlier R1 batch); its detailed file list could not be refreshed due to GitHub server errors. The platform reported no open rejected submissions for the account.

The platform confirmed plan 1047065 and research notes 1049732 (adjacent pairs and isolation), 1049737 (sparse factor relations), 1049860 (certified-support comparison), and 1049864 (many-spacing threshold). The named lease was released with missing_lemma, exit 0, response {"ok":true}. No other problem was claimed. For reproduction unpack the archive beside the earlier round directories in /home/ubuntu/math/a401163.
