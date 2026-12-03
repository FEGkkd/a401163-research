# Proof and verification ledger

| Claim | Evidence | Scope |
|---|---|---|
| Each of four crossing blocks is active and has the stated digits | cross_decimal and crossing_step, Lean kernel | Arbitrary legal U, unit last digit and any suffix of prime tokens |
| A prime-token suffix stays unchanged through any positive path | freeze_path, Lean kernel | Starts and ends at the official Step relation |
| One optional 3, or any number, is available from the same pure source | optional_prefix, Lean kernel | s>=5 and s+30<=g; separate paths from the same source |
| Four leading threes digest the post-crossing word ending in 3 with a linear cost | Explicit atom algorithm and individual round-three absorption rules | Paper composition, J bounded independently of the next input prime |
| Prime heads merge on unbounded prime pairs | Round-four two-hit prefix theorem plus conductor; reviewed against its quantifiers | The input pair can be selected after fixing the current head, with no assertion about arbitrary next primes |
| A growing conductor finishes with the whole prime when the last-factor condition holds | finish_at_last and whole_prime_of_last, Lean kernel | Conditional on the finite reset, two length inequalities, and the stated prime endpoints |
| An arbitrary fixed finite list occurs on actual pure branches leaving a P3 cofactor | Fixed-modulus all-unit divisor estimate and Greaves; independent same-family proof review | Constants depend on the whole list. P3 refers to the cofactor only |
| Almost all composite ordinary P4 candidates have an active deep first cut | Bad-word count and low-digit completion; independent same-family review | Absolute exception count o(N/log X); no prime output bound |
| A positive example and a two-branch one-step obstruction | Trial division and complete literal cut enumeration for the indicated words, prime_bridge checked in Lean | Obstruction is local, without a forward invariant |
| H3 and original conjecture | No complete proof | Special last prime still unproved |

The independent review identified the terminal zero-run exception, the need for nonsquarefree divisor control at a fixed prescribed prime, and the difference between the finite local reset length and the larger eventual conductor target. The written arguments account for each item. Same-family paper review is provisional. The code was compiled on the pinned Ubuntu toolchain and the asymptotic number theory was not formalized.

Ubuntu reproduction: exit 0. Original official check: exit 1, REJECTED: lint: forbidden: 'sorry' in the unchanged target. Only propext, Classical.choice and Quot.sound appear in the printed dependencies of the new audited theorems. No complete solution PR was created. Platform plan receipt 1001017; result receipts 1003326, 1003329, 1003331, 1003548. Released with reason missing_lemma, exit 0 and {"ok":true}.
