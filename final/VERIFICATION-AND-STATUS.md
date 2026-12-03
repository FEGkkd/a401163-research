# Verification and submission status

The mathematical base is b413f77376fe08b67284a4723376b16bb69aace8. The platform checker used the open-math-agents client at 993325e50c682765c0c2ca08c920dfc8b4052065, formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474.

| File | Local official verdict |
| --- | --- |
| reductions/oeis-a401163.R2.lean | Accepted, original statement import |
| proofs/oeis-a401163.R2.H1.lean | Accepted in an isolated checkout with the exact local R2 prerequisite |
| proofs/oeis-a401163.R2.H2.lean | Accepted in an isolated checkout with the exact local R2 prerequisite |

The three passing check receipts are under official/checks. H1 and H2 contain their helpers and import only the R2 module. An R2 merge upstream is required before either proof is sent. The original main remains open through H3.

The base manifest verifies 915 entries. No object reachable from the specified base commit is missing. Full local object-store checks also report two unreadable objects outside the reachable base; this does not affect checkout of the archive. A credential-pattern and personal-email scan of tracked text and the 21 ZIP packages reported no matches. Public source author credit and the fork account handle are retained. Private live submission state, queues, and authentication material are excluded from the added files.

The independently accessible archive is published under the owner's public a401163-research repository. The original fork's research branch is separately tracked. See CLOSING-RECEIPTS.md for the outcome of the PR and branch operations.
