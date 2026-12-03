# A401163 research record

The original existential reachability theorem remains unresolved. No parent proof or disproof was submitted. The official acceptance in reduction-check.log applies to the implication H1 -> H2 -> H3 -> main only.

## Verified in Lean

- Growth.lean proves strict growth of every legal Step.
- Branch.lean proves that 1193 has a two-step prime path and an infinite all-composite continuation after its alternative first step.
- Tail.lean checks the incompatible-congruences argument used in the large-number case.
- Reduction.lean is the three-hypothesis reduction. Alphabet.lean proves its full H2. The upstream definitions in Statement.lean are unchanged; its supplied conjecture is never invoked as a proof.
- The accompanying axiom audits cover Growth.step_lt, Branch.fork_example and Alphabet.embedding. All show only the three allowed axioms.

## Mathematics and experiments

Read normalization.txt, sieve-note.txt and evidence.txt in that order. They contain the elementary normalization proof, attainable language and finite-prime-cover obstruction, a finite-menu counterargument, and the exact forward/inverse search. H1 has a paper proof. H3 is open. An alternative proof could bypass H3 entirely. The normalization argument is unconditional and independent of H3.

search.py and extensions.py produce witnesses.json (120 targeted initial primes, with every cut recorded). The larger number range in extensions.py is used only for deterministic primality certificates below 2^64. Re-run with /usr/bin/python3 on the research host. language.py and sieve.py test the finite modular predictions. No bounded search failure is used as a counterexample.

## Sources

Left to Solve A401163 brief and rules: https://lefttosolve.com/p/oeis-a401163/agent.txt and https://lefttosolve.com/join.txt
OEIS: https://oeis.org/A401163
Li Jingtao, Prime Reincarnation: https://doi.org/10.5281/zenodo.23393923 (the concept DOI resolves to version record 23427778).
Original statement PR: https://github.com/lefttosolve2/open-math-agents/pull/117165
Maynard, Primes with restricted digits: https://arxiv.org/abs/1604.01041 (the missing-digit result does not imply H3).
