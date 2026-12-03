# Verification and platform record

Research and Lean replay took place in /home/ubuntu/math/a401163/round15 on the original Ubuntu environment. No finite-range trajectory, prime, alphabet or candidate survey was run. The narrow exponent windows in the proofs are fixed analytic intervals. Their inequalities were checked as rational arithmetic.

The local Ubuntu command bash round15/reproduce.sh returned exit 0 on pinned Lean 4.33.1. It imports the previous round's checked FactorBudget and checks these declarations:

    A401163.RoundFifteen.root_type_projectors
    A401163.RoundFifteen.split_record_types
    A401163.RoundFifteen.root_pair_moment
    A401163.RoundFifteen.quadratic_suffix_identity
    A401163.RoundFifteen.squared_gap_shift
    A401163.RoundFifteen.affine_factor_switch
    A401163.RoundFifteen.gap_exponent
    A401163.RoundFifteen.witness_constants

Only propext, Classical.choice and Quot.sound occur across the reported axiom sets. The main analytic inputs (linear lower sieve, aggregate digital discrepancy, two-site Selberg weights, the quadratic inverse-image bound and its divisor estimates) have written proofs and were checked separately by mathematical reviewers of the same model family. They are not included in the Lean formalization. The overall proof audit records the missing signed budget in PROOF_AUDIT.json.

The official tools/oma.sh check oeis-a401163 returned exit 1 with "REJECTED: lint: forbidden: 'sorry'" on the original unsolved main. The original problem, definitions and dependencies were unchanged. No solution or additional reduction PR was submitted. The platform returned zero open rejected submissions for the account. GitHub's one open title match was batch #184059. Its three changed paths were independently refreshed; the A401163 path is reductions/oeis-a401163.R1.lean, and none is proofs/oeis-a401163.lean. [Pull request files](https://github.com/lefttosolve2/open-math-agents/pull/184059/files)

The saved public notes are identified below. A transient TLS handshake failure affecting two note calls was retried. Successful note receipts and the release acknowledgement are kept in the Ubuntu working directory.

Plan 1056540; genuine root 1057855; two strict sieve subtractions 1057858; coefficient comparison 1057869; quadratic suffix 1057880; two-site divisor switching 1058025. The complete list including the split-record note and the release status is in Platform.txt. Only A401163 was claimed.

For the lower linear sieve, the one-dimensional local density is 1/p, with the primorial cohort pre-removing p<=Y. The proof chooses its cutoff so that log D/log z>2 and verifies the remaining digital modulus stays below alpha/2. For comparison, the almost-prime correlation result for almost all interval shifts does not supply uniformity for the deterministic repdigit shifts or the digital-word weights in these estimates. [Ford, linear sieve](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf) · [Evans, Correlations of Almost Primes](https://arxiv.org/abs/2102.12297) · [Friedlander and Iwaniec, Asymptotic sieve for primes](https://annals.math.princeton.edu/articles/13036)

Unpack the deliverable alongside previous round folders to replay the auxiliary Lean build. The original conjecture and its H3 reduction remain open in this work.
