"""Generate kernel-checkable context-stable paths from the four selected certificates."""
import json
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
factors = run_path(str(here / 'cycle-cert.py'))['factors']
paths = json.loads((here / 'Cycle.json').read_text())
code = ['''import Absorption

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)
open A401163.RoundThree (Edge Path)
namespace A401163.RoundFive.Cycle
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private lemma factorImage {n : ℕ} {fs : List ℕ} (hn : ¬Nat.Prime n)
    (hprod : fs.prod = n) (hprime : ∀ p ∈ fs, Nat.Prime p)
    (hs : fs.Pairwise (· ≤ ·)) : image (toDigits n) = word fs := by
  have eq := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hprod hprime)
  simp only [image, Alphabet.decode, if_neg hn, ← eq, word]
''']
edges = {}
tokens = set()
for path in paths.values():
    for u, mask, v in path:
        word = str(u)
        start = 0
        cuts = []
        for i in range(len(word)):
            if mask & (1 << i):
                cuts.append(int(word[start:i+1]))
                start = i + 1
        edges[(u,v)] = cuts
        tokens.update(cuts)
for n in sorted(tokens):
    fs = factors(n)
    if len(fs) == 1:
        code.append(f'private lemma img{n} : image (toDigits {n}) = toDigits {n} := by\n'
                    f'  simp only [image, Alphabet.decode, if_pos (show Nat.Prime {n} by norm_num)]')
    else:
        choices = ' | '.join(['rfl'] * len(fs))
        code.append(f'private lemma nprime{n} : ¬Nat.Prime {n} := by norm_num\n'
                    f'private lemma img{n} : image (toDigits {n}) = word {fs} := by\n'
                    f'  apply factorImage nprime{n} (by decide +kernel) _ (by decide +kernel)\n'
                    f'  intro p hp\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n'
                    f'  rcases hp with {choices} <;> norm_num')
for (u,v), cuts in edges.items():
    w = next(n for n in cuts if len(factors(n)) > 1)
    ims = ', '.join(f'img{n}' for n in dict.fromkeys(cuts))
    code.append(f'private lemma edge{u}to{v} (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :\n'
                f'    Edge A B {u} {v} := by\n'
                f'  exact fragment (C := {cuts}) A B ctx (by decide +kernel)\n'
                f'    ⟨{w}, by decide, nprime{w}⟩ (by decide +kernel) (by\n'
                f'      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, {ims}] <;> decide +kernel)')
for target, path in paths.items():
    u,v = path[0][::2]
    term = f'(Relation.TransGen.single (show Step _ _ from edge{u}to{v} A B ctx))'
    for u,_,v in path[1:]:
        term = f'({term}.tail (edge{u}to{v} A B ctx))'
    code.append(f'theorem path{target} (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :\n'
                f'    Path A B {path[0][0]} {target} :=\n  {term}\n#print axioms path{target}')
code.append('end A401163.RoundFive.Cycle')
(here / 'CycleMacros.lean').write_text('\n\n'.join(code)+'\n', encoding='utf-8')
