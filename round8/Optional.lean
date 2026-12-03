import Crossing
import Padding

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
namespace A401163.RoundEight

private theorem repWord (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

theorem optional_prefix {s g v : ℕ} (hs : 5 ≤ s) (hg : s+30 ≤ g)
    (path : Relation.TransGen Step (repdigit g) v) (j : ℕ) :
    Relation.TransGen Step (repdigit s) (prependThrees v j) := by
  have e := pad_path j path
  have dig : toDigits (repdigit g) = List.replicate g 3 := by
    simpa only [repWord, repdigit] using canonical (List.replicate g 3)
  have eqn : prependThrees (repdigit g) j = repdigit (j+g) := by
    change val (List.replicate j 3 ++ toDigits (repdigit g)) = _
    rw [dig]
    simp only [repdigit, List.replicate_add]
  rw [eqn] at e
  exact (conductor hs (by omega)).trans e

#print axioms optional_prefix
end A401163.RoundEight
