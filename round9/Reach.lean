import Aligned
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour A401163.RoundEight
namespace A401163.RoundNine

private theorem wr3 (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

private theorem dr3 (n : ℕ) : toDigits (repdigit n) = List.replicate n 3 := by
  simpa only [repdigit, wr3] using canonical (List.replicate n 3)

theorem extend_seed (t : ℕ) : Relation.TransGen Step (repdigit (4+t))
    (val (word (2 :: List.replicate (44+t) 3))) := by
  have h := freeze_path seed (List.replicate t 3) (by
    intro p hp
    rw [List.eq_of_mem_replicate hp]
    decide)
  have A : after (repdigit 4) (List.replicate t 3) = repdigit (4+t) := by
    rw [after, dr3, wr3, repdigit, List.replicate_add]
  have C : after (val (word (2 :: List.replicate 44 3))) (List.replicate t 3) =
      val (word (2 :: List.replicate (44+t) 3)) := by
    rw [after, canonical]
    simp only [word_cons, wr3, List.replicate_add, word_append, List.append_assoc]
  rwa [A, C] at h

theorem leading_two {s a : ℕ} (hs : 5 ≤ s) (ha : s+70 ≤ a) :
    Relation.TransGen Step (repdigit s) (val (word (2 :: List.replicate a 3))) := by
  obtain ⟨t, ht⟩ : ∃ t, a = 44+t := ⟨a-44, by omega⟩
  subst a
  exact (conductor hs (by omega : s+30 ≤ 4+t)).trans (extend_seed t)

#print axioms extend_seed
#print axioms leading_two
end A401163.RoundNine
