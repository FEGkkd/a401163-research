import PrimeForms
import Absorption

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree
namespace A401163.RoundFour

private theorem word_threes (k : ℕ) :
    word (List.replicate k 3) = List.replicate k 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

/-- Seven more threes can be appended while the same whole prime prefix is kept. -/
theorem append_seven (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Relation.TransGen Step (appendThrees p n) (appendThrees p (n+7)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  let A := p :: List.replicate k (3 : ℕ)
  have ctx : ∀ x ∈ A ++ [], Nat.Prime x := by
    intro x hx
    have hx' : x = p ∨ x ∈ List.replicate k (3 : ℕ) := by simpa [A] using hx
    rcases hx' with rfl | ht
    · exact hp
    · rw [List.eq_of_mem_replicate ht]
      decide
  have start : Edge A [] 333 3337 := by factorEdge ctx with [333] witness 333
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb7 A [] ctx)
  change Relation.TransGen Step (val (word A ++ toDigits 333 ++ word []))
    (val (word A ++ toDigits 3333333333 ++ word [])) at path
  simpa only [decimal_append, A, word_cons, word_threes,
    show word [] = [] from rfl, List.append_nil,
    show toDigits 333 = List.replicate 3 3 by decide +kernel,
    show toDigits 3333333333 = List.replicate 10 3 by decide +kernel,
    Nat.add_assoc, show 3+7 = 10 by decide, List.replicate_add, List.append_assoc] using path

/-- Every positive multiple of seven gives a positive-length path in the original relation. -/
theorem append_sevens (p n t : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Relation.TransGen Step (appendThrees p n) (appendThrees p (n+7*(t+1))) := by
  induction t with
  | zero => simpa using append_seven p n hp hn
  | succ t ih =>
    rw [show n+7*(t+1+1) = (n+7*(t+1))+7 by omega]
    exact ih.trans (append_seven p _ hp (by omega))

/-- Decimal threes to the left of a frozen prime token. -/
def prependThrees (p n : ℕ) := val (List.replicate n 3 ++ toDigits p)

theorem prepend_seven (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Relation.TransGen Step (prependThrees p n) (prependThrees p (n+7)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have ctx : ∀ x ∈ A ++ [p], Nat.Prime x := by
    intro x hx
    rcases List.mem_append.mp hx with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      decide
    · simpa only [List.mem_singleton.mp ht] using hp
  have start : Edge A [p] 333 3337 := by factorEdge ctx with [333] witness 333
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb7 A [p] ctx)
  change Relation.TransGen Step (val (word A ++ toDigits 333 ++ word [p]))
    (val (word A ++ toDigits 3333333333 ++ word [p])) at path
  simpa only [prependThrees, A, word_cons, word_threes,
    show word [] = [] from rfl, List.append_nil,
    show toDigits 333 = List.replicate 3 3 by decide +kernel,
    show toDigits 3333333333 = List.replicate 10 3 by decide +kernel,
    Nat.add_assoc, show 3+7 = 10 by decide, List.replicate_add, List.append_assoc] using path

theorem prepend_sevens (p n t : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Relation.TransGen Step (prependThrees p n) (prependThrees p (n+7*(t+1))) := by
  induction t with
  | zero => simpa using prepend_seven p n hp hn
  | succ t ih =>
    rw [show n+7*(t+1+1) = (n+7*(t+1))+7 by omega]
    exact ih.trans (prepend_seven p _ hp (by omega))

#print axioms prepend_seven
#print axioms prepend_sevens

#print axioms append_seven
#print axioms append_sevens

end A401163.RoundFour
