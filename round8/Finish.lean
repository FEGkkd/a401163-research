import Optional

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
namespace A401163.RoundEight

private theorem digits_threes (n : ℕ) : toDigits (repdigit n) = List.replicate n 3 := by
  have eq : word (List.replicate n 3) = List.replicate n 3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]
  simpa only [repdigit, eq] using canonical (List.replicate n 3)

private theorem word_to_last (j t r : ℕ) :
    after (repdigit j) (List.replicate t 3 ++ [r]) = prependThrees r (j+t) := by
  have w (k : ℕ) : word (List.replicate k 3) = List.replicate k 3 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]
  simp only [after, prependThrees, word_append, word_cons, w, digits_threes,
    List.replicate_add, List.append_assoc, show word [] = [] by rfl, List.append_nil]

/-- If rebuilding the finite front used J threes, a sufficiently long gap hits the prime. -/
theorem finish_at_last {x J t b r : ℕ} (hr : Nat.Prime r)
    (reset : Relation.TransGen Step x (repdigit J))
    (start : 5 ≤ J+t) (gap : J+t+30 ≤ b) :
    Relation.TransGen Step (after x (List.replicate t 3 ++ [r])) (prependThrees r b) := by
  have ctx : ∀ p ∈ List.replicate t 3 ++ [r], Nat.Prime p := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · rw [List.eq_of_mem_replicate h]
      decide
    · simpa only [List.mem_singleton.mp h] using hr
  have path := freeze_path reset _ ctx
  rw [word_to_last] at path
  have grow := conductor_with_tail start gap [r] (by simpa using hr)
  have e (j : ℕ) : after (repdigit j) [r] = prependThrees r j := by
    simpa using word_to_last j 0 r
  rw [e, e] at grow
  exact path.trans grow

theorem whole_prime_of_last {x J t b r : ℕ} (hr : Nat.Prime r)
    (reset : Relation.TransGen Step x (repdigit J))
    (start : 5 ≤ J+t) (gap : J+t+30 ≤ b) (hQ : (prependThrees r b).Prime) :
    ∃ Q, Nat.Prime Q ∧ Relation.TransGen Step (after x (List.replicate t 3 ++ [r])) Q :=
  ⟨_, hQ, finish_at_last hr reset start gap⟩

#print axioms finish_at_last
#print axioms whole_prime_of_last
end A401163.RoundEight
