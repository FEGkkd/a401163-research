import Padding

open OMA.S_oeis_a401163
open A401163.RoundThree (repdigit)
open A401163.RoundFour

namespace A401163.RoundFive

private theorem append_one_step {x y : ℕ} (edge : Step x y) :
    Step (appendThrees x 1) (appendThrees y 1) := by
  have dig (n : ℕ) : toDigits (appendThrees n 1) = toDigits n ++ [3] := by
    rw [decimal_append]
    have hc := Alphabet.canonical [n,3]
    simpa [Alphabet.word, show toDigits 3 = [3] by decide] using hc
  obtain ⟨ss,hf,hl,⟨s,hs,hc⟩,rfl⟩ := edge
  refine ⟨ss ++ [[3]], ?_, ?_, ⟨s, List.mem_append_left _ hs, hc⟩, ?_⟩
  · simp [hf,dig]
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hl t h
    · have : t=[3] := by simpa using h
      subst t
      unfold LegalSeg
      decide +kernel
  · have h3 : image [3] = [3] := by decide +kernel
    simp [h3,appendThrees,val,Nat.ofDigits,Nat.add_comm]

theorem right_pad_step (r : ℕ) {x y : ℕ} (edge : Step x y) :
    Step (appendThrees x r) (appendThrees y r) := by
  induction r with
  | zero => exact edge
  | succ r ih => exact append_one_step ih

theorem right_pad_path (r : ℕ) {x y : ℕ} (e : Relation.TransGen Step x y) :
    Relation.TransGen Step (appendThrees x r) (appendThrees y r) := by
  induction e with
  | single h => exact Relation.TransGen.single (right_pad_step r h)
  | tail _ h ih => exact ih.tail (right_pad_step r h)

private theorem digits_rep (s : ℕ) : toDigits (repdigit s) = List.replicate s 3 := by
  simpa [prependThrees,repdigit,show toDigits 0 = [] by decide] using prepend_digits 0 s

theorem padded_local_path (l r s w : ℕ) (e : Relation.TransGen Step (repdigit s) w) :
    Relation.TransGen Step (repdigit (l+s+r)) (appendThrees (prependThrees w l) r) := by
  have left : prependThrees (repdigit s) l = repdigit (l+s) := by
    change val (List.replicate l 3 ++ toDigits (repdigit s)) = _
    rw [digits_rep]
    simp only [repdigit, List.replicate_add]
  have right : appendThrees (repdigit (l+s)) r = repdigit (l+s+r) := by
    rw [decimal_append, digits_rep]
    simp only [repdigit, List.replicate_add, List.append_assoc]
  have lifted := right_pad_path r (pad_path l e)
  rwa [left, right] at lifted

/-- The variable central integer need not be prime. Positive paths are preserved exactly. -/
theorem h3_of_padded_words (s : ℕ)
    (h : ∀ N : ℕ, ∃ w l r : ℕ, N ≤ l+r ∧ Relation.TransGen Step (repdigit s) w ∧
      (appendThrees (prependThrees w l) r).Prime) : OMA.R_oeis_a401163_R2.H3 := by
  intro N
  obtain ⟨w,l,r,hlen,hpath,hprime⟩ := h N
  exact ⟨l+s+r, _, by omega, hprime, padded_local_path l r s w hpath⟩

#print axioms right_pad_step
#print axioms padded_local_path
#print axioms h3_of_padded_words
end A401163.RoundFive
