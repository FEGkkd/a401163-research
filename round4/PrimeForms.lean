import OMAStatements.S_oeis_a401163

namespace A401163.RoundFour

open OMA.S_oeis_a401163

/-- Appending the decimal digit 3 repeatedly, also interpreted over a residue field. -/
def appendThrees {A : Type*} [Semiring A] (x : A) : ℕ → A
  | 0 => x
  | n + 1 => 10 * appendThrees x n + 3

theorem decimal_append (x n : ℕ) :
    appendThrees x n = val (toDigits x ++ List.replicate n 3) := by
  induction n with
  | zero => simp [appendThrees, val, toDigits, Nat.ofDigits_digits]
  | succ n ih =>
    have hs (w : List ℕ) : val (w ++ [3]) = 10 * val w + 3 := by
      simp [val, Nat.ofDigits, Nat.add_comm]
    rw [show List.replicate (n + 1) (3 : ℕ) =
      List.replicate n 3 ++ [3] by simp [List.replicate_add], ← List.append_assoc, hs]
    simp only [appendThrees, ih]

theorem nested {A : Type*} [Semiring A] (x : A) (a b : ℕ) :
    appendThrees (appendThrees x a) b = appendThrees x (a + b) := by
  induction b with
  | zero => simp [appendThrees]
  | succ b ih =>
    rw [Nat.add_succ]
    change 10 * appendThrees (appendThrees x a) b + 3 = 10 * appendThrees x (a+b) + 3
    rw [ih]

theorem scale {A : Type*} [CommSemiring A] (x : A) (b : ℕ) :
    3 * appendThrees x b + 1 = 10 ^ b * (3 * x + 1) := by
  induction b with
  | zero => simp [appendThrees]
  | succ b ih =>
    calc
      3 * appendThrees x (b + 1) + 1 = 10 * (3 * appendThrees x b + 1) := by
        simp only [appendThrees]; ring
      _ = 10 ^ (b + 1) * (3 * x + 1) := by rw [ih, pow_succ]; ring

private theorem fixed_iter {A : Type*} [Semiring A] (x : A) (hx : 10*x+3=x) (b : ℕ) :
    appendThrees x b = x := by
  induction b with
  | zero => rfl
  | succ b ih => simpa only [appendThrees, ih] using hx

/-- A single residue avoids zero for every tail length, including the empty tail. -/
theorem locally_admissible (l : ℕ) [Fact l.Prime] :
    ∃ x : ZMod l, ∀ b : ℕ, appendThrees x b ≠ 0 := by
  by_cases h : (3 : ZMod l) = 0
  · have h10 : (10 : ZMod l) = 1 := by
      calc
        (10 : ZMod l) = 3 * 3 + 1 := by norm_num
        _ = 1 := by rw [h]; ring
    have hf : (10 : ZMod l) * 1 + 3 = 1 := by rw [h10, h]; ring
    refine ⟨1, fun b => ?_⟩
    rw [fixed_iter _ hf b]
    exact one_ne_zero
  · let x : ZMod l := -(3 : ZMod l)⁻¹
    have h3x : 3*x = -1 := by simp [x, h]
    have hf : 10*x+3=x := by linear_combination 3 * h3x
    have hn : x ≠ 0 := by simp [x, h]
    refine ⟨x, fun b => ?_⟩
    rw [fixed_iter _ hf b]
    exact hn

#print axioms decimal_append
#print axioms nested
#print axioms scale
#print axioms locally_admissible

end A401163.RoundFour
