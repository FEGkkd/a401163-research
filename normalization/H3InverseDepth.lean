import H3InverseRepunit

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

/-- A composite pure-three chunk uses at least one extra output digit.
The distinguished factor three contributes one digit; the other factors
already require enough digits for the full repunit. -/
theorem composite_pure_chunk_cost (j : ℕ) (hj : 2 ≤ j) :
    j+1 ≤ (word (repdigit j).primeFactorsList).length := by
  have digits : toDigits (ones j) = List.replicate j 1 := by
    have h : ∀ n, word (List.replicate n 1) = List.replicate n 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,word_cons,show toDigits 1 = [1] by decide,ih]
    have e := Alphabet.canonical (List.replicate j 1)
    simpa only [h,ones] using e
  have u2 : 2 ≤ ones j := by
    have len := congrArg List.length digits
    rw [List.length_replicate] at len
    by_contra! l
    interval_cases e : ones j <;> norm_num [toDigits] at len <;> omega
  have ge := (Growth.seg (toDigits (ones j)) (Alphabet.legal u2)).1
  rw [image_eq_factor_word (Alphabet.legal u2)
    (fun d h => Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using h)),
    Alphabet.decode] at ge
  rw [digits,List.length_replicate] at ge
  have perm := Nat.perm_primeFactorsList_mul (a := 3) (b := ones j) (by decide) (by omega)
  rw [← repdigit_eq_three_ones, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)] at perm
  have equal := ((perm.map toDigits).flatten).length_eq
  change (word (repdigit j).primeFactorsList).length =
    (word ([3] ++ (ones j).primeFactorsList)).length at equal
  simp only [word_append, List.length_append, show (word [3]).length = 1 by decide] at equal
  omega

/-- Exact rational margins used in the three-step counting argument. -/
theorem three_step_margins :
    (5/9 : ℚ) + (5/9 : ℚ)^3/(1-5/9) = 305/324 ∧
    (305/324 : ℚ) < 1 ∧ (36/5 : ℚ)^9 < 10^8 := by norm_num

#print axioms composite_pure_chunk_cost

end A401163.Normalization
