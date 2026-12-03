import RootBudget

namespace A401163.RoundSixteen

/-- The two divisor ranges have opposite signs when the complete row is zero. -/
theorem cutoff_complements {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    (w : ι → ℤ) (u : ℕ) (hz : ∑ i ∈ s, w i = 0) :
    (∑ i ∈ s, if u < size i then w i else 0) =
      -(∑ i ∈ s, if size i ≤ u then w i else 0) := by
  have h : (∑ i ∈ s, if u < size i then w i else 0) +
      (∑ i ∈ s, if size i ≤ u then w i else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Eq.trans _ hz
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u < size i
    · simp [hi, Nat.not_le_of_gt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  linarith

/-- If every proper divisor is below the cutoff, only the whole cofactor contributes. -/
theorem top_cofactor (r u : ℕ) (w : ℕ → ℤ) (hr : r ∈ r.divisors)
    (hu : u < r) (hproper : ∀ d ∈ r.divisors, d ≠ r → d ≤ u) :
    (∑ d ∈ r.divisors, if u < d then w d else 0) = w r := by
  rw [Finset.sum_eq_single r]
  · simp [hu]
  · intro b hb hne
    simp [Nat.not_lt_of_ge (hproper b hb hne)]
  · simp [hr]

/-- Cancellation of the prime mass in the calibration of radical-crossing rows. -/
theorem gross_crossing (prime rough cross cost total : ℝ)
    (hv : total = prime - cost) (hs : total = -(rough-prime) + cross) :
    cross = rough-cost := by linarith

theorem positive_length_of_positive_average (S : Finset ℕ) (x : ℕ → ℝ)
    (t : ℝ) (h : (S.card : ℝ)*t < ∑ k ∈ S, x k) : ∃ k ∈ S, t < x k := by
  by_contra! hh
  have hle := Finset.sum_le_sum hh
  simp only [Finset.sum_const, nsmul_eq_mul] at hle
  linarith

/-- Strict rational comparison used in the two-mark sieve witness. -/
theorem witness_margin :
    ((2118/10000-85/1000)/(85/1000):ℚ)^4 >
      (175/1000)/(2118/10000-175/1000) := by norm_num

/-- Rational majorant for the five-factor integral using three terms of artanh. -/
theorem five_factor_constant :
    let poly := fun y : ℚ => 2 * (y + y^3/3 + y^5/5)
    let a : ℚ := 3/20
    let b : ℚ := 1/6
    (66/100 : ℚ)*(10/(15/100)) *
      ((23/38)*(poly a+2*a^7/(7*(1-a^2))) - (15/38)*poly b) < 2207/1000 := by
  norm_num

#print axioms cutoff_complements
/-- The smaller two-window majorant bounds the marked five-factor loss by 1.34. -/
theorem five_factor_marked_constant :
    let poly := fun y : ℚ => 2 * (y + y^3/3 + y^5/5)
    let err := fun y : ℚ => 2*y^7/(7*(1-y^2))
    (10/19 : ℚ)*(70*(poly (47/353)+err (47/353))
      -63*poly (1/13)-44*poly (7/95)) < 1339/1000 := by norm_num

/-- A signed tag on each of five factors may be shifted by its mean exponent. -/
theorem five_factor_majorant (x w : Fin 5 → ℝ) :
    (∑ i, w i) + 7*(1-∑ i, x i) ≤
      ∑ i, max 0 (w i + 7*((1:ℝ)/5-x i)) := by
  have h : (∑ i, (w i + 7*((1:ℝ)/5 - x i))) ≤
      ∑ i, max 0 (w i + 7*((1:ℝ)/5-x i)) :=
    Finset.sum_le_sum fun i _ => le_max_right _ _
  convert h using 1
  simp [Fin.sum_univ_succ]
  ring

#print axioms five_factor_marked_constant
#print axioms five_factor_majorant
#print axioms top_cofactor
#print axioms gross_crossing
#print axioms positive_length_of_positive_average
#print axioms witness_margin
#print axioms five_factor_constant

end A401163.RoundSixteen
