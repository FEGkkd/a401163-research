import CubicBudget

namespace A401163.RoundEighteen

/-- An upper bound in each exact suffix and a lower bound for the mean. -/
theorem positive_suffix_fraction (p mean : ℝ)
    (hl : 98 / 100 < mean)
    (hu : mean ≤ (4 / 100) * (1 - p) + (46 / 10) * p) : 1 / 5 < p := by
  linarith

theorem many_top_choices (p mean : ℝ)
    (hl : 1 / 5 < mean) (hu : mean ≤ (1 / 10) * (1 - p) + p) :
    1 / 9 < p := by linarith

/-- The sign uses the number of factors with multiplicity. -/
theorem eight_factor_weight (j : ℕ) (x : Fin j → ℝ) (y : ℝ)
    (hy : 0 ≤ y) (hj : 8 ≤ j) (hden : 0 < 8*y-∑ i, x i) :
    1 - (∑ i, max 0 (y-x i))/(8*y-∑ i, x i) ≤ 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin j) _ => le_max_right (0:ℝ) (y-x i))
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hprod := mul_le_mul_of_nonneg_right hj' hy
  have hratio : (1:ℝ) ≤ (∑ i, max 0 (y-x i))/(8*y-∑ i, x i) := by
    apply (le_div_iff₀ hden).2
    linarith
  linarith

theorem tagged_integrand (x : ℝ) (hx : 0 < x) (ht : x < 166/1000) :
    (16/100-x)/(x*(166/1000-x)) ≤ 1/x := by
  have hd : 0 < (166:ℝ)/1000-x := by linarith
  apply (div_le_div_iff₀ (mul_pos hx hd) hx).2
  nlinarith

theorem sieve_margin (l3 l4 : ℝ) (h3 : 1 < l3) (h4 : l4 < 3/2) :
    0 < l3/(166/1000) - l4/(28/100) := by linarith

theorem exponent_margins :
    (166/1000 : ℚ) < (438/1000)*(7659/10000)/2 ∧
    (2:ℚ)*(16/100) < 438/1000 ∧
    (2:ℚ)/(438/1000) < 46/10 ∧
    (2:ℚ)*(8/10000) - (2/1000)*(77/100) ≥ 6/100000 := by norm_num

#print axioms positive_suffix_fraction
#print axioms many_top_choices
#print axioms eight_factor_weight
#print axioms tagged_integrand
#print axioms sieve_margin
#print axioms exponent_margins

end A401163.RoundEighteen
