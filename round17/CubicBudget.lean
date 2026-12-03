import CutoffBudget

namespace A401163.RoundSeventeen

/-- Twice the real part of the cubic phase after rotation by one power. -/
def phase2 (j : ℕ) : ℤ := if j % 3 = 1 then 2 else -1

theorem phase_projector (j : ℕ) :
    1 + phase2 j = 3 * (if j % 3 = 1 then 1 else 0 : ℤ) := by
  by_cases h : j % 3 = 1 <;> simp [phase2, h]

theorem majorant_nonpositive {j : ℕ} (x : Fin j → ℝ) (y : ℝ)
    (hy : 0 ≤ y) (hj : 4 ≤ j) (hden : 0 < 4*y-∑ i, x i) :
    1 - (∑ i, max 0 (y-x i))/(4*y-∑ i, x i) ≤ 0 := by
  have ht : (∑ i, (y-x i)) ≤ ∑ i, max 0 (y-x i) :=
    Finset.sum_le_sum fun i _ => le_max_right _ _
  rw [Finset.sum_sub_distrib] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have h := mul_le_mul_of_nonneg_right hj' hy
  have hone : (1:ℝ) ≤ (∑ i, max 0 (y-x i))/(4*y-∑ i, x i) := by
    apply (le_div_iff₀ hden).2
    linarith
  linarith

theorem row_minorant (j : ℕ) (g : ℝ) (hj : 1 ≤ j)
    (hprime : j = 1 → g = 1) (hmany : 4 ≤ j → g ≤ 0) :
    g * (1+(phase2 j:ℝ)) ≤ 3*(if j = 1 then 1 else 0 : ℝ) := by
  by_cases hp : j = 1
  · subst j
    norm_num [phase2, hprime rfl]
  · by_cases hc : j % 3 = 1
    · have hs : 4 ≤ j := by omega
      simp [phase2, hc, hp]
      linarith [hmany hs]
    · simp [phase2, hc, hp]

theorem perturbed_row (j : ℕ) (g : ℝ) :
    g * (if j=1 then (-1:ℝ) else (phase2 j:ℝ)) =
    -g + 3*(if j ≠ 1 ∧ j % 3 = 1 then g else 0) := by
  by_cases h : j = 1 <;> by_cases h' : j % 3 = 1 <;> simp [phase2,h,h']
  ring

private def logPoly (t : ℚ) : ℚ :=
  2*(t+t^3/3+t^5/5+t^7/7+t^9/9)
private def logError (t : ℚ) : ℚ := 2*t^11/(11*(1-t^2))

theorem lower_sieve_constant :
    (5500*logPoly (1/5)-2500*(logPoly (1/3)+logError (1/3))+
     4500*logPoly (1/37)-250*(logPoly (7/121)+logError (7/121)))/209 >
      (3404/1000:ℚ) := by norm_num [logPoly,logError]

theorem mean_margin (g j p : ℝ) (h : g+2*j ≤ 3*p)
    (hg : 3404/1000 ≤ g) (hj : -(17/10) ≤ j) : 1/1000 < p := by linarith

theorem ten_factor_bound :
    (10:ℚ)*(2/100)^4/
      (120*6*24*(95/1000)^3*(38/100-3*(95/1000)-2/100)*(2/100-15/1000))
      *(216/100)/(44/100)< 15/10000 := by norm_num

theorem fiber_margin (untwisted projected full prime : ℝ)
    (hg : 3403/1000 ≤ untwisted) (hw : -(1108/1000) ≤ projected)
    (hloss : projected-full ≤ 590/1000) (hp : untwisted+2*full ≤ 3*prime) :
    2/1000 < prime := by linarith

/-- Apply with b equal to the square root of the exceptional proportion. -/
theorem sparse_exception (b t e : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : b^2 ≤ t*b+e^2) : b ≤ t+e := by
  by_contra! hb
  have hplus : 0 < b+e := by linarith
  have hprod := mul_pos (show 0 < b-t-e by linarith) hplus
  nlinarith [mul_nonneg ht he]

#print axioms phase_projector
#print axioms majorant_nonpositive
#print axioms row_minorant
#print axioms perturbed_row
#print axioms lower_sieve_constant
#print axioms mean_margin
#print axioms ten_factor_bound
#print axioms fiber_margin
#print axioms sparse_exception

end A401163.RoundSeventeen
