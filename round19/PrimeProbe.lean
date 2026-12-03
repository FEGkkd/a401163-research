import MatchedFiber

namespace A401163.RoundNineteen

/-- A calibrated shell has the opposite sign from the true prime mass. -/
theorem margin_of_shell (p S ε e : ℝ) (hp : 0 ≤ p)
    (herr : |S + p| ≤ e) (hs : ε ≤ |S|) : ε - e ≤ p := by
  have h : |S| ≤ |S + p| + p := by
    calc
      |S| = |(S+p) + (-p)| := by ring_nf
      _ ≤ |S+p| + |-p| := abs_add_le _ _
      _ = |S+p| + p := by rw [abs_neg,abs_of_nonneg hp]
  linarith

theorem deficit_of_mass (I K p ε e : ℝ) (hp : ε ≤ p)
    (h : |p - (I-K)| ≤ e) : K ≤ I - ε + e := by
  have ht := (abs_le.mp h).2
  linarith

theorem nineteen_percent (mean peak fraction : ℝ)
    (hl : 99/100 < mean) (hm : mean ≤ (2/100)*(1-fraction)+peak*fraction)
    (hpeak : peak ≤ 504/100) (hf : 0 ≤ fraction) :
    19/100 < fraction := by
  nlinarith [mul_le_mul_of_nonneg_right hpeak hf]

theorem middle_sieve_margin (l3 l4 : ℝ)
    (hl : 1098/1000 < l3) (hu : l4 < 1387/1000) :
    0 < l3/(1515/10000) - l4/(20/100) := by linarith

theorem radius_frame_constant :
    (4:ℚ)/(3*4^2)=1/12 ∧ (2:ℚ)/(398/1000) < 504/100 ∧
    (1515/10000:ℚ) < (398/1000)*(7659/10000)/2 := by norm_num

#print axioms margin_of_shell
#print axioms deficit_of_mass
#print axioms nineteen_percent
#print axioms middle_sieve_margin
#print axioms radius_frame_constant

end A401163.RoundNineteen
