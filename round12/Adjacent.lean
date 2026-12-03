import Markers

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
open scoped BigOperators
namespace A401163.RoundTwelve

/-- Two distinct columns of the same decimal word have different marked factors
    whenever a common marked prime would be larger than the gap repdigit. -/
theorem distinct_band_factors {a d X w r s : ℕ} (hr : r.Prime)
    (h10 : ¬r ∣ 10) (hX : ¬r ∣ X) (hd : 0 < repdigit d)
    (large : repdigit d < r)
    (ha : r ∣ repdigit a * X + w) (hb : s ∣ repdigit (a+d)*X+w) :
    r ≠ s := by
  intro eq
  subst s
  have divides := A401163.RoundTen.marked_gap hr h10 hX ha hb
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hd divides)) large

/-- The square-sum bound used for arbitrary sparse relations on factor pairs. -/
theorem edge_square_bound {ι : Type*} (edges : Finset ι) (u v : ι → ℝ) :
    2 * (∑ e ∈ edges, u e * v e) ≤
      (∑ e ∈ edges, (u e)^2) + ∑ e ∈ edges, (v e)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  nlinarith only [sq_nonneg (u e-v e)]

/-- Erasing whole rows: the normalized Cauchy bound on lost first moment. -/
theorem discarded_rows {ι : Type*} (bad : Finset ι) (hits : ι → ℝ) :
    (∑ i ∈ bad, hits i)^2 ≤ (bad.card : ℝ) * ∑ i ∈ bad, (hits i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq bad (fun _ : ι => (1 : ℝ)) hits
  simpa using h

#print axioms distinct_band_factors
#print axioms edge_square_bound
#print axioms discarded_rows
end A401163.RoundTwelve
