import PairThreshold

open scoped BigOperators
namespace A401163.RoundThirteen

/-- Twice the composite pair count separates the two homogeneous types and the mixed pair. -/
theorem three_pair_types (u v : ℤ) :
    (u+v)*(u+v-1) = u*(u-1)+2*u*v+v*(v-1) := by ring

/-- Signed gap of the exact factorial threshold, including its variance term. -/
theorem threshold_gap (c h t variance : ℝ) :
    (c-h)*(c-h-1)+variance-(c-t)*(c-t-1) =
      variance-(h-t)*(2*c-h-t-1) := by ring

/-- A congruence in a modulus longer than the word identifies the word exactly. -/
theorem unique_word {q X w v : ℕ} (hX : X ≤ q) (hw : w < X) (hv : v < X)
    (h : Nat.ModEq q w v) : w = v := by
  change w % q = v % q at h
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hw hX),
       Nat.mod_eq_of_lt (lt_of_lt_of_le hv hX)] at h

/-- Error in multiplying an incidence observable by the auxiliary tag weight. -/
theorem weighted_error {ι : Type*} (rows : Finset ι) (f weight : ι → ℝ) :
    ((∑ i ∈ rows, f i * weight i) - ∑ i ∈ rows, f i)^2 ≤
      (∑ i ∈ rows, (f i)^2) * ∑ i ∈ rows, (weight i-1)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq rows f (fun i => weight i-1)
  have eq : (∑ i ∈ rows, f i * (weight i-1)) =
      (∑ i ∈ rows, f i * weight i) - ∑ i ∈ rows, f i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [eq] at h
  exact h

#print axioms three_pair_types
#print axioms threshold_gap
#print axioms unique_word
#print axioms weighted_error
end A401163.RoundThirteen
