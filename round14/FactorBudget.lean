import Homogeneous

open scoped BigOperators
namespace A401163.RoundFourteen

theorem exposure_margin {theta tau u : ℝ} (hu : 2*u ≤ theta-tau) :
    theta-tau ≤ 2*(theta-(tau+u)) := by linarith

theorem iterated_margin (g : ℕ → ℝ) (n : ℕ)
    (h : ∀ j, j < n → g j ≤ 2 * g (j+1)) : g 0 ≤ (2:ℝ)^n * g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have step := h n (Nat.lt_succ_self n)
    calc
      g 0 ≤ (2:ℝ)^n * g n := prev
      _ ≤ (2:ℝ)^n * (2 * g (n+1)) :=
        mul_le_mul_of_nonneg_left step (by positivity)
      _ = (2:ℝ)^(n+1) * g (n+1) := by rw [pow_succ]; ring

theorem tag_diagonal {ι : Type*} (a : Finset ι) (x : ι → ℝ) (K : ℝ)
    (hn : ∀ i ∈ a, 0 ≤ x i) (hk : ∀ i ∈ a, x i ≤ K) :
    ∑ i ∈ a, (x i)^2 ≤ K * ∑ i ∈ a, x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith only [mul_nonneg (hn i hi) (sub_nonneg.mpr (hk i hi))]

/-- Cauchy on block totals, with bounded diagonal and discarded edges. -/
theorem block_pairs {ι : Type*} (a : Finset ι) (x : ι → ℝ)
    (avg diag edge : ℝ) (h : ∑ i ∈ a, x i = (a.card:ℝ)*avg) :
    (a.card:ℝ)*avg^2-diag-edge ≤ ∑ i ∈ a, (x i)^2-diag-edge := by
  have hs : 0 ≤ ∑ i ∈ a, (x i - avg)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (x i - avg))
  have eq : ∑ i ∈ a, (x i - avg)^2 =
      (∑ i ∈ a, (x i)^2) - (2*avg) * (∑ i ∈ a, x i) + (a.card:ℝ)*avg^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]
  rw [eq, h] at hs
  linarith only [hs]

#print axioms exposure_margin
#print axioms iterated_margin
#print axioms tag_diagonal
#print axioms block_pairs
end A401163.RoundFourteen
