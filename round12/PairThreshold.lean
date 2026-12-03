import Adjacent

open scoped BigOperators
namespace A401163.RoundTwelve

/-- The second factorial moment bounds the falling factorial of the first moment.
The variables here are unnormalized finite totals. -/
theorem factorial_moment {ι : Type*} (rows : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ rows, b i)^2 - (rows.card : ℝ) * ∑ i ∈ rows, b i ≤
      (rows.card : ℝ) * ∑ i ∈ rows, b i * (b i - 1) := by
  have h := discarded_rows rows b
  have eq : (∑ i ∈ rows, b i * (b i - 1)) =
      (∑ i ∈ rows, (b i)^2) - ∑ i ∈ rows, b i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [eq]
  nlinarith

/-- c is the candidate mean, b the composite mean, and p the mean number of
unordered pairs of composite candidates. Then c-b is the prime mean. -/
theorem prime_mean_of_pair_bound {c b p target : ℝ}
    (hsize : 1 ≤ c-target)
    (hvariance : b*(b-1) ≤ 2*p)
    (hpairs : 2*p < (c-target)*(c-target-1)) : target < c-b := by
  by_contra! small
  have h₁ : 0 ≤ b-(c-target) := by linarith
  have h₂ : 0 ≤ b+(c-target)-1 := by linarith
  nlinarith only [mul_nonneg h₁ h₂, hvariance, hpairs]

#print axioms factorial_moment
#print axioms prime_mean_of_pair_bound
end A401163.RoundTwelve
