import LongPairs

open scoped BigOperators
namespace A401163.RoundThirteen

/-- Positive cross multiplication eliminates the mixed term using the exact
type-imbalance square. The identity itself needs no sign hypotheses. -/
theorem homogeneous_identity (u v x y : ℝ) :
    (u*v+u^2)*x*(x-1)+(u*v+v^2)*y*(y-1)+u^2*x+v^2*y
        - u*v*(x+y)*(x+y-1) = (u*x-v*y)^2 := by ring

/-- Summed all-type ordered pair budget on a common row space. -/
theorem homogeneous_upper {ι : Type*} (rows : Finset ι) (u v : ℝ) (x y : ι → ℝ) :
    (∑ i ∈ rows, u*v*(x i+y i)*(x i+y i-1)) ≤
      ∑ i ∈ rows, ((u*v+u^2)*x i*(x i-1)+(u*v+v^2)*y i*(y i-1)+u^2*x i+v^2*y i) := by
  apply Finset.sum_le_sum
  intro i hi
  nlinarith only [homogeneous_identity u v (x i) (y i), sq_nonneg (u*x i-v*y i)]

#print axioms homogeneous_identity
#print axioms homogeneous_upper
end A401163.RoundThirteen
