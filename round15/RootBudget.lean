import FactorBudget

namespace A401163.RoundFifteen

/-- Real and imaginary parts of i^m, and (-1)^m, as integer functions. -/
def phaseRe (m : ℕ) : ℤ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0
def phaseIm (m : ℕ) : ℤ := if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0
def parity (m : ℕ) : ℤ := if m % 2 = 0 then 1 else -1

theorem root_type_projectors (m : ℕ) (h₁ : 1 ≤ m) (h₅ : m ≤ 5) :
    4 * (if m = 2 then (1:ℤ) else 0) = 1 + parity m - 2 * phaseRe m ∧
    4 * (if m = 3 then (1:ℤ) else 0) = 1 - parity m - 2 * phaseIm m ∧
    2 * (if m = 2 ∨ m = 3 then (1:ℤ) else 0) = 1 - phaseRe m - phaseIm m := by
  interval_cases m <;> decide

/-- Number of unordered nontrivial splits of a squarefree product of m primes, m ≥ 1. -/
def splitCount (m : ℕ) : ℕ := 2^(m-1)-1

theorem split_record_types (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hI : i ≤ 5) (hJ : j ≤ 5) :
    let K := splitCount i * splitCount j
    (K = 1 ↔ i = 2 ∧ j = 2) ∧
    (K = 9 ↔ i = 3 ∧ j = 3) ∧
    (K = 3 ↔ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧
    (Nat.Coprime K 35 ↔ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) := by
  interval_cases i <;> interval_cases j <;> decide

theorem root_pair_moment (a b h k : ℝ) :
    (a-h)*(b-k) = a*b-h*b-a*k+h*k := by ring

theorem quadratic_suffix_identity (a x t : ℤ) :
    (2*a*x+t)^2 = t^2 + 4*a*(x*(a*x+t)) := by ring

theorem squared_gap_shift (x y u v : ℤ) :
    ((u+v)-(x+y))*((u+v)+(x+y)) =
      4*(u*v-x*y) + ((v-u)-(y-x))*((v-u)+(y-x)) := by ring

theorem affine_factor_switch (A C x y u v : ℤ) :
    (A*u-C*x)*(A*v+C*x) =
      A^2*(u*v-x*y)+(A^2-C^2)*x^2-A*(C*(v-u)-A*(y-x))*x := by ring

theorem gap_exponent (α : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    -α/2 + ((m:ℝ)-2)/m * (1-α/2) = -(((m:ℝ)-1)*α-((m:ℝ)-2))/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  field_simp [ne_of_gt hp]
  ring

/-- Rational bounds for the signed Selberg amplitudes on the two witness families. -/
theorem witness_constants :
    (1:ℚ)-4*(1-(761/10000)/(19/100))^2
      +6*(1-(152/1000)/(1915/10000))^2
      +72*(1-(189/1000)/(1915/10000))^2 < -(16/100) ∧
    (98/100:ℚ) < 1-32*(1-(6368/100000)/(6515/100000))^2 ∧
    (2:ℚ)*(761/10000)+2*(113/1000)<379/1000 ∧
    (12655/100000:ℚ)+638/10000+64/1000+2*(6368/100000)<3823/10000 := by
  norm_num

#print axioms root_type_projectors
#print axioms split_record_types
#print axioms root_pair_moment
#print axioms quadratic_suffix_identity
#print axioms squared_gap_shift
#print axioms affine_factor_switch
#print axioms gap_exponent
#print axioms witness_constants

end A401163.RoundFifteen
