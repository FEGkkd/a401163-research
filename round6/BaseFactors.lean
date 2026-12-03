import Mathlib

namespace A401163.RoundSix

/-- Phi_44, Phi_132, Phi_396(x)=Phi_132(x^3), and Phi_22. -/
def f44 (x : ℤ) : ℤ := x^20 - x^18 + x^16 - x^14 + x^12 - x^10 + x^8 - x^6 + x^4 - x^2 + 1
def f132 (x : ℤ) : ℤ := x^40 + x^38 - x^34 - x^32 + x^28 + x^26 - x^22 - x^20 - x^18 + x^14 + x^12 - x^8 - x^6 + x^2 + 1
def f22 (x : ℤ) : ℤ := x^10-x^9+x^8-x^7+x^6-x^5+x^4-x^3+x^2-x+1

theorem base18_stage (x : ℤ) :
    (x^18+1)*f44 x*f132 x*f132 (x^3) = x^198+1 := by
  unfold f44 f132
  ring

theorem base11_stage (x : ℤ) : (x+1)*f22 x = x^11+1 := by
  unfold f22
  ring

theorem stripped_eleven (t : ℤ) : 11 ∣ f22 (11*t-1) := by
  unfold f22
  ring_nf
  omega

#print axioms base18_stage
#print axioms base11_stage
#print axioms stripped_eleven
end A401163.RoundSix
