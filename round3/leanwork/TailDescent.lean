import Mathlib

namespace A401163.RoundThree

/-- A nontrivial last factor of a short-coefficient number cannot keep its full tail. -/
theorem shorter_exception {m c t q : ℕ} (hm : 1 < m) (hc : c < m)
    (ht : 2 ≤ t) (hq : 1 < q) (h : c * m + 1 = t * q) :
    q % m ≠ 1 := by
  intro he
  have hmq : m ≤ q := by
    by_contra! hsmall
    rw [Nat.mod_eq_of_lt hsmall] at he
    omega
  have htc : t ≤ c := by
    by_contra! hbig
    have bound := Nat.mul_le_mul (show c + 1 ≤ t by omega) hmq
    rw [← h] at bound
    nlinarith
  have hx : (c * m + 1) % m = 1 := by simp [Nat.mod_eq_of_lt hm]
  rw [h, Nat.mul_mod, he, Nat.mul_one, Nat.mod_mod,
    Nat.mod_eq_of_lt (lt_of_le_of_lt htc hc)] at hx
  omega

#print axioms shorter_exception
end A401163.RoundThree
