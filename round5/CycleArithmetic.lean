import Mathlib

namespace A401163.RoundFive.Cycle

/-- Prefix another two blocks of radix B to a word with 2k+1 radix places. -/
def tiled (B w c : ℕ) : ℕ → ℕ
  | 0 => c
  | k+1 => w * B^(2*k+1) + tiled B w c k

theorem tile_identity (b c k : ℕ) :
    (b+2) * tiled (b+1) (c*b) c k = c*((b+1)^(2*k+1)+1) := by
  induction k with
  | zero => simp [tiled]; ring
  | succ k ih =>
    rw [tiled, Nat.mul_add, ih,
      show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    ring

/-- Phi_10(x) in a subtraction-free natural-number expression, x=b+1. -/
def fifthQuot (b : ℕ) : ℕ := 1+(b+1)*b*((b+1)^2+1)

theorem fifth_split (b : ℕ) :
    ((b+1)+1)*fifthQuot b = (b+1)^5+1 := by
  unfold fifthQuot
  ring

/-- The Euclidean remainder of the cyclotomic polynomial on division by x+1. -/
theorem fifth_remainder (x : ℤ) :
    (x^4-x^3+x^2-x+1)-5 = (x+1)*(x^3-2*x^2+3*x-4) := by ring

/-- If 5 divides x=b+1, the new cyclotomic factor is coprime to x+1. -/
theorem fifth_coprime (b : ℕ) (h : 5 ∣ b+1) : Nat.Coprime (b+2) (fifthQuot b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd (b+2) (fifthQuot b)
  change g = 1
  have h₁ : g ∣ b+2 := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ fifthQuot b := Nat.gcd_dvd_right _ _
  have hz₁ : (g : ℤ) ∣ (b : ℤ)+2 := by exact_mod_cast h₁
  have hz₂ : (g : ℤ) ∣ 1+((b : ℤ)+1)*b*(((b : ℤ)+1)^2+1) := by
    unfold fifthQuot at h₂
    exact_mod_cast h₂
  have hd : (g : ℤ) ∣ 5 := by
    have haux : (g : ℤ) ∣ ((b : ℤ)+2)*
        (((b : ℤ)+1)^3-2*((b : ℤ)+1)^2+3*((b : ℤ)+1)-4) :=
      dvd_mul_of_dvd_left hz₁ _
    have hneg := dvd_sub hz₂ haux
    have heq : 1+((b : ℤ)+1)*b*(((b : ℤ)+1)^2+1) -
        ((b : ℤ)+2)*(((b : ℤ)+1)^3-2*((b : ℤ)+1)^2+3*((b : ℤ)+1)-4) = 5 := by ring
    rw [heq] at hneg
    exact hneg
  have h₅ : g ∣ 5 := by exact_mod_cast hd
  have cases := (Nat.dvd_prime (show Nat.Prime 5 by decide)).mp h₅
  rcases cases with yes | no
  · exact yes
  · rw [no] at h₁
    omega

#print axioms tile_identity
#print axioms fifth_split
#print axioms fifth_coprime
end A401163.RoundFive.Cycle
