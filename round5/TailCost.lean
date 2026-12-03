import Mathlib

namespace A401163.RoundFive

private theorem lt_of_one_mod {z m : ℕ} (hz : 1 < z) (hm : 1 < m)
    (h : z % m = 1) : m < z := by
  by_contra! hle
  rcases lt_or_eq_of_le hle with hs | rfl
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · simp at h

theorem square_lt_product {m t q : ℕ} (hm : 1 < m) (ht : 1 < t) (hq : 1 < q)
    (hf : q % m = 1) (hp : (t*q) % m = 1) : m*m < t*q := by
  rw [Nat.mul_mod, hf, Nat.mul_one, Nat.mod_mod] at hp
  have h1 := lt_of_one_mod ht hm hp
  have h2 := lt_of_one_mod hq hm hf
  exact Nat.mul_lt_mul_of_lt_of_le h1 h2.le (by omega)

theorem half_exponent {e k c t q : ℕ} (hc : c < 10000) (hk : k ≤ e)
    (ht : 1 < t) (hq : 1 < q) (heq : c*10^e+1=t*q)
    (hres : q % 10^k=1) : 2*k < e+4 := by
  by_cases hzero : k=0
  · omega
  have hm : 1 < 10^k := Nat.one_lt_pow (by omega) (by decide)
  have hd : 10^k ∣ c*10^e := dvd_mul_of_dvd_right (pow_dvd_pow 10 hk) c
  have hmod : (t*q) % 10^k = 1 := by
    rw [← heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hm]
  have hsq := square_lt_product hm ht hq hres hmod
  have hbound : t*q ≤ 10^(e+4) := by
    rw [← heq, pow_add]
    have hpow : 0 < (10:ℕ)^e := by positivity
    norm_num
    nlinarith [Nat.mul_le_mul_right (10^e) (show c+1 ≤ 10000 by omega)]
  by_contra! hbad
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 10) hbad
  rw [show 2*k=k+k by omega, pow_add (10 : ℕ) k k] at hlarge
  omega

#print axioms square_lt_product
#print axioms half_exponent

end A401163.RoundFive
