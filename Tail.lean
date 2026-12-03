import Mathlib

namespace A401163

/-- The prefix product of the factorization cannot be small and nontrivial
when both the input and its last prime factor have sufficiently long 00...01 tails. -/
lemma incompatible_tails {x q C k l b : ℕ}
    (hx : x % 10^k = 1) (hq : q % 10^l = 1)
    (hxq : x = C*q) (hk : b ≤ k) (hl : b ≤ l)
    (hC : 2 ≤ C) (hsmall : C < 10^b) : False := by
  have hbase : 1 < 10^b := by omega
  have h1k : 1 < 10^k := lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide) hk)
  have h1l : 1 < 10^l := lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide) hl)
  have ex : Nat.ModEq (10^k) x 1 := by
    change x % 10^k = 1 % 10^k
    rwa [Nat.mod_eq_of_lt h1k]
  have eq : Nat.ModEq (10^l) q 1 := by
    change q % 10^l = 1 % 10^l
    rwa [Nat.mod_eq_of_lt h1l]
  have exb := ex.of_dvd (pow_dvd_pow 10 hk)
  have eqb := eq.of_dvd (pow_dvd_pow 10 hl)
  have ec : Nat.ModEq (10^b) x C := by simpa [hxq] using eqb.mul_left C
  have hb := ec.symm.trans exb
  change C % 10^b = 1 % 10^b at hb
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hbase] at hb
  omega

end A401163