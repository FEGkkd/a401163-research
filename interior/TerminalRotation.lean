import H3InverseRepunit
import Mathlib.FieldTheory.Finite.Basic

open OMA.S_oeis_a401163 A401163.RoundThree Alphabet

namespace A401163.Interior

private def wheel : ℕ → ℕ
  | 0 => 1
  | n+1 => if Nat.Coprime 10 (n+1) then (n+1) * wheel n else wheel n

private theorem wheel_unit (b : ℕ) : Nat.Coprime 10 (wheel b) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [wheel]
    split_ifs with h
    · exact Nat.coprime_mul_iff_right.mpr ⟨h,ih⟩
    · exact ih

private theorem wheel_pos (b : ℕ) : 0 < wheel b := by
  induction b with
  | zero => decide
  | succ b ih => rw [wheel]; split_ifs <;> positivity

private theorem wheel_dvd {p b : ℕ} (hp : Nat.Coprime 10 p) (hle : p ≤ b) (hn : 0 < p) :
    p ∣ wheel b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [wheel]
    by_cases e : p = b+1
    · subst p
      rw [if_pos hp]
      exact dvd_mul_right _ _
    · have d := ih (by omega)
      split_ifs
      · exact dvd_mul_of_dvd_right d _
      · exact d

private theorem pow_ten_rep (a : ℕ) : 10^a = 3 * repdigit a + 1 := by
  induction a with
  | zero => rfl
  | succ n ih =>
    have r : repdigit (n+1) = repdigit n * 10 + 3 := by
      simp only [repdigit,List.replicate_add,Growth.appendVal,List.length_replicate,
        show val (List.replicate 1 3) = 3 from rfl,pow_one]
    rw [r,pow_succ,ih]
    ring

/-- A displayed terminal unit z can be made a factor of its padded word.
Every factor of the complementary integer exceeds the prescribed bound. -/
theorem arbitrarily_rough_rotation {z : ℕ} (hz : 2 ≤ z) (unit : Nat.Coprime 10 z)
    (B K : ℕ) : ∃ a m, K < a ∧
      repdigit a * 10^(toDigits z).length + z = z*m ∧
      ∀ p : ℕ, p.Prime → p ∣ m → B < p := by
  let D := 3 * (z * wheel B)
  have Dpos : 1 < D := by
    have := wheel_pos B
    dsimp [D]
    nlinarith
  have cop : Nat.Coprime 10 D :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide,Nat.coprime_mul_iff_right.mpr ⟨unit,wheel_unit B⟩⟩
  have ep : 0 < D.totient := Nat.totient_pos.mpr (by omega)
  let a := D.totient * (K+1)
  have ka : K < a := by
    dsimp [a]; nlinarith
  have eu : 10^D.totient ≡ 1 [MOD D] := by
    exact Nat.ModEq.pow_totient cop
  have ea : 10^a % D = 1 := by
    have e : 10^a ≡ 1 [MOD D] := by
      simpa [a,pow_mul] using eu.pow (K+1)
    change 10^a % D = 1 % D at e
    simpa only [Nat.mod_eq_of_lt Dpos] using e
  let c := 10^a/D
  have ed : repdigit a = z * wheel B * c := by
    have e := Nat.mod_add_div (10^a) D
    change 10^a % D + D*c = 10^a at e
    rw [ea,pow_ten_rep] at e
    dsimp only [D] at e
    nlinarith
  let v := wheel B * c * 10^(toDigits z).length
  refine ⟨a,v+1,ka,?_,?_⟩
  · rw [ed]
    dsimp only [v]
    ring
  · intro p pp dv
    by_contra! small
    have d : p ∣ v := by
      by_cases h : Nat.Coprime 10 p
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (wheel_dvd h small pp.pos) _) _
      · have pd : p ∣ 10 := by
          by_contra hnd
          exact h (pp.coprime_iff_not_dvd.mpr hnd).symm
        have dl : 0 < (toDigits z).length := by
          apply List.length_pos_iff.mpr
          intro hh
          have e := decode z
          rw [hh] at e
          change 0 = z at e
          omega
        exact dvd_mul_of_dvd_right (dvd_trans pd (dvd_pow_self 10 (by omega))) _
    have one : p ∣ 1 := by simpa using Nat.dvd_sub dv d
    exact pp.not_dvd_one one

/-- The entire padded number is one legal composite segment. Its sorted
output starts with the formerly terminal prime and every later token is rough. -/
theorem prime_rotation_step {q B : ℕ} (pq : q.Prime) (unit : Nat.Coprime 10 q)
    (bq : q ≤ B) (K : ℕ) :
    ∃ a m, K < a ∧ 1 < m ∧ repdigit a * 10^(toDigits q).length + q = q*m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → B < p) ∧
      Step (val (List.replicate a 3 ++ toDigits q)) (val (word (q :: m.primeFactorsList))) := by
  obtain ⟨a,m,ak,eq,rough⟩ := arbitrarily_rough_rotation pq.two_le unit B K
  have hi : 1 < (10:ℕ)^a := one_lt_pow' (by decide) (by omega)
  rw [pow_ten_rep] at hi
  have rpos : 0 < repdigit a := by omega
  have pos : 0 < repdigit a * 10^(toDigits q).length := by positivity
  have mlarge : 1 < m := by
    by_contra! small
    have mm := Nat.mul_le_mul_left q small
    simp only [Nat.mul_one] at mm
    omega
  have source : val (List.replicate a 3 ++ toDigits q) = q*m := by
    rw [Growth.appendVal,decode]
    exact eq
  have sorted : (q*m).primeFactorsList = q :: m.primeFactorsList := by
    symm
    refine List.Perm.eq_of_pairwise' ?_ (Nat.primeFactorsList_sorted _).pairwise ?_
    · exact List.pairwise_cons.mpr ⟨fun p hp =>
        le_trans bq (rough p (Nat.prime_of_mem_primeFactorsList hp)
          (Nat.dvd_of_mem_primeFactorsList hp)).le, (Nat.primeFactorsList_sorted _).pairwise⟩
    · exact Nat.primeFactorsList_unique
        (by simp [Nat.prod_primeFactorsList (by omega : m ≠ 0)])
        (fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ pq) Nat.prime_of_mem_primeFactorsList)
  have hc : ¬ (q*m).Prime := Nat.not_prime_mul (by have := pq.two_le; omega) (by omega)
  have hn : 2 ≤ q*m := by have := pq.two_le; nlinarith
  have step := A401163.Normalization.factorChunk [] [] (n := q*m) (by simp) hn hc
  refine ⟨a,m,ak,mlarge,eq,rough,?_⟩
  rw [source]
  simpa only [show word [] = [] from rfl, List.nil_append, List.append_nil,decode,sorted] using step

#print axioms arbitrarily_rough_rotation
#print axioms prime_rotation_step

end A401163.Interior
