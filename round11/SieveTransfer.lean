import Incidence
open scoped BigOperators
namespace A401163.RoundEleven

/-- A divisor supported away from the marked prime tests the cofactor directly. -/
theorem divides_cofactor {d p r : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    d ∣ p*r ↔ d ∣ r := by
  have hc : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  constructor
  · exact hc.symm.dvd_of_dvd_mul_left
  · intro h
    exact dvd_mul_of_dvd_right h p

/-- Transfer a nonnegative measure across a pointwise sieve sandwich. -/
theorem signed_upper {ι : Type*} (I : Finset ι) (A B f lo hi : ι → ℝ)
    (hA : ∀ i ∈ I, 0 ≤ A i) (hB : ∀ i ∈ I, 0 ≤ B i)
    (lower : ∀ i ∈ I, lo i ≤ f i) (upper : ∀ i ∈ I, f i ≤ hi i) :
    (∑ i ∈ I, (A i-B i)*f i) ≤
      (∑ i ∈ I, (A i-B i)*hi i) + ∑ i ∈ I, B i*(hi i-lo i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hiI
  nlinarith only [mul_nonneg (hA i hiI) (sub_nonneg.mpr (upper i hiI)),
    mul_nonneg (hB i hiI) (sub_nonneg.mpr (lower i hiI))]

/-- A mass on prime cofactors above the test level has the divisor tests of an atom at one. -/
theorem prime_band_tests (S : Finset ℕ) (weight : ℕ → ℝ) (D d : ℕ)
    (band : ∀ r ∈ S, r.Prime ∧ D < r) (hd : d ≤ D) :
    (∑ r ∈ S, if d ∣ r then weight r else 0) =
      if d = 1 then ∑ r ∈ S, weight r else 0 := by
  by_cases h : d = 1
  · simp [h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    apply if_neg
    intro divides
    obtain ⟨pr, gt⟩ := band r hr
    rcases (Nat.dvd_prime pr).mp divides with eq | eq
    · exact h eq
    · omega

#print axioms divides_cofactor
#print axioms signed_upper
#print axioms prime_band_tests
end A401163.RoundEleven
