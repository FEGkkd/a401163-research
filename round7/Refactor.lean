import Prefix
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open OMA.S_oeis_a401163 Alphabet ArithmeticFunction

namespace A401163.RoundSeven

theorem oppositeSigns (n : ℕ) : liouville n + liouville (3*n) = 0 := by
  rw [liouville_apply_mul, show liouville 3 = -1 by decide +kernel]
  ring

theorem factors_three_mul (n : ℕ) (hn : n ≠ 0)
    (rough : ∀ p ∈ n.primeFactorsList, 3 ≤ p) :
    (3*n).primeFactorsList = 3 :: n.primeFactorsList := by
  symm
  refine List.Perm.eq_of_pairwise' ?_ (Nat.primeFactorsList_sorted _).pairwise ?_
  · exact List.pairwise_cons.mpr ⟨rough, (Nat.primeFactorsList_sorted _).pairwise⟩
  · exact Nat.primeFactorsList_unique
      (by simp [Nat.prod_primeFactorsList hn])
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · decide
        · exact Nat.prime_of_mem_primeFactorsList h)

private theorem whole (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    Step n (val (word n.primeFactorsList)) := by
  refine ⟨[toDigits n], by simp, ?_, ?_, ?_⟩
  · simpa using Alphabet.legal hn
  · exact ⟨toDigits n, by simp, by simpa [Alphabet.decode] using hc⟩
  · simp [image, Alphabet.decode, hc, word]

theorem pairedWhole (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime)
    (rough : ∀ p ∈ n.primeFactorsList, 3 ≤ p) :
    Step n (val (word n.primeFactorsList)) ∧
    Step (3*n) (val (3 :: word n.primeFactorsList)) := by
  refine ⟨whole n hn hc, ?_⟩
  have hthree : ¬ (3*n).Prime := Nat.not_prime_mul (by decide) (by omega)
  have hh := whole (3*n) (by omega) hthree
  rw [factors_three_mul n (by omega) rough, word_cons] at hh
  exact hh

theorem commonFactor (m t : ℕ) (hm : m.Coprime 10) :
    Nat.gcd m (3*10^t+m) = Nat.gcd m 3 := by
  rw [Nat.gcd_add_self_right]
  exact Nat.Coprime.gcd_mul_right_cancel_right 3 (hm.symm.pow_left t)

#print axioms oppositeSigns
#print axioms pairedWhole
#print axioms commonFactor
end A401163.RoundSeven
