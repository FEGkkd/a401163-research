import FactorGroups

open OMA.S_oeis_a401163 Alphabet A401163.Normalization

namespace A401163.Boundary

/-- Refactor the old final 101 together with the first four digits of the next cell.
Both displayed outer contexts may be arbitrary words of primes. -/
theorem cross101 (A B : List ℕ) (hp : ∀ p ∈ A ++ B, Nat.Prime p) :
    Step (val (word A ++ (toDigits 101 ++ [3,3,3,3]) ++ word B))
      (val (word A ++ word [79,101,127] ++ word B)) := by
  have primes : ∀ p ∈ [79,101,127], Nat.Prime p := by
    intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  have factors : (1013333 : ℕ).primeFactorsList = [79,101,127] :=
    (Nat.primeFactorsList_unique (by decide : [79,101,127].prod = 1013333) primes).symm.eq_of_sortedLE
      (Nat.primeFactorsList_sorted _) (by decide)
  have composite : ¬ Nat.Prime 1013333 := by
    intro h
    rw [Nat.primeFactorsList_prime h] at factors
    contradiction
  have h := factorChunk A B hp (n := 1013333) (by decide) composite
  rwa [factors, show toDigits 1013333 = toDigits 101 ++ [3,3,3,3] by decide] at h

#print axioms cross101

end A401163.Boundary
