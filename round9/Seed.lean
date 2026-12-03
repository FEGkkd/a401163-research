import Optional
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree
open A401163.RoundTwo (fragment)
namespace A401163.RoundNine
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

private theorem e3337 (A B : List ℕ) (h : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 333 3337 :=
  fragment (C := [333]) A B h (by decide +kernel)
    ⟨333, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e4771 (A B : List ℕ) (h : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3337 4771 :=
  fragment (C := [3337]) A B h (by decide +kernel)
    ⟨3337, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e22771 (A B : List ℕ) (h : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 4771 22771 :=
  fragment (C := [4,7,71]) A B h (by decide +kernel)
    ⟨4, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e211771 (A B : List ℕ) (h : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 22771 211771 :=
  fragment (C := [22,7,71]) A B h (by decide +kernel)
    ⟨22, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e2331371 (A B : List ℕ) (h : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 211771 2331371 :=
  fragment (C := [2,117,71]) A B h (by decide +kernel)
    ⟨117, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem img331371 :
    image (toDigits 331371) = word [3,3,3,3,4091] := by
  have hprod : ([3,3,3,3,4091] : List ℕ).prod = 331371 := by decide +kernel
  have hpr : ∀ p ∈ ([3,3,3,3,4091] : List ℕ), Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have eq := List.Perm.eq_of_pairwise'
    (show ([3,3,3,3,4091] : List ℕ).Pairwise (· ≤ ·) by decide +kernel)
    (Nat.primeFactorsList_sorted 331371).pairwise (Nat.primeFactorsList_unique hprod hpr)
  simp only [image, decode, if_neg (show ¬Nat.Prime 331371 by norm_num), ← eq, word]

private theorem resetStart : Edge [2] [3] 331371 33334091 := by
  apply fragment (C := [331371]) _ _ (by decide +kernel) (by decide)
    ⟨331371, by decide, by norm_num⟩ (by decide +kernel)
  simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    img331371] using (show word [3,3,3,3,4091] = toDigits 33334091 by decide +kernel)

private theorem parseTail : Edge [2,3,3,3,3] [] 40913 22253313 := by
  exact fragment (C := [40,9,13]) _ _ (by decide +kernel) (by decide)
    ⟨40, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

/-- A pure four produces a leading 2 and a reusable run of exactly 44 threes. -/
theorem seed : Relation.TransGen Step (repdigit 4) (val (word (2 :: List.replicate 44 3))) := by
  have h0 := e3337 [] [3] (by decide +kernel)
  have h1 := e4771 [] [3] (by decide +kernel)
  have h2 := e22771 [] [3] (by decide +kernel)
  have h3 := e211771 [] [3] (by decide +kernel)
  have h4 := e2331371 [] [3] (by decide +kernel)
  have h5 := resetStart
  have h6 := parseTail
  have f0 := absorb2 [2,3] [2,2,5,3,3,13] (by decide +kernel)
  have f1 := absorb2 [2,3,3,3,3,3,3,3,3,3] [2,5,3,3,13] (by decide +kernel)
  have f2 := absorb2 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5,3,3,13] (by decide +kernel)
  have f3 := absorb5 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [3,3,13] (by decide +kernel)
  have f6 := absorb13 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [] (by decide +kernel)
  have chain := Relation.TransGen.single (show Step _ _ from h0)
  have chain := chain.tail (show Step _ _ from h1)
  have chain := chain.tail (show Step _ _ from h2)
  have chain := chain.tail (show Step _ _ from h3)
  have chain := chain.tail (show Step _ _ from h4)
  have chain := chain.tail (show Step _ _ from h5)
  have chain := chain.tail (show Step _ _ from h6)
  have chain := chain.trans f0
  have chain := chain.trans f1
  have chain := chain.trans f2
  have chain := chain.trans f3
  have chain := chain.trans f6
  exact chain

#print axioms seed
end A401163.RoundNine
