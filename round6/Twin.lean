import Absorption

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)
open A401163.RoundThree (Edge Path)
namespace A401163.RoundSix
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

private theorem e7117 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 777 7117 := by
  exact fragment (C := [77,7]) A B ctx (by decide +kernel)
    ⟨77, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e11647 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 7117 11647 := by
  exact fragment (C := [7117]) A B ctx (by decide +kernel)
    ⟨7117, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e19613 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 11647 19613 := by
  exact fragment (C := [11647]) A B ctx (by decide +kernel)
    ⟨11647, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e37533 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 19613 37533 := by
  exact fragment (C := [1961,3]) A B ctx (by decide +kernel)
    ⟨1961, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e312511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 37533 312511 := by
  exact fragment (C := [37533]) A B ctx (by decide +kernel)
    ⟨37533, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e315511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 312511 315511 := by
  exact fragment (C := [31,25,11]) A B ctx (by decide +kernel)
    ⟨25, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e335511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 315511 335511 := by
  exact fragment (C := [3,15,5,11]) A B ctx (by decide +kernel)
    ⟨15, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e332513 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 37533 332513 := by
  exact fragment (C := [3,753,3]) A B ctx (by decide +kernel)
    ⟨753, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e335513 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) : Edge A B 332513 335513 := by
  exact fragment (C := [3,3,25,13]) A B ctx (by decide +kernel)
    ⟨25, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

theorem path335511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 777 335511 :=
  (((((((Relation.TransGen.single (show Step _ _ from e7117 A B ctx)).tail (e11647 A B ctx)).tail (e19613 A B ctx)).tail (e37533 A B ctx)).tail (e312511 A B ctx)).tail (e315511 A B ctx)).tail (e335511 A B ctx))

#print axioms path335511

theorem path335513 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 777 335513 :=
  ((((((Relation.TransGen.single (show Step _ _ from e7117 A B ctx)).tail (e11647 A B ctx)).tail (e19613 A B ctx)).tail (e37533 A B ctx)).tail (e332513 A B ctx)).tail (e335513 A B ctx))

#print axioms path335513

theorem gap_two (x : ℕ) :
    10^6*x + 335513 = (10^6*x + 335511) + 2 := by omega

end A401163.RoundSix
