import Amplification

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)

namespace A401163.RoundThree

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Edge (A B : List ℕ) (s t : ℕ) :=
  Step (val (word A ++ toDigits s ++ word B)) (val (word A ++ toDigits t ++ word B))

abbrev Path (A B : List ℕ) (s t : ℕ) :=
  Relation.TransGen Step (val (word A ++ toDigits s ++ word B))
    (val (word A ++ toDigits t ++ word B))

macro "factorEdge " ctx:term " with " cuts:term " witness " w:term : tactic =>
  `(tactic| exact fragment (C := $cuts) _ _ $ctx (by decide +kernel)
    ⟨$w, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel))

private lemma factorImage {n : ℕ} {fs : List ℕ} (hn : ¬Nat.Prime n)
    (hprod : fs.prod = n) (hprime : ∀ p ∈ fs, Nat.Prime p)
    (hs : fs.Pairwise (· ≤ ·)) : image (toDigits n) = word fs := by
  have eq := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hprod hprime)
  simp only [image, Alphabet.decode, if_neg hn, ← eq, word]

theorem absorb2 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3332 33333333333 := by
  have e0 : Edge A B 3332 32283 := by factorEdge ctx with [3, 332] witness 332
  have e1 : Edge A B 32283 322273 := by factorEdge ctx with [3, 2, 28, 3] witness 28
  have e2 : Edge A B 322273 3171313 := by factorEdge ctx with [3, 2227, 3] witness 2227
  have e3 : Edge A B 3171313 3374633 := by factorEdge ctx with [3, 17131, 3] witness 17131
  have e4 : Edge A B 3374633 32187333 := by factorEdge ctx with [3, 3746, 3, 3] witness 3746
  have e5 : Edge A B 32187333 33333333333 := by factorEdge ctx with [3, 2187, 3, 3, 3] witness 2187
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb5 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3335 3333333333 := by
  have e0 : Edge A B 3335 31157 := by factorEdge ctx with [33, 35] witness 33
  have e1 : Edge A B 31157 31389 := by factorEdge ctx with [3, 1157] witness 1157
  have e2 : Edge A B 31389 310463 := by factorEdge ctx with [31389] witness 31389
  have e3 : Edge A B 310463 325233 := by factorEdge ctx with [3, 1046, 3] witness 1046
  have e4 : Edge A B 325233 3372933 := by factorEdge ctx with [32523, 3] witness 32523
  have e5 : Edge A B 3372933 3333333333 := by factorEdge ctx with [3, 3, 729, 3, 3] witness 729
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb7 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3337 3333333333 := by
  have e0 : Edge A B 3337 4771 := by factorEdge ctx with [3337] witness 3337
  have e1 : Edge A B 4771 22771 := by factorEdge ctx with [4, 7, 71] witness 4
  have e2 : Edge A B 22771 211771 := by factorEdge ctx with [22, 7, 71] witness 22
  have e3 : Edge A B 211771 279149 := by factorEdge ctx with [2, 11771] witness 11771
  have e4 : Edge A B 279149 2792733 := by factorEdge ctx with [2, 79, 14, 9] witness 14
  have e5 : Edge A B 2792733 3333333333 := by factorEdge ctx with [27, 9, 27, 3, 3] witness 27
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb11 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 333311 33333333333 := by
  have e0 : Edge A B 333311 3371143 := by factorEdge ctx with [3, 3, 3311] witness 3311
  have e1 : Edge A B 3371143 3753273 := by factorEdge ctx with [3, 371, 14, 3] witness 371
  have e2 : Edge A B 3753273 333139013 := by
    have hc : ¬Nat.Prime 375327 := by norm_num
    have hi : image (toDigits 375327) = word [3,3,3,13901] :=
      factorImage hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact fragment (C := [375327,3]) A B ctx (by decide +kernel)
      ⟨375327, by decide, hc⟩ (by decide +kernel) (by
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hi] <;>
          decide +kernel)
  have e3 : Edge A B 333139013 333147833 := by factorEdge ctx with [3331, 3901, 3] witness 3901
  have e4 : Edge A B 333147833 333273933 := by factorEdge ctx with [3, 3, 3, 1478, 3, 3] witness 1478
  have e5 : Edge A B 333273933 33333333333 := by factorEdge ctx with [3, 3, 3, 27, 3, 9, 3, 3] witness 27
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb13 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33313 3333333333 := by
  have e0 : Edge A B 33313 74759 := by factorEdge ctx with [33313] witness 33313
  have e1 : Edge A B 74759 237759 := by factorEdge ctx with [74, 7, 59] witness 74
  have e2 : Edge A B 237759 261619 := by factorEdge ctx with [2, 37759] witness 37759
  have e3 : Edge A B 261619 2431433 := by factorEdge ctx with [2, 61619] witness 61619
  have e4 : Edge A B 2431433 2432733 := by factorEdge ctx with [2, 43, 14, 3, 3] witness 14
  have e5 : Edge A B 2432733 3333333333 := by factorEdge ctx with [243, 27, 3, 3] witness 243
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb17 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33317 33333333333 := by
  have e0 : Edge A B 33317 333717 := by factorEdge ctx with [333, 17] witness 333
  have e1 : Edge A B 333717 3311239 := by factorEdge ctx with [3, 33717] witness 33717
  have e2 : Edge A B 3311239 33134133 := by factorEdge ctx with [331, 123, 9] witness 123
  have e3 : Edge A B 33134133 333314933 := by factorEdge ctx with [3, 3, 1341, 3, 3] witness 1341
  have e4 : Edge A B 333314933 3333273333 := by factorEdge ctx with [3, 3, 3, 3, 14, 9, 3, 3] witness 14
  have e5 : Edge A B 3333273333 33333333333 := by factorEdge ctx with [3, 3, 3, 3, 27, 3, 3, 3, 3] witness 27
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

theorem absorb19 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33319 3333333333 := by
  have e0 : Edge A B 33319 3111129 := by factorEdge ctx with [33, 319] witness 33
  have e1 : Edge A B 3111129 3337343 := by factorEdge ctx with [3, 111, 129] witness 111
  have e2 : Edge A B 3337343 33117343 := by factorEdge ctx with [3, 33, 73, 43] witness 33
  have e3 : Edge A B 33117343 33271433 := by
    have hc : ¬Nat.Prime 117343 := by norm_num
    have hi : image (toDigits 117343) = word [271,433] :=
      factorImage hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact fragment (C := [3,3,117343]) A B ctx (by decide +kernel)
      ⟨117343, by decide, hc⟩ (by decide +kernel) (by
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hi] <;>
          decide +kernel)
  have e4 : Edge A B 33271433 33272733 := by factorEdge ctx with [3, 3, 2, 7, 14, 3, 3] witness 14
  have e5 : Edge A B 33272733 3333333333 := by factorEdge ctx with [3, 3, 27, 27, 3, 3] witness 27
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

end A401163.RoundThree
