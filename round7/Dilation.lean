import Absorption

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)
open A401163.RoundThree (Edge Path)

namespace A401163.RoundSeven
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

private theorem e3113 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 333 3113 := by
  exact fragment (C := [33, 3]) A B ctx (by decide +kernel)
    ⟨33, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e11283 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3113 11283 := by
  exact fragment (C := [3113]) A B ctx (by decide +kernel)
    ⟨3113, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e112273 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 11283 112273 := by
  exact fragment (C := [11, 28, 3]) A B ctx (by decide +kernel)
    ⟨28, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e1123713 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 112273 1123713 := by
  exact fragment (C := [11, 2, 273]) A B ctx (by decide +kernel)
    ⟨273, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e1124779 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 1123713 1124779 := by
  exact fragment (C := [11, 2, 3713]) A B ctx (by decide +kernel)
    ⟨3713, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

theorem path1124779 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 333 1124779 :=
  (((((Relation.TransGen.single (show Step _ _ from e3113 A B ctx)).tail (e11283 A B ctx)).tail (e112273 A B ctx)).tail (e1123713 A B ctx)).tail (e1124779 A B ctx))

#print axioms path1124779

private theorem e3337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 333 3337 := by
  exact fragment (C := [333]) A B ctx (by decide +kernel)
    ⟨333, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e33377 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3337 33377 := by
  exact fragment (C := [333, 7]) A B ctx (by decide +kernel)
    ⟨333, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e333711 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 33377 333711 := by
  exact fragment (C := [3, 3, 3, 77]) A B ctx (by decide +kernel)
    ⟨77, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e477111 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 333711 477111 := by
  exact fragment (C := [3337, 11]) A B ctx (by decide +kernel)
    ⟨3337, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e477337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 477111 477337 := by
  exact fragment (C := [47, 7, 111]) A B ctx (by decide +kernel)
    ⟨111, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

private theorem e3374337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 477337 3374337 := by
  exact fragment (C := [4773, 3, 7]) A B ctx (by decide +kernel)
    ⟨4773, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)

theorem path3374337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 333 3374337 :=
  ((((((Relation.TransGen.single (show Step _ _ from e3337 A B ctx)).tail (e33377 A B ctx)).tail (e333711 A B ctx)).tail (e477111 A B ctx)).tail (e477337 A B ctx)).tail (e3374337 A B ctx))

#print axioms path3374337

theorem lead_scale : 3 * 1124779 = (3374337 : ℕ) := by decide +kernel

theorem carry (B x y d e c h : ℕ)
    (hp : 3*x + c = y) (hd : 3*d + h = B*c + e) :
    3 * (B*x + d) + h = B*y + e := by
  calc
    _ = B*(3*x) + (3*d + h) := by ring
    _ = B*(3*x + c) + e := by rw [hd]; ring
    _ = _ := by rw [hp]

theorem folded_scale (B x : ℕ) (ds : List ℕ) :
    3 * ds.foldl (fun u d => B*u+d) x =
      (ds.map (fun d => 3*d)).foldl (fun u d => B*u+d) (3*x) := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    congr 1
    ring

#print axioms carry
#print axioms folded_scale

end A401163.RoundSeven
