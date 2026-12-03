import Alphabet
open OMA.S_oeis_a401163
open Alphabet
namespace A401163.RoundTwo

lemma fragment {C : List ℕ} {src dst : ℕ} (A B : List ℕ)
    (ctx : ∀ p ∈ A ++ B, Nat.Prime p)
    (legal : ∀ n ∈ C, 2 ≤ n) (change : ∃ n ∈ C, ¬Nat.Prime n)
    (hin : word C = toDigits src)
    (hout : ((C.map toDigits).map image).flatten = toDigits dst) :
    Step (val (word A ++ toDigits src ++ word B))
      (val (word A ++ toDigits dst ++ word B)) := by
  simpa only [hin,hout] using local_move A C B ctx legal change

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem reproduce (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B))
      (val (word A ++ [3,3,3,3,3,3,7,3,3,3] ++ word B)) := by
  let P := A ++ [3,3,3]
  have pctx : ∀ p ∈ P ++ B, Nat.Prime p := by
    intro p hp
    simp only [P,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hp
    rcases hp with (h | rfl) | h
    · exact ctx _ (by simp [h])
    · decide
    · exact ctx _ (by simp [h])
  have base := insert_block A B 3737 ctx (by decide +kernel : 3737=3737 ∨ 3737=7117 ∨ 3737=7711)
  have s1 := fragment (C:=[3,737]) (src:=3737) (dst:=31167) P B pctx
    (by decide +kernel) ⟨737,by decide,by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have s2 := fragment (C:=[3,1167]) (src:=31167) (dst:=33389) P B pctx
    (by decide +kernel) ⟨1167,by decide,by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have s3 := fragment (C:=[3,3,38,9]) (src:=33389) (dst:=3321933) P B pctx
    (by decide +kernel) ⟨38,by decide,by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have s4 := fragment (C:=[3,3,219,3,3]) (src:=3321933) (dst:=3337333) P B pctx
    (by decide +kernel) ⟨219,by decide,by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have hp : word P = word A ++ [3,3,3] := by
    rw [show P = A ++ [3,3,3] from rfl, word_append]
    rfl
  rw [← hp] at base
  have out := (((base.tail s1).tail s2).tail s3).tail s4
  simpa only [hp, show toDigits 3337333 = [3,3,3,7,3,3,3] by decide +kernel,
    List.append_assoc,List.cons_append,List.nil_append] using out

end A401163.RoundTwo
