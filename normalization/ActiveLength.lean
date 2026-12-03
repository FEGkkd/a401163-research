import ParseDigits

namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet A401163.Normalize

theorem ordinary_length_bound (L : List Piece) (hgood : ∀ p ∈ L, p.good)
    (hz : ∀ p ∈ L, p.zeros < 27) (hlen : L.length < 27) :
    (word (L.map Piece.num)).length ≤ 728 := by
  have bound (p : Piece) (hp : p.good) (e : p.zeros < 27) :
      (toDigits p.num).length ≤ 28 := by
    have heq : toDigits p.num = toDigits p.head ++ List.replicate p.zeros 0 := by
      simp only [Piece.num,toDigits,Nat.digits_base_pow_mul (b:=10) (by decide) hp.1,
        List.reverse_append,List.reverse_replicate]
    rw [heq,List.length_append,List.length_replicate]
    obtain ⟨pos,h19,_,_⟩ := hp
    generalize hv : p.head = v at pos h19 ⊢
    have hsmall : (toDigits v).length ≤ 2 := by interval_cases v <;> decide +kernel
    omega
  suffices (word (L.map Piece.num)).length ≤ 28 * L.length by omega
  clear hlen
  induction L with
  | nil => simp [word]
  | cons p L ih =>
    have hd := bound p (hgood p (by simp)) (hz p (by simp))
    have ht := ih (fun v hv => hgood v (by simp [hv])) (fun v hv => hz v (by simp [hv]))
    simp only [List.map_cons,word_cons,List.length_append,List.length_cons]
    omega

end A401163.Normalization
