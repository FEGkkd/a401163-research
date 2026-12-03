import Alphabet
import Growth

namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

/-- A marked sequence of three prime tokens in a word of prime tokens. -/
def Active (n : ℕ) : Prop :=
  ∃ A B : List ℕ, (∀ x ∈ A ++ B, Nat.Prime x) ∧
    n = val (word A ++ [3,3,3] ++ word B)

private theorem triple_of_count (L : List ℕ) (hs : L.Pairwise (· ≤ ·))
    (hc : 3 ≤ L.count 3) : ∃ U V, L = U ++ [3,3,3] ++ V := by
  induction L with
  | nil => simp at hc
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    by_cases small : 3 ≤ L.count 3
    · obtain ⟨U,V,h⟩ := ih hl small
      exact ⟨a::U,V,by simp [h]⟩
    · have a3 : a = 3 := by
        by_contra ne
        simp [ne] at hc
        omega
      subst a
      cases L with
      | nil => simp at hc
      | cons b L =>
        obtain ⟨hb,hl'⟩ := List.pairwise_cons.mp hl
        have b3 : b = 3 := by
          have lo := ha b (by simp)
          by_contra neq
          have nb : 3 ∉ L := fun h => by have := hb 3 h; omega
          simp [neq,List.count_eq_zero.mpr nb] at hc
        subst b
        cases L with
        | nil => simp at hc
        | cons c L =>
          have c3 : c = 3 := by
            have lo := hb c (by simp)
            have h' := (List.pairwise_cons.mp hl').1
            by_contra neq
            have nc : 3 ∉ L := fun h => by have := h' 3 h; omega
            simp [neq,List.count_eq_zero.mpr nc] at hc
          subst c
          exact ⟨[],L,rfl⟩

theorem factor_triple {n : ℕ} (hn : 0 < n) (hd : 27 ∣ n) :
    ∃ A B, n.primeFactorsList = A ++ [3,3,3] ++ B := by
  have h := Nat.primeFactorsList_sublist_of_dvd hd hn.ne'
  have cnt := h.count_le 3
  have h27 : Nat.primeFactorsList 27 = [3,3,3] := by decide +kernel
  rw [h27] at cnt
  apply triple_of_count _ (Nat.primeFactorsList_sorted n).pairwise
  simpa using cnt

/-- A large word of tokens contains a nonempty contiguous subword divisible by 27.
The coloring reads the suffix, so the common suffix cancels exactly. -/
theorem divisible_middle (L : List ℕ) (hlen : 27 ≤ L.length) :
    ∃ A M B : List ℕ, L = A ++ M ++ B ∧ M ≠ [] ∧ 27 ∣ val (word M) := by
  let f (i : Fin 28) : Fin 27 := ⟨val (word (L.drop i.val)) % 27, Nat.mod_lt _ (by decide)⟩
  have nInj : ¬Function.Injective f := by
    intro h
    have := Fintype.card_le_of_injective f h
    simp at this
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp nInj
  have move (i j : Fin 28) (hi : i.val < j.val) (eq : f i = f j) :
      ∃ A M B : List ℕ, L = A ++ M ++ B ∧ M ≠ [] ∧ 27 ∣ val (word M) := by
    let M := (L.drop i.val).take (j.val-i.val)
    let B := L.drop j.val
    have d : L.drop i.val = M ++ B := by
      have h := List.take_append_drop (j.val-i.val) (L.drop i.val)
      rw [List.drop_drop, show i.val + (j.val-i.val) = j.val by omega] at h
      exact h.symm
    have md := congrArg Fin.val eq
    change val (word (L.drop i.val)) % 27 = val (word B) % 27 at md
    rw [d, word_append, Growth.appendVal] at md
    have div : 27 ∣ val (word M) * 10 ^ (word B).length := by omega
    refine ⟨L.take i.val,M,B,?_,?_,?_⟩
    · rw [List.append_assoc, ← d, List.take_append_drop]
    · intro e
      have len := congrArg List.length e
      simp [M,List.length_take] at len
      omega
    · exact (show Nat.Coprime 27 (10 ^ (word B).length) from
        (by decide : Nat.Coprime 27 10).pow_right _).dvd_of_dvd_mul_right div
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h|h
  · exact move i j h he
  · exact move j i h he.symm

end A401163.Normalization
