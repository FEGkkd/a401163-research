import Reduction
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OMA.S_oeis_a401163
namespace Alphabet
def word (l : List ℕ) := (l.map toDigits).flatten
@[simp] lemma word_append (a b : List ℕ) : word (a++b) = word a ++ word b := by simp [word]
@[simp] lemma word_cons (a : ℕ) (b : List ℕ) : word (a::b) = toDigits a ++ word b := rfl
lemma decode (n : ℕ) : val (toDigits n) = n := by simp [val,toDigits,Nat.ofDigits_digits]
lemma canonical (l : List ℕ) : toDigits (val (word l)) = word l := by
  induction l with
  | nil => decide
  | cons a t ih =>
    rw [word_cons, ← ih]
    generalize val (word t) = b
    unfold val toDigits
    simp only [List.reverse_append,List.reverse_reverse,Nat.ofDigits_digits_append_digits]
    rw [← Nat.digits_append_digits (by decide : 0 < 10), List.reverse_append]
lemma legal {n : ℕ} (hn : 2 ≤ n) : LegalSeg (toDigits n) := by
  have h : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  refine ⟨by simpa [toDigits] using h, ?_, by rw [decode]; omega⟩
  simp only [toDigits,List.head?_reverse,List.getLast?_eq_some_getLast h,ne_eq,Option.some.injEq]
  exact Nat.getLast_digit_ne_zero _ (by omega)
lemma keep (l : List ℕ) (h : ∀ n ∈ l, Nat.Prime n) :
    ((l.map toDigits).map image).flatten = word l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hp := h a (by simp)
    simp only [List.map_cons,List.flatten_cons,word_cons]
    rw [ih (fun n hn => h n (by simp [hn]))]
    simp [image,decode,hp]

lemma local_move (A C B : List ℕ) (h : ∀ x ∈ A++B, Nat.Prime x)
    (hc : ∀ x ∈ C, 2 ≤ x) (hn : ∃ x ∈ C, ¬Nat.Prime x) :
    Step (val (word A ++ word C ++ word B))
      (val (word A ++ ((C.map toDigits).map image).flatten ++ word B)) := by
  let ss := (A ++ C ++ B).map toDigits
  refine ⟨ss, ?_, ?_, ?_, ?_⟩
  · change word (A++C++B) = _
    simpa only [word_append] using (canonical (A++C++B)).symm
  · intro s hs
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_append] at hn
    rcases hn with (ha|hc')|hb
    · exact legal (h n (by simp [ha])).two_le
    · exact legal (hc n hc')
    · exact legal (h n (by simp [hb])).two_le
  · obtain ⟨n,hn,hp⟩ := hn
    exact ⟨toDigits n, List.mem_map.mpr ⟨n,by simp [hn],rfl⟩, by simpa [decode] using hp⟩
  · simp only [ss,List.map_append,List.flatten_append]
    rw [keep A (fun n hn => h n (by simp [hn])), keep B (fun n hn => h n (by simp [hn]))]

def alphabet (d : ℕ) := d=3737 ∨ d=7117 ∨ d=7711
def tokens (d : ℕ) := if d=3737 then [3,7,37] else if d=7117 then [7,11,7] else [7,7,11]
lemma tokens_ok {d : ℕ} (h : alphabet d) : word (tokens d) = toDigits d ∧ ∀ x ∈ tokens d, Nat.Prime x := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

lemma pump (A B : List ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) :
    Step (val (word A ++ [3,3,3] ++ word B)) (val (word A ++ [3,3,3,7] ++ word B)) := by
  have h' := local_move A [333] B h (by decide +kernel) ⟨333,by decide,by decide⟩
  rw [show word [333] = [3,3,3] by decide +kernel, show (([333].map toDigits).map image).flatten = [3,3,3,7] by decide +kernel] at h'
  exact h'

lemma switch (A B : List ℕ) (d : ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) (hd : alphabet d) :
    Step (val (word A ++ [7,7,7] ++ word B)) (val (word A ++ toDigits d ++ word B)) := by
  rcases hd with rfl|rfl|rfl
  · rw [← show word [777] = [7,7,7] by decide +kernel, ← show (([777].map toDigits).map image).flatten = toDigits 3737 by decide +kernel]
    exact local_move A [777] B h (by decide +kernel) ⟨777,by decide,by decide⟩
  · rw [← show word [77,7] = [7,7,7] by decide +kernel, ← show (([77,7].map toDigits).map image).flatten = toDigits 7117 by decide +kernel]
    exact local_move A [77,7] B h (by decide +kernel) ⟨77,by decide,by decide⟩
  · rw [← show word [7,77] = [7,7,7] by decide +kernel, ← show (([7,77].map toDigits).map image).flatten = toDigits 7711 by decide +kernel]
    exact local_move A [7,77] B h (by decide +kernel) ⟨77,by decide,by decide⟩

lemma insert_block (A B : List ℕ) (d : ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) (hd : alphabet d) :
    Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B))
      (val (word A ++ [3,3,3] ++ toDigits d ++ word B)) := by
  have h7 : Nat.Prime 7 := by decide
  have h3 : Nat.Prime 3 := by decide
  have e1 := pump A B h
  have e2 := pump A (7::B) (by simpa [List.mem_append, or_assoc, h7] using
    (show ∀ x, x ∈ A ∨ x = 7 ∨ x ∈ B → Nat.Prime x from by
      intro x hx; rcases hx with ha | rfl | hb
      · exact h _ (by simp [ha])
      · exact h7
      · exact h _ (by simp [hb])))
  have hctx : ∀ x ∈ A ++ (7::7::B), Nat.Prime x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with ha | rfl | rfl | hb
    · exact h _ (by simp [ha])
    · exact h7
    · exact h7
    · exact h _ (by simp [hb])
  have e3 := pump A (7::7::B) hctx
  have e4 := switch (A++[3,3,3]) B d (by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rcases hx with (ha | rfl) | hb
    · exact h _ (by simp [ha])
    · exact h3
    · exact h _ (by simp [hb])) hd
  have seven : toDigits 7 = [7] := by decide
  have threes : word [3,3,3] = [3,3,3] := by decide
  simp only [word_cons,seven,word_append,threes,List.append_assoc,List.cons_append,List.nil_append] at e1 e2 e3 e4 ⊢
  exact (((Relation.TransGen.single e1).tail e2).tail e3).tail e4

lemma pack (w : List ℕ) (h : ∀ d ∈ w, alphabet d) :
    ∃ T : List ℕ, word T = word w ∧ ∀ x ∈ T, Nat.Prime x := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons d t ih =>
    obtain ⟨T,hw,ht⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨hd,hp⟩ := tokens_ok (h d (by simp))
    refine ⟨tokens d ++ T, by simp [hd,hw], ?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hp x) (ht x)

theorem embedding : OMA.R_oeis_a401163_R1.H2 := by
  intro A B w hctx hnon hall
  change Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B))
    (val (word A ++ [3,3,3] ++ word w ++ word B))
  induction w with
  | nil => contradiction
  | cons d t ih =>
    have hd := hall d (by simp)
    have ht : ∀ x ∈ t, alphabet x := fun x hx => hall x (by simp [hx])
    by_cases he : t = []
    · subst t
      simpa only [word_cons, show word [] = [] from rfl, List.append_nil] using insert_block A B d hctx hd
    · have first := ih he ht
      obtain ⟨T,hw,hp⟩ := pack t ht
      have last := insert_block A (T++B) d (by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with ha | hm | hb
        · exact hctx _ (by simp [ha])
        · exact hp x hm
        · exact hctx _ (by simp [hb])) hd
      simp only [word_append,hw,word_cons,List.append_assoc] at last first ⊢
      exact first.trans last

end Alphabet
