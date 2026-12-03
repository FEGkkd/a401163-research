import ParseDigits
import Crossing

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundEight

namespace A401163.Normalize

def PrimeWord (l : List ℕ) := ∀ p ∈ l, Nat.Prime p

theorem threes_word (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

theorem cursor_after (n : ℕ) (ts B : List ℕ) : after (cursor n ts) B = cursor n (ts ++ B) := by
  have h : toDigits (cursor n ts) = List.replicate n 3 ++ word ts := by
    have e := Alphabet.canonical (List.replicate n (3:ℕ) ++ ts)
    rw [Alphabet.word_append, threes_word] at e
    exact e
  unfold after
  rw [h]
  simp only [cursor,Alphabet.word_append,List.append_assoc]

theorem freeze_refl {x y : ℕ} (e : Relation.ReflTransGen Step x y)
    (B : List ℕ) (hb : PrimeWord B) :
    Relation.ReflTransGen Step (after x B) (after y B) := by
  induction e with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (freeze_step h B hb)

/-- Rewrite all segments in the same cut, permitting a zero step exactly when all
segments were already prime. This works in arbitrary prime-token suffixes. -/
theorem split_at_cursor (n : ℕ) (C B : List ℕ) (hc : ∀ x ∈ C, 2 ≤ x) (hb : PrimeWord B) :
    Relation.ReflTransGen Step (cursor n (C ++ B))
      (cursor n (C.flatMap Nat.primeFactorsList ++ B)) := by
  have images : ((C.map toDigits).map image).flatten = word (C.flatMap Nat.primeFactorsList) := by
    induction C with
    | nil => rfl
    | cons a C ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, word_append]
      rw [ih (fun x hx => hc x (by simp [hx]))]
      simp only [image,decode]
      by_cases h : a.Prime
      · simp [h,Nat.primeFactorsList_prime h,word]
      · simp [h,word]
  by_cases ex : ∃ x ∈ C, ¬ Nat.Prime x
  · have ctx : ∀ x ∈ List.replicate n 3 ++ B, Nat.Prime x := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · have := List.eq_of_mem_replicate h
        subst p
        decide
      · exact hb _ h
    have e := local_move (List.replicate n 3) C B ctx hc ex
    exact Relation.ReflTransGen.single (by simpa only [threes_word, images, cursor,
      word_append, List.append_assoc] using e)
  · push Not at ex
    clear images hc
    have eq : C.flatMap Nat.primeFactorsList = C := by
      induction C with
      | nil => rfl
      | cons a C ih =>
        simp only [List.flatMap_cons, Nat.primeFactorsList_prime (ex a (by simp)), List.singleton_append]
        rw [ih (fun p hp => ex p (by simp [hp]))]
    rw [eq]

theorem factorWords_prime (C : List ℕ) : PrimeWord (C.flatMap Nat.primeFactorsList) := by
  intro x hx
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
  exact Nat.prime_of_mem_primeFactorsList hy

theorem good_small {p : Piece} (hp : p.good) (q : ℕ) (hq : q ∈ p.num.primeFactorsList) :
    small q := by
  have hqpr := Nat.prime_of_mem_primeFactorsList hq
  have hqd := Nat.dvd_of_mem_primeFactorsList hq
  have bound : q ≤ 19 := by
    rcases hqpr.dvd_mul.mp hqd with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 10) (hqpr.dvd_of_dvd_pow h)).trans (by decide)
    · exact (Nat.le_of_dvd hp.1 h).trans hp.2.1
  unfold small
  interval_cases q <;> first | decide | norm_num at hqpr

theorem pieces_small (ps : List Piece) (hg : ∀ p ∈ ps, p.good) :
    ∀ x ∈ (ps.map Piece.num).flatMap Nat.primeFactorsList, small x := by
  intro x hx
  obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact good_small (hg _ hp) _ hq

theorem eat_small_before (n : ℕ) (hn : 5 ≤ n) (T B : List ℕ)
    (hT : ∀ t ∈ T, small t) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (T ++ B)) (cursor k B) := by
  obtain ⟨k,hk,he⟩ := sweep T hT n (by omega)
  have d : repdigit k = cursor k [] := by simp [cursor,repdigit,word]
  rw [d] at he
  refine ⟨k,by omega,?_⟩
  simpa only [cursor_after, List.nil_append] using freeze_refl he B hb

theorem ordinary_absorb (s n : ℕ) (B : List ℕ) (hs : 2 ≤ s) (hx : s % 10 ≠ 1)
    (hn : 5 ≤ n) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (s :: B)) (cursor k B) := by
  obtain ⟨ps,hg,hw⟩ := ordinary_parse hs hx
  have eq : cursor n (s :: B) = cursor n (ps.map Piece.num ++ B) := by
    simp only [cursor,word_cons,hw,word_append]
  rw [eq]
  have hc : ∀ x ∈ ps.map Piece.num, 2 ≤ x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (hg _ hp).2.2.2
  have edge := split_at_cursor n _ B hc hb
  obtain ⟨k,hk,e⟩ := eat_small_before n hn _ B (pieces_small ps hg) hb
  exact ⟨k,hk,edge.trans e⟩

#print axioms ordinary_absorb

end A401163.Normalize
