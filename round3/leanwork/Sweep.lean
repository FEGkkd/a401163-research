import Conductor

open OMA.S_oeis_a401163 Alphabet

namespace A401163.RoundThree

def small (t : ℕ) : Prop := t ∈ [2,3,5,7,11,13,17,19]

def cursor (n : ℕ) (tail : List ℕ) := val (List.replicate n 3 ++ word tail)

private lemma prefix_digits (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

private def Eats (t : ℕ) := ∀ (n : ℕ), 4 ≤ n → ∀ (B : List ℕ),
  (∀ p ∈ B, Nat.Prime p) → ∃ k, n ≤ k ∧ Relation.ReflTransGen Step (cursor n (t :: B)) (cursor k B)

private lemma use_macro {u v t src dst : ℕ}
    (hu : u ≤ 4) (hv : u ≤ v)
    (hs : toDigits src = List.replicate u 3 ++ toDigits t)
    (ht : toDigits dst = List.replicate v 3)
    (edges : ∀ A B, (∀ p ∈ A ++ B, Nat.Prime p) → Path A B src dst) : Eats t := by
  intro n hn B hB
  obtain ⟨k, rfl⟩ : ∃ k, n = k + u := ⟨n-u, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have hctx : ∀ p ∈ A ++ B, Nat.Prime p := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · have heq : p = 3 := List.eq_of_mem_replicate h
      rw [heq]
      decide
    · exact hB _ h
  have path := edges A B hctx
  change Relation.TransGen Step (val (word A ++ toDigits src ++ word B))
    (val (word A ++ toDigits dst ++ word B)) at path
  refine ⟨k + v, by omega, ?_⟩
  simpa only [cursor, A, prefix_digits, hs, ht, List.replicate_add,
    word_cons, List.append_assoc] using path.to_reflTransGen

private lemma eats_small {t : ℕ} (ht : small t) : Eats t := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use_macro (u := 3) (v := 11) (src := 3332) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb2
  · intro n hn B hB
    refine ⟨n + 1, by omega, ?_⟩
    have eq : cursor n (3 :: B) = cursor (n + 1) B := by
      simp [cursor, List.replicate_add, word_cons, show toDigits 3 = [3] by decide,
        List.append_assoc]
    rw [eq]
  · exact use_macro (u := 3) (v := 10) (src := 3335) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb5
  · exact use_macro (u := 3) (v := 10) (src := 3337) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb7
  · exact use_macro (u := 4) (v := 11) (src := 333311) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb11
  · exact use_macro (u := 3) (v := 10) (src := 33313) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb13
  · exact use_macro (u := 3) (v := 11) (src := 33317) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb17
  · exact use_macro (u := 3) (v := 10) (src := 33319) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb19

private lemma small_prime {p : ℕ} (hp : small p) : Nat.Prime p := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A pure run digests any finite list of small prime tokens. -/
theorem sweep (L : List ℕ) (hL : ∀ t ∈ L, small t) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m, n ≤ m ∧ Relation.ReflTransGen Step (cursor n L) (repdigit m) := by
  induction L generalizing n with
  | nil =>
    refine ⟨n, le_rfl, ?_⟩
    simpa only [cursor, repdigit, show word [] = [] from rfl, List.append_nil] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen Step (repdigit n) (repdigit n))
  | cons t L ih =>
    have htail : ∀ p ∈ L, small p := fun p hp => hL p (by simp [hp])
    obtain ⟨k, hk, head⟩ := eats_small (hL t (by simp)) n hn L
      (fun p hp => small_prime (htail p hp))
    obtain ⟨m, hm, tail⟩ := ih htail k (by omega)
    exact ⟨m, le_trans hk hm, head.trans tail⟩

end A401163.RoundThree
