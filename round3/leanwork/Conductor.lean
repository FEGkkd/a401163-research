import Absorption

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)

namespace A401163.RoundThree

def repdigit (n : ℕ) := val (List.replicate n 3)

private lemma word_threes (n : ℕ) :
    word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

private lemma prime_context (k : ℕ) :
    ∀ p ∈ List.replicate k 3 ++ ([] : List ℕ), Nat.Prime p := by
  intro p hp
  have h : p ∈ List.replicate k (3 : ℕ) := by simpa using hp
  have eq : p = 3 := List.eq_of_mem_replicate h
  rw [eq]
  decide

theorem grow6 (n : ℕ) (hn : 5 ≤ n) :
    Relation.TransGen Step (repdigit n) (repdigit (n + 6)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have start : Edge A [] 33333 333311 := by
    factorEdge (prime_context k) with [3, 3, 3, 33] witness 33
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb11 A [] (prime_context k))
  change Relation.TransGen Step (val (word A ++ toDigits 33333 ++ word []))
    (val (word A ++ toDigits 33333333333 ++ word [])) at path
  simpa only [repdigit, A, word_threes, show word [] = [] from rfl, List.append_nil,
    show toDigits 33333 = List.replicate 5 3 by decide +kernel,
    show toDigits 33333333333 = List.replicate 11 3 by decide +kernel,
    Nat.add_assoc, show 5 + 6 = 11 by decide, List.replicate_add] using path

theorem grow7 (n : ℕ) (hn : 3 ≤ n) :
    Relation.TransGen Step (repdigit n) (repdigit (n + 7)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have start : Edge A [] 333 3337 := by
    factorEdge (prime_context k) with [333] witness 333
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb7 A [] (prime_context k))
  change Relation.TransGen Step (val (word A ++ toDigits 333 ++ word []))
    (val (word A ++ toDigits 3333333333 ++ word [])) at path
  simpa only [repdigit, A, word_threes, show word [] = [] from rfl, List.append_nil,
    show toDigits 333 = List.replicate 3 3 by decide +kernel,
    show toDigits 3333333333 = List.replicate 10 3 by decide +kernel,
    Nat.add_assoc, show 3 + 7 = 10 by decide, List.replicate_add] using path

private lemma extend6 {x n : ℕ} (path : Relation.TransGen Step x (repdigit n))
    (hn : 5 ≤ n) (a : ℕ) : Relation.TransGen Step x (repdigit (n + 6 * a)) := by
  induction a with
  | zero => simpa using path
  | succ a ih =>
    rw [show n + 6 * (a + 1) = n + 6 * a + 6 by omega]
    exact ih.trans (grow6 _ (by omega))

private lemma extend7 {x n : ℕ} (path : Relation.TransGen Step x (repdigit n))
    (hn : 3 ≤ n) (a : ℕ) : Relation.TransGen Step x (repdigit (n + 7 * a)) := by
  induction a with
  | zero => simpa using path
  | succ a ih =>
    rw [show n + 7 * (a + 1) = n + 7 * a + 7 by omega]
    exact ih.trans (grow7 _ (by omega))

private lemma represent (d : ℕ) (hd : 30 ≤ d) : ∃ a b : ℕ, d = 6 * a + 7 * b := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hs : d < 36
    · exact ⟨35 - d, d - 30, by omega⟩
    · obtain ⟨a,b,hab⟩ := ih (d - 6) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

theorem conductor {n m : ℕ} (hn : 5 ≤ n) (hm : n + 30 ≤ m) :
    Relation.TransGen Step (repdigit n) (repdigit m) := by
  obtain ⟨a, b, hab⟩ := represent (m - n) (by omega)
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [show m = (n + 7) + 7 * b by omega]
      exact extend7 (grow7 n (by omega)) (by omega) b
  | succ a =>
    rw [show m = (n + 6 + 6 * a) + 7 * b by omega]
    exact extend7 (extend6 (grow6 n hn) (by omega) a) (by omega) b

end A401163.RoundThree
