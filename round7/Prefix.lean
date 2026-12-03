import Dilation

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundThree (Path)

namespace A401163.RoundSeven

def prefixTokens : Bool → List ℕ
  | false => [11, 2, 47, 79]
  | true => [3, 37, 43, 3, 7]

private theorem wp (A B : List ℕ) : word (A ++ B) = word A ++ word B := by
  simp [word]

private theorem token_prime (b : Bool) : ∀ p ∈ prefixTokens b, Nat.Prime p := by
  cases b <;> decide +kernel

private theorem onePrefix (b : Bool) (A B : List ℕ)
    (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Relation.TransGen Step (val (word (A ++ [3,3,3] ++ B)))
      (val (word (A ++ prefixTokens b ++ B))) := by
  cases b with
  | false =>
    simpa only [wp, show word [3,3,3] = toDigits 333 by decide +kernel,
      show word (prefixTokens false) = toDigits 1124779 by decide +kernel] using
      path1124779 A B ctx
  | true =>
    simpa only [wp, show word [3,3,3] = toDigits 333 by decide +kernel,
      show word (prefixTokens true) = toDigits 3374337 by decide +kernel] using
      path3374337 A B ctx

private def triples : List Bool → List ℕ
  | [] => []
  | _ :: rest => [3,3,3] ++ triples rest

private theorem triples_prime (bs : List Bool) : ∀ p ∈ triples bs, Nat.Prime p := by
  induction bs with
  | nil => simp [triples]
  | cons b bs ih =>
    intro p hp
    have hp' : p = 3 ∨ p ∈ triples bs := by simpa [triples] using hp
    rcases hp' with rfl | h
    · decide
    · exact ih p h

private theorem triples_eq (bs : List Bool) :
    triples bs = List.replicate (3*bs.length) 3 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [triples, ih, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm, List.replicate_add]
    rfl

private theorem rewriteRest (bs : List Bool) (A B : List ℕ)
    (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Relation.ReflTransGen Step (val (word (A ++ triples bs ++ B)))
      (val (word (A ++ bs.flatMap prefixTokens ++ B))) := by
  induction bs generalizing A with
  | nil => exact Relation.ReflTransGen.refl
  | cons b bs ih =>
    have hctx : ∀ p ∈ A ++ (triples bs ++ B), Nat.Prime p := by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with ha | hs | hb
      · exact ctx p (List.mem_append_left _ ha)
      · exact triples_prime bs p hs
      · exact ctx p (List.mem_append_right _ hb)
    have ctx' : ∀ p ∈ (A ++ prefixTokens b) ++ B, Nat.Prime p := by
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (ha | hs) | hb
      · exact ctx p (List.mem_append_left _ ha)
      · exact token_prime b p hs
      · exact ctx p (List.mem_append_right _ hb)
    have head := (onePrefix b A (triples bs ++ B) hctx).to_reflTransGen
    have tail := ih (A ++ prefixTokens b) ctx'
    simp only [List.append_assoc] at head tail
    simpa only [triples, List.flatMap_cons, List.append_assoc] using head.trans tail

/-- Each triple of the initial run independently takes either seven-digit image. -/
theorem rewritePrefix (b : Bool) (bs : List Bool) (B : List ℕ)
    (ctx : ∀ p ∈ B, Nat.Prime p) :
    Relation.TransGen Step (val (List.replicate (3*(bs.length+1)) 3 ++ word B))
      (val (word ((b :: bs).flatMap prefixTokens ++ B))) := by
  have hctx : ∀ p ∈ ([] : List ℕ) ++ (triples bs ++ B), Nat.Prime p := by
    intro p hp
    simp only [List.nil_append, List.mem_append] at hp
    exact hp.elim (triples_prime bs p) (ctx p)
  have ctx' : ∀ p ∈ prefixTokens b ++ B, Nat.Prime p := by
    intro p hp
    exact (List.mem_append.mp hp).elim (token_prime b p) (ctx p)
  have head := onePrefix b [] (triples bs ++ B) hctx
  have tail := rewriteRest bs (prefixTokens b) B ctx'
  simp only [List.nil_append, List.append_assoc] at head tail
  have all := Relation.TransGen.trans_left head tail
  have wrep (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]
  have dec : List.replicate (3*(bs.length+1)) 3 =
      [3,3,3] ++ List.replicate (3*bs.length) 3 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, List.replicate_add]
    rfl
  simpa only [List.flatMap_cons, List.append_assoc, wp, triples_eq, wrep, dec,
    show word [3,3,3] = [3,3,3] by decide +kernel] using all

#print axioms rewritePrefix
end A401163.RoundSeven
