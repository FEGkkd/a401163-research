import OMAStatements.S_oeis_a401163

-- Reduction oeis-a401163.R1
-- Credit: @FEGkkd
namespace OMA.R_oeis_a401163_R1

open OMA.S_oeis_a401163

-- Normalize to a prime or to a state with an independently rewritable 333.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ m, Step p m) →
    ∃ x : ℕ, Relation.TransGen Step p x ∧ (x.Prime ∨
    ∃ A B : List ℕ, (∀ t ∈ A ++ B, Nat.Prime t) ∧
      Nat.Coprime (val ([3,3,3] ++ (B.map toDigits).flatten)) 10 ∧
      x = val ((A.map toDigits).flatten ++ [3,3,3] ++ (B.map toDigits).flatten))

-- Grow a run of sevens, then independently replace each triple of sevens.
def H2 : Prop :=
  ∀ A B w : List ℕ, (∀ t ∈ A ++ B, Nat.Prime t) →
    w ≠ [] → (∀ d ∈ w, d = 3737 ∨ d = 7117 ∨ d = 7711) →
    Relation.TransGen Step
      (val ((A.map toDigits).flatten ++ [3,3,3] ++ (B.map toDigits).flatten))
      (val ((A.map toDigits).flatten ++ [3,3,3] ++ (w.map toDigits).flatten ++
        (B.map toDigits).flatten))

-- Arithmetic question about primes in an explicit language of digit strings.
def H3 : Prop :=
  ∀ A B : List ℕ, (∀ t ∈ A ++ B, Nat.Prime t) →
    Nat.Coprime (val ([3,3,3] ++ (B.map toDigits).flatten)) 10 →
    ∃ w : List ℕ, w ≠ [] ∧ (∀ d ∈ w, d = 3737 ∨ d = 7117 ∨ d = 7711) ∧
      Nat.Prime (val ((A.map toDigits).flatten ++ [3,3,3] ++ (w.map toDigits).flatten ++
        (B.map toDigits).flatten))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401163.main := by
  intro access expand primes p hp hm
  obtain ⟨x, path, hx⟩ := access p hp hm
  rcases hx with hprime | ⟨A, B, tokens, unit, rfl⟩
  · exact ⟨x, hprime, path⟩
  · obtain ⟨w, nonempty, alphabet, hq⟩ := primes A B tokens unit
    exact ⟨_, hq, path.trans (expand A B w tokens nonempty alphabet)⟩

end OMA.R_oeis_a401163_R1