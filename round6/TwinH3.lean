import Twin
import R2

open OMA.S_oeis_a401163 Alphabet
namespace A401163.RoundSix

private lemma decimal_left (w : List ℕ) :
    val (w ++ toDigits 335511) = 10^6 * val w + 335511 := by
  rw [show toDigits 335511 = [3,3,5,5,1,1] by decide +kernel]
  simp [val, Nat.ofDigits]
  ring

private lemma decimal_right (w : List ℕ) :
    val (w ++ toDigits 335513) = 10^6 * val w + 335513 := by
  rw [show toDigits 335513 = [3,3,5,5,1,3] by decide +kernel]
  simp [val, Nat.ofDigits]
  ring

theorem reachable_pair (A : List ℕ) (ctx : ∀ p ∈ A, Nat.Prime p) :
    let s := val (word A ++ toDigits 777)
    let u := 10^6 * val (word A) + 335511
    Relation.TransGen Step s u ∧ Relation.TransGen Step s (u+2) := by
  dsimp only
  have hx : ∀ p ∈ A ++ [], Nat.Prime p := by simpa using ctx
  constructor
  · simpa only [A401163.RoundThree.Path, show word [] = [] from rfl, List.append_nil, decimal_left] using path335511 A [] hx
  · simpa only [A401163.RoundThree.Path, show word [] = [] from rfl, List.append_nil, decimal_right, gap_two] using path335513 A [] hx

theorem h3_of_prime_pairs
    (h : ∀ N : ℕ, ∃ k : ℕ, ∃ A : List ℕ, N ≤ k ∧ (∀ p ∈ A, Nat.Prime p) ∧
      Relation.TransGen Step (val (List.replicate k 3)) (val (word A ++ toDigits 777)) ∧
      ((10^6*val (word A)+335511).Prime ∨ (10^6*val (word A)+335513).Prime)) :
    OMA.R_oeis_a401163_R2.H3 := by
  intro N
  obtain ⟨k,A,hk,ctx,src,hit⟩ := h N
  obtain ⟨left,right⟩ := reachable_pair A ctx
  rcases hit with hp | hp
  · exact ⟨k,_,hk,hp,src.trans left⟩
  · rw [gap_two] at hp
    exact ⟨k,_,hk,hp,src.trans right⟩

#print axioms reachable_pair
#print axioms h3_of_prime_pairs
end A401163.RoundSix
