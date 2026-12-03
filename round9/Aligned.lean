import Seed
import Finish

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour A401163.RoundEight
namespace A401163.RoundNine

theorem carry_prefix (a : ℕ) : appendThrees (2 : ℕ) a = 7*repdigit a+2 := by
  have z : appendThrees (0 : ℕ) a = repdigit a := by
    rw [decimal_append]
    simp [repdigit, show toDigits 0 = [] by decide]
  have h := scale (0 : ℕ) a
  have j := scale (2 : ℕ) a
  rw [z] at h
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h
  norm_num at j
  omega

theorem seven_columns (a X w r : ℕ) (hw : 7*r = 2*X+w) :
    7*(repdigit a * X+r) = appendThrees (2 : ℕ) a * X+w := by
  rw [carry_prefix]
  calc
    _ = (7*repdigit a)*X + 7*r := by ring
    _ = _ := by rw [hw]; ring

theorem largest_pair {q : ℕ} (hq : Nat.Prime q) (h7 : 7 ≤ q) :
    (7*q).primeFactorsList = [7,q] := by
  symm
  apply List.Perm.eq_of_pairwise' (by simpa using h7) (Nat.primeFactorsList_sorted _).pairwise
  exact Nat.primeFactorsList_unique (by simp)
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · exact hq)

theorem whole_pair {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) :
    Step (7*q) (val (word [7,q])) := by
  have hc : ¬(7*q).Prime := Nat.not_prime_mul (by decide) (by omega)
  refine ⟨[toDigits (7*q)], by simp, ?_, ?_, ?_⟩
  · simpa using Alphabet.legal (n := 7*q) (by omega)
  · exact ⟨toDigits (7*q), by simp, by simpa [decode] using hc⟩
  · simp [image, decode, hc, largest_pair hq h7, word]

theorem close_two {s g q gap : ℕ} (hs : 5 ≤ s) (hg : s+30 ≤ g)
    (path : Relation.TransGen Step (repdigit g) (7*q)) (hq : q.Prime)
    (h7 : 7 ≤ q) (hgap : 40 ≤ gap) :
    Relation.TransGen Step (repdigit s) (prependThrees q gap) := by
  have left := optional_prefix hs hg (path.tail (whole_pair hq h7)) 3
  have start : prependThrees (val (word [7,q])) 3 = after 3337 [q] := by
    rw [prependThrees, canonical [7,q], after]
    simp only [word_cons,
      show word [] = [] by rfl, List.append_nil]
    rfl
  rw [start] at left
  have reset : Relation.TransGen Step 3337 (repdigit 10) := absorb7 [] [] (by decide)
  have right := finish_at_last (t := 0) hq reset (by decide) (by omega : 10+0+30 ≤ gap)
  exact left.trans right

theorem h3_of_seven_columns
    (hits : ∀ N : ℕ, ∃ s g q gap : ℕ, N ≤ s ∧ 5 ≤ s ∧ s+30 ≤ g ∧
      Relation.TransGen Step (repdigit g) (7*q) ∧ q.Prime ∧ 7 ≤ q ∧
      40 ≤ gap ∧ (prependThrees q gap).Prime) : OMA.R_oeis_a401163_R2.H3 := by
  intro N
  obtain ⟨s,g,q,gap,hl,hs,hg,h,hq,h7,hgap,hprime⟩ := hits N
  exact ⟨s,_,hl,hprime,close_two hs hg h hq h7 hgap⟩

#print axioms seven_columns
#print axioms largest_pair
#print axioms close_two
#print axioms h3_of_seven_columns
end A401163.RoundNine
