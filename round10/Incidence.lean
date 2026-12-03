import Deficit
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
namespace A401163.RoundTen

/-- The mean threshold is strictly one prime per row, at the exact R2 quantifiers. -/
theorem h3_of_single_counts
    (hcount : ∀ N : ℕ, ∃ (s : ℕ) (rows grid : Finset ℕ) (f : ℕ → ℕ → ℕ),
      N ≤ s ∧ 5 ≤ s ∧
      (∀ w ∈ rows, ∀ a ∈ grid, s+70 ≤ a ∧ 7 ≤ f w a ∧
        Relation.TransGen Step (repdigit (a-40)) (7*f w a)) ∧
      (∀ w ∈ rows, ∀ a ∈ grid, ∀ b ∈ grid, a < b → 40 ≤ b-a ∧
        f w b = prependThrees (f w a) (b-a)) ∧
      rows.card < ∑ w ∈ rows, (grid.filter (fun a => (f w a).Prime)).card) :
    OMA.R_oeis_a401163_R2.H3 := by
  by_contra neg
  obtain ⟨N, atMostOne⟩ := A401163.RoundNine.failure_row neg
  obtain ⟨s, rows, grid, f, hs, hs5, hpath, hgap, hmany⟩ := hcount N
  have each (w : ℕ) (hw : w ∈ rows) :
      (grid.filter (fun a => (f w a).Prime)).card ≤ 1 := by
    have one := atMostOne s hs hs5 (↑grid) (f w) (hpath w hw) (hgap w hw)
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact one (Finset.mem_filter.mp ha) (Finset.mem_filter.mp hb)
  have bound := Finset.sum_le_sum each
  have limit : (∑ w ∈ rows, (grid.filter (fun a => (f w a).Prime)).card) ≤ rows.card := by
    simpa using bound
  exact (Nat.not_lt_of_ge limit) hmany

#print axioms h3_of_single_counts
end A401163.RoundTen
