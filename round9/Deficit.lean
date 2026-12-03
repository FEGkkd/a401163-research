import Reach
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
namespace A401163.RoundNine

theorem failure_cutoff (hn : ¬ OMA.R_oeis_a401163_R2.H3) :
    ∃ N : ℕ, ∀ s ≥ N, ∀ q : ℕ, q.Prime → ¬ Relation.TransGen Step (repdigit s) q := by
  by_contra! h
  apply hn
  intro N
  obtain ⟨s, hs, q, hq, path⟩ := h N
  exact ⟨s, q, hs, hq, path⟩

/-- At most one prime column per aligned row above a cutoff if the literal H3 fails. -/
theorem failure_row (hn : ¬ OMA.R_oeis_a401163_R2.H3) :
    ∃ N : ℕ, ∀ s ≥ N, 5 ≤ s → ∀ (I : Set ℕ) (f : ℕ → ℕ),
      (∀ a ∈ I, s+70 ≤ a ∧ 7 ≤ f a ∧
        Relation.TransGen Step (repdigit (a-40)) (7*f a)) →
      (∀ a ∈ I, ∀ b ∈ I, a < b → 40 ≤ b-a ∧
        f b = prependThrees (f a) (b-a)) →
      ({a | a ∈ I ∧ (f a).Prime} : Set ℕ).Subsingleton := by
  obtain ⟨N, cut⟩ := failure_cutoff hn
  refine ⟨N, ?_⟩
  intro s hN hs I f paths aligned
  have order (a b : ℕ) (ha : a ∈ I ∧ (f a).Prime) (hb : b ∈ I ∧ (f b).Prime) :
      ¬ a < b := by
    intro hab
    obtain ⟨hg, h7, pa⟩ := paths a ha.1
    obtain ⟨gap, eq⟩ := aligned a ha.1 b hb.1 hab
    have last := close_two hs (by omega : s+30 ≤ a-40) pa ha.2 h7 gap
    rw [← eq] at last
    exact cut s hN (f b) hb.2 last
  intro a ha b hb
  exact Nat.le_antisymm (Nat.le_of_not_gt (order b a hb ha))
    (Nat.le_of_not_gt (order a b ha hb))

#print axioms failure_cutoff
#print axioms failure_row
end A401163.RoundNine
