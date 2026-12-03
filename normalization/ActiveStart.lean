import ActiveClassify
import DecimalUnits

namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

theorem composite_or_prime_to_active {n : ℕ} (hn : 2 ≤ n) : Hits n :=
  hits_of_large_classification (10^2000+2) 1000 (by norm_num) large_classification hn

theorem checked_active : OMA.R_oeis_a401163_R1.H1 := by
  intro p hp start
  obtain ⟨m,first⟩ := start
  have hu := eligible_prime_units hp ⟨m,first⟩
  have m2 : 2 ≤ m := (hp.two_le.trans (Growth.step_lt first).le)
  obtain ⟨x,rest,hx⟩ := composite_or_prime_to_active m2
  have path := Relation.TransGen.head' first rest
  refine ⟨x,path,?_⟩
  rcases hx with h | ⟨A,B,h,e⟩
  · exact Or.inl h
  · have xu := path_units rest (step_units first hu)
    exact Or.inr ⟨A,B,h,active_tail_units A B (e ▸ xu),e⟩

#print axioms checked_active
end A401163.Normalization
