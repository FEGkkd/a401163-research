import ActiveStart
import PrefixEight
import ParseTail
import R2

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

/-- Every eligible prime has a positive-length path either to a prime or to a pure run. -/
theorem checked_normalization : OMA.R_oeis_a401163_R2.H1 := by
  intro p hp hs
  obtain ⟨x, hx, hit⟩ := checked_active p hp hs
  rcases hit with hprime | ⟨A, B, hAB, hu, rfl⟩
  · exact ⟨x, hx, Or.inl hprime⟩
  · obtain ⟨T, hT, eight⟩ := active_to_eight A B hAB hu
    obtain ⟨k, hk, finish⟩ := A401163.Normalize.normalize_tail 8 T (by decide) hT
    have join {a b c : ℕ} (u : Relation.TransGen Step a b)
        (v : Relation.ReflTransGen Step b c) : Relation.TransGen Step a c := by
      induction v with
      | refl => exact u
      | tail _ edge ih => exact ih.tail edge
    exact ⟨repdigit k, join (hx.trans eight) finish, Or.inr ⟨k, hk, rfl⟩⟩

/-- The remaining assumption is exactly the archived R2.H3, with unbounded source length. -/
theorem original_of_h3 : OMA.R_oeis_a401163_R2.H3 → type_of% @OMA.S_oeis_a401163.main :=
  OMA.R_oeis_a401163_R2.main checked_normalization (fun _ _ hn hm => conductor hn hm)

#print axioms checked_normalization
#print axioms original_of_h3

end A401163.Normalization
