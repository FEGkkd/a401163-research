import SuffixLift
import SuffixAtoms
import AtomColumn
import TerminalRotation

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour A401163.Normalize

namespace A401163.Interior

theorem rotate_visible_prime {q B : ℕ} (visible : Visible (toDigits q))
    (pq : q.Prime) (unit : Nat.Coprime 10 q) (size : q ≤ B) (n K : ℕ) (hn : 5 ≤ n) :
    ∃ a m, K < a ∧ 1 < m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → B < p) ∧
      Relation.TransGen Step (repdigit n) (cursor a [q]) ∧
      Step (cursor a [q]) (val (word (q :: m.primeFactorsList))) := by
  have exposed : Exposed [q] := (exposed_iff_visible (B := [q])
    (by simpa [PrimeWord] using pq)).mpr (by simpa [word] using visible)
  obtain ⟨J,hJ⟩ := exposed n hn
  obtain ⟨a,m,ak,hm,_,rough,edge⟩ := prime_rotation_step pq unit size (max J K)
  refine ⟨a,m,by omega,hm,rough,hJ a (by omega),?_⟩
  simpa only [cursor,word_cons,show word [] = [] from rfl,List.append_nil] using edge

/-- Apply the cutoff to the actual decimal suffix of the old terminal prime.
Only the source of unbounded precision is supplied by the earlier paper theorem. -/
theorem extract_visible_atom {p A : ℕ} (hp : p.Prime) (v : Visible (toDigits p))
    (hA : 0 < A) (hmod : p % 10^A = 1) :
    ∃ q, 10^A < q ∧ q % 10^A = 1 ∧ SuffixAtom q ∧ Exposed [q] ∧
      (∀ n, ¬ Relation.TransGen Step n q) ∧
      (37 < q → ∀ k j, ¬ Step (repdigit k) (prependThrees q j)) := by
  obtain ⟨q,hs,ha⟩ := prime_has_suffix_atom hp
  obtain ⟨hq,large⟩ := prime_suffix_one ha.1 hs hA hmod
  obtain ⟨D,hD⟩ := hs
  rw [hD] at v
  have hv := visible_suffix v
  have he : Exposed [q] := (exposed_iff_visible (B := [q])
    (by simpa [PrimeWord] using ha.1)).mpr (by simpa [word] using hv)
  exact ⟨q,large,hq,ha,he,fun _ => no_path_to_atom ha,
    fun h k j => no_pure_step_to_atom_column ha h k j⟩

end A401163.Interior
