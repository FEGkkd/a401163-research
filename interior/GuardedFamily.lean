import InteriorCells
import ReachableTails

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour A401163.RoundEight
open A401163.Normalize

namespace A401163.Interior

/-- The last 3 guards the cut into q.  The list is the actual tokenization. -/
def guardedTokens (b q : ℕ) := List.replicate b 3 ++ [q,3]

def GuardedReturn (q : ℕ) : Prop :=
  ∃ b t, 8 ≤ b ∧ 5 ≤ t ∧ PrimeWord (guardedTokens b q) ∧
    Relation.TransGen Step (repdigit 6) (val (word (guardedTokens b q))) ∧
    Relation.TransGen Step (val (word (guardedTokens b q))) (repdigit t) ∧
    ∀ d, t+30 ≤ 6*d → Relation.TransGen Step (val (word (guardedTokens b q)))
      (val (word (copies (guardedTokens b q) d)))

private theorem step_then_rt {u v w : ℕ} (e : Step u v) (p : Relation.ReflTransGen Step v w) :
    Relation.TransGen Step u w := by
  induction p with
  | refl => exact .single e
  | tail _ a ih => exact ih.tail a

theorem guarded_family {q : ℕ} (hq : q.Prime) (ex : Exposed [q])
    (D : List ℕ) (hd : toDigits q = D ++ [1]) : GuardedReturn q := by
  obtain ⟨J,hJ⟩ := ex 5 (by decide)
  let b := 8+J
  have wb : val (word (guardedTokens b q)) = cursor b [q,3] := by
    simp only [guardedTokens,word_append,threes_word,cursor]
  have pf : PrimeWord (guardedTokens b q) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rw [List.eq_of_mem_replicate h]
      decide
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact hq
      · decide
  have ea := freeze_path (hJ b (by dsimp [b]; omega)) [3] (by simp; decide)
  have f : after (repdigit 5) [3] = repdigit 6 := by decide
  rw [f,cursor_after] at ea
  change Relation.TransGen Step (repdigit 6) (cursor b [q,3]) at ea
  rw [← wb] at ea
  obtain ⟨x,t,_,ht,edge,rest⟩ := cut_guarded_last_one J q D hd
  have reset : Relation.TransGen Step (val (word (guardedTokens b q))) (repdigit t) := by
    rw [wb]
    exact step_then_rt edge rest
  exact ⟨b,t,by dsimp [b]; omega,ht,pf,ea,reset,multiply_cell ea pf reset ht⟩

private theorem ends_one {q A : ℕ} (pq : q.Prime) (hA : 0 < A) (hm : q % 10^A = 1) :
    ∃ D, toDigits q = D ++ [1] := by
  have h10 : q % 10 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (dvd_pow_self 10 (by omega : A ≠ 0)),hm]
  rcases List.eq_nil_or_concat' (toDigits q) with e | ⟨D,d,e⟩
  · exact False.elim ((legal pq.two_le).1 e)
  · have dl : d < 10 := Nat.digits_lt_base (by decide : 1 < 10)
      (by have h : d ∈ toDigits q := by simp [e]
          simpa [toDigits] using h)
    have v := decode q
    rw [e,Growth.appendVal] at v
    change val D * 10 + d = q at v
    have ed : d = 1 := by omega
    exact ⟨D,ed ▸ e⟩

/-- From a visible prime with any certified precision the very same extracted
atom has a guarded cycle starting from R₆. -/
theorem guarded_family_from_visible {p A : ℕ} (hp : p.Prime) (v : Visible (toDigits p))
    (hA : 0 < A) (hm : p % 10^A = 1) :
    ∃ q, 10^A < q ∧ q % 10^A = 1 ∧ SuffixAtom q ∧ GuardedReturn q := by
  obtain ⟨q,big,modq,atom,ex,_,_⟩ := extract_visible_atom hp v hA hm
  obtain ⟨D,hd⟩ := ends_one atom.1 hA modq
  exact ⟨q,big,modq,atom,guarded_family atom.1 ex D hd⟩

#print axioms guarded_family
#print axioms guarded_family_from_visible

/-- A concrete member of the family needs no external prime-existence input. -/
theorem actual_atom_101 : SuffixAtom 101 ∧ Exposed [101] ∧ GuardedReturn 101 := by
  have pq : Nat.Prime 101 := by decide
  have hv : Visible (toDigits 101) := by
    have good : A401163.Normalization.GoodGroup [3,11,101] := by
      refine ⟨by simp,?_,by decide⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    have e : Step (repdigit 4) (val (word [3,11,101])) := by
      apply A401163.Normalization.step_iff_factor_groups.mpr
      refine ⟨[[3,11,101]],?_,⟨[3,11,101],by simp,by decide⟩,by decide,rfl⟩
      intro g hg
      exact (List.mem_singleton.mp hg) ▸ good
    exact ⟨4,_,Relation.ReflTransGen.single e,[3,1,1],by rw [canonical]; decide⟩
  have atom : SuffixAtom 101 := by
    refine ⟨pq,fun r pr hs => ?_⟩
    obtain ⟨_,hr⟩ := prime_suffix_one (k := 2) pr hs (by decide) (by decide)
    have bd : r < 10^(toDigits r).length := by
      simpa [Growth.enc,Growth.decode] using Growth.bound [r]
    change 3 ≤ (toDigits r).length
    by_contra! h
    have hl : 10^(toDigits r).length ≤ 10^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ex : Exposed [101] := (exposed_iff_visible (B := [101])
    (by simpa [PrimeWord] using pq)).mpr (by simpa [word] using hv)
  exact ⟨atom,ex,guarded_family pq ex [1,0] (by decide)⟩

#print axioms actual_atom_101

end A401163.Interior
