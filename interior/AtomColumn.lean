import H3InverseRepunit
import SuffixAtoms
import Padding

open OMA.S_oeis_a401163 Alphabet
open A401163.Normalization A401163.RoundThree A401163.RoundFour

namespace A401163.Interior

private theorem ones_digits (j : ℕ) : toDigits (ones j) = List.replicate j 1 := by
  have hw : word (List.replicate j 1) = List.replicate j 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ,word_cons,show toDigits 1 = [1] by decide,ih]
  simpa only [ones,hw] using canonical (List.replicate j 1)

/-- No sufficiently large suffix atom can occur after a pure prefix in a
one-step output from any pure source, independently of its residue. -/
theorem no_pure_step_to_atom_column {q : ℕ} (atom : SuffixAtom q)
    (large : 37 < q) (k j : ℕ) :
    ¬ Step (repdigit k) (prependThrees q j) := by
  intro step
  obtain ⟨G, good, active, src, tgt⟩ := step_iff_factor_groups.mp step
  have dr : toDigits (repdigit k) = List.replicate k 3 := by
    simpa [prependThrees, repdigit, show toDigits 0 = [] by decide] using prepend_digits 0 k
  have source : word (G.map List.prod) = List.replicate k 3 :=
    (canonical _).symm.trans ((congrArg toDigits src).symm.trans dr)
  have digits : List.replicate j 3 ++ toDigits q = word G.flatten :=
    (prepend_digits q j).symm.trans ((congrArg toDigits tgt).trans (canonical _))
  rcases List.eq_nil_or_concat' G.flatten with hnil | ⟨T,r,ends⟩
  · obtain ⟨g,hg,hl⟩ := active
    have gn := (good g hg).1
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil g gn
    have hmem : x ∈ G.flatten := List.mem_flatten.mpr ⟨g,hg,hx⟩
    simp [hnil] at hmem
  · have hm : r ∈ G.flatten := by simp [ends]
    obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp hm
    have prime := (good g hg).2.1 r hr
    have he : List.replicate j 3 ++ toDigits q = word T ++ toDigits r := by
      simpa [ends, word_append, word] using digits
    obtain ⟨c,hc⟩ := last_prime_covers_atom atom prime he
    have both : (word T ++ c) ++ toDigits q = List.replicate j 3 ++ toDigits q := by
      simpa only [hc,List.append_assoc] using he.symm
    have cut : word T ++ c = List.replicate j 3 := by
      have cancel (s a b : List ℕ) (e : s ++ a = s ++ b) : a = b := by
        induction s with
        | nil => exact e
        | cons x s ih => exact ih (List.cons.inj e).2
      have rev := congrArg List.reverse both
      simp only [List.reverse_append] at rev
      have eq := cancel _ _ _ rev
      simpa only [List.reverse_append,List.reverse_reverse] using congrArg List.reverse eq
    have prior : word T = List.replicate (word T).length 3 :=
      List.eq_replicate_of_mem (fun d hd =>
        List.eq_of_mem_replicate (cut ▸ List.mem_append_left c hd))
    have extra : c = List.replicate c.length 3 :=
      List.eq_replicate_of_mem (fun d hd =>
        List.eq_of_mem_replicate (cut ▸ List.mem_append_right (word T) hd))
    obtain ⟨_,s,hs,hq⟩ := pure_source_uncut_suffix good source ends prior
      (hc.trans (congrArg (· ++ toDigits q) extra)) large
    have big : 2 < s := by
      by_contra! small
      interval_cases s <;> norm_num [show ones 0 = 0 by decide, show ones 1 = 1 by decide,
        show ones 2 = 11 by decide] at hq <;> omega
    obtain ⟨v,hv⟩ : ∃ v, s = v+2 := ⟨s-2,by omega⟩
    have d11 : toDigits 11 = [1,1] := by decide
    have suffix : DigitSuffix 11 q := by
      refine ⟨List.replicate v 1, ?_⟩
      rw [hq,ones_digits,hv,List.replicate_add,d11] <;> rfl
    have bound := atom.2 11 (by decide) suffix
    rw [hq,ones_digits,List.length_replicate,d11] at bound
    change s ≤ 2 at bound
    omega

#print axioms no_pure_step_to_atom_column

end A401163.Interior
