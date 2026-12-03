import FrozenCursor
import R2
import Conductor

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundThree (repdigit)
namespace A401163.RoundFour

private theorem all_threes (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

theorem prepend_digits (x k : ℕ) :
    toDigits (prependThrees x k) = List.replicate k 3 ++ toDigits x := by
  have hw : word (List.replicate k 3 ++ [x]) = List.replicate k 3 ++ toDigits x := by
    rw [Alphabet.word_append, all_threes, Alphabet.word_cons]
    simp [Alphabet.word]
  change toDigits (val (List.replicate k 3 ++ toDigits x)) = _
  rw [← hw]
  exact canonical _

private theorem seg_canonical (s : List ℕ) (hn : LegalSeg s) (hb : ∀ d ∈ s, d < 10) :
    toDigits (val s) = s := by
  have hc := Nat.digits_ofDigits 10 (by decide) s.reverse
    (fun d hd => hb d (List.mem_reverse.mp hd)) (by
      intro h hz
      have : s.reverse.getLast? = some 0 := by rw [List.getLast?_eq_some_getLast h, hz]
      exact hn.2.1 (by simpa using this))
  simp only [toDigits, val, hc, List.reverse_reverse]

private theorem images_are_words (ss : List (List ℕ)) (hl : ∀ s ∈ ss, LegalSeg s)
    (hb : ∀ s ∈ ss, ∀ d ∈ s, d < 10) : ∃ l, (ss.map image).flatten = word l := by
  induction ss with
  | nil => exact ⟨[], rfl⟩
  | cons s ss ih =>
    obtain ⟨l, he⟩ := ih (fun w hw => hl w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
    by_cases hp : (val s).Prime
    · refine ⟨val s :: l, ?_⟩
      simp [image, hp, he, seg_canonical s (hl s (by simp)) (hb s (by simp))]
    · refine ⟨(val s).primeFactorsList ++ l, ?_⟩
      simp [image, hp, he, word]

/-- Prefixing any number of frozen copies of 3 lifts every actual Step. -/
theorem pad_step (k : ℕ) {x y : ℕ} (e : Step x y) :
    Step (prependThrees x k) (prependThrees y k) := by
  obtain ⟨ss, hf, hl, ⟨s, hs, hc⟩, rfl⟩ := e
  have hb : ∀ w ∈ ss, ∀ d ∈ w, d < 10 := by
    intro w hw d hd
    have hm : d ∈ ss.flatten := List.mem_flatten.mpr ⟨w,hw,hd⟩
    rw [hf] at hm
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using hm)
  obtain ⟨l, he⟩ := images_are_words ss hl hb
  let A := List.replicate k (3 : ℕ)
  have primeA : ∀ p ∈ A, Nat.Prime p := by
    intro p hp
    rw [List.eq_of_mem_replicate hp]
    decide
  refine ⟨A.map toDigits ++ ss, ?_, ?_, ⟨s, List.mem_append_right _ hs, hc⟩, ?_⟩
  · rw [List.flatten_append, hf, prepend_digits]
    exact congrArg (· ++ toDigits x) (all_threes k)
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact legal (primeA p hp).two_le
    · exact hl w h
  · simp only [prependThrees, he, canonical, List.map_append, List.flatten_append,
      keep A primeA, A, all_threes]

theorem pad_path (k : ℕ) {x y : ℕ} (e : Relation.TransGen Step x y) :
    Relation.TransGen Step (prependThrees x k) (prependThrees y k) := by
  induction e with
  | single h => exact Relation.TransGen.single (pad_step k h)
  | tail _ h ih => exact ih.tail (pad_step k h)

private theorem pad_source (s d : ℕ) : prependThrees (repdigit s) d = repdigit (d+s) := by
  have hc : toDigits (repdigit s) = List.replicate s 3 := by
    simpa only [all_threes, repdigit] using canonical (List.replicate s 3)
  change val (List.replicate d 3 ++ toDigits (repdigit s)) = _
  rw [hc]
  simp only [repdigit, List.replicate_add]

private theorem pad_twice (p j d : ℕ) :
    prependThrees (prependThrees p j) d = prependThrees p (d+j) := by
  simp only [prependThrees, show toDigits (val (List.replicate j 3 ++ toDigits p)) =
    List.replicate j 3 ++ toDigits p from prepend_digits p j, List.replicate_add, List.append_assoc]

/-- The local source may even be fixed; unused left padding supplies the unbounded sources in H3. -/
theorem h3_of_padding (s : ℕ)
    (h : ∀ N : ℕ, ∃ p j d : ℕ, N ≤ d ∧
      Relation.TransGen Step (repdigit s) (prependThrees p j) ∧
      (prependThrees p (d+j)).Prime) : OMA.R_oeis_a401163_R2.H3 := by
  intro N
  obtain ⟨p,j,d,hd,e,hprime⟩ := h N
  refine ⟨d+s, prependThrees p (d+j), by omega, hprime, ?_⟩
  have lifted := pad_path d e
  rw [pad_source, pad_twice] at lifted
  exact lifted

#print axioms pad_step
#print axioms pad_path
#print axioms h3_of_padding

end A401163.RoundFour
