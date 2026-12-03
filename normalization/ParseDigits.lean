import Sweep

open OMA.S_oeis_a401163 Alphabet

namespace A401163.Normalize

/-- A decimal head followed by a run of zeros. The head is at most 19. -/
structure Piece where
  head : ℕ
  zeros : ℕ

def Piece.num (p : Piece) := 10 ^ p.zeros * p.head

def Piece.good (p : Piece) := 0 < p.head ∧ p.head ≤ 19 ∧ p.head % 10 ≠ 0 ∧ 2 ≤ p.num

private def atomWord (as : List Piece) :=
  (as.map fun p => [p.head] ++ List.replicate p.zeros 0).flatten

private theorem digits_num {p : Piece} (hp : 0 < p.head) :
    toDigits p.num = toDigits p.head ++ List.replicate p.zeros 0 := by
  simp only [Piece.num, toDigits, Nat.digits_base_pow_mul (b := 10) (by decide) hp,
    List.reverse_append, List.reverse_replicate]

private theorem digit_single {a : ℕ} (h : 0 < a ∧ a < 10) : toDigits a = [a] := by
  simp [toDigits, Nat.digits_of_lt 10 a (by omega) h.2]

private theorem digit_pair {a : ℕ} (h : 0 < a ∧ a < 10) : toDigits (10+a) = [1,a] := by
  obtain ⟨h₁,h₂⟩ := h
  interval_cases a <;> decide

private theorem atoms (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    ∃ j as, ds = List.replicate j 0 ++ atomWord as ∧
      ∀ a ∈ as, 0 < a.head ∧ a.head < 10 := by
  induction ds with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons d ds ih =>
    obtain ⟨j, as, hj, has⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hd : d = 0
    · subst d
      exact ⟨j+1, as, by rw [List.replicate_succ, List.cons_append, ← hj], has⟩
    · refine ⟨0, ⟨d,j⟩ :: as, ?_, ?_⟩
      · simpa only [List.replicate_zero, List.nil_append, atomWord, List.map_cons,
          List.flatten_cons, List.cons_append, List.append_assoc] using congrArg (d :: ·) hj
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨Nat.pos_of_ne_zero hd,h _ (by simp)⟩
        · exact has _ ha

private theorem groupAtoms (as : List Piece) (ha : ∀ a ∈ as, 0 < a.head ∧ a.head < 10) :
    ∃ ps : List Piece, ∃ t : Bool, (∀ p ∈ ps, p.good) ∧
       atomWord as = word (ps.map Piece.num) ++ (if t then [1] else []) := by
  cases as with
  | nil => exact ⟨[], false, by simp, rfl⟩
  | cons a as =>
    have ha0 := ha a (by simp)
    by_cases h1 : a.head = 1 ∧ a.zeros = 0
    · cases as with
      | nil => exact ⟨[], true, by simp, by simp [atomWord,h1.1,h1.2,word]⟩
      | cons b bs =>
        have hb := ha b (by simp)
        obtain ⟨ps,t,hps,ht⟩ := groupAtoms bs (fun p hp => ha p (by simp [hp]))
        let c : Piece := ⟨10+b.head,b.zeros⟩
        have hcg : c.good := by
          have hpow : 0 < 10^b.zeros := by positivity
          dsimp [Piece.good,Piece.num,c]
          refine ⟨by omega,by omega,by omega,?_⟩
          nlinarith
        refine ⟨c::ps,t,by simpa only [List.forall_mem_cons] using And.intro hcg hps,?_⟩
        have hc := digits_num (p := c) hcg.1
        simp only [atomWord, List.map_cons, List.flatten_cons, h1.1,h1.2,
          List.replicate_zero, List.cons_append, List.nil_append,
          word_cons, hc, c, digit_pair hb, List.append_assoc] at ht ⊢
        exact congrArg (fun l => 1 :: b.head :: (List.replicate b.zeros 0 ++ l)) ht
    · obtain ⟨ps,t,hps,ht⟩ := groupAtoms as (fun p hp => ha p (by simp [hp]))
      have hpow : 0 < 10^a.zeros := by positivity
      have hag : a.good := by
        refine ⟨ha0.1,by omega,by omega,?_⟩
        dsimp [Piece.num]
        by_cases hz : a.zeros = 0
        · simp [hz]; omega
        · cases he : a.zeros with
          | zero => contradiction
          | succ j =>
            rw [pow_succ]
            have hj : 0 < 10^j := by positivity
            exact le_trans (by omega : 2 ≤ 10^j * 10) (by simpa using Nat.mul_le_mul_left (10^j * 10) ha0.1)
      refine ⟨a::ps,t,by simpa only [List.forall_mem_cons] using And.intro hag hps,?_⟩
      simp only [atomWord, List.map_cons, List.flatten_cons, word_cons, digits_num ha0.1,
        digit_single ha0, List.append_assoc] at ht ⊢
      exact congrArg (fun l => [a.head] ++ (List.replicate a.zeros 0 ++ l)) ht
termination_by as.length

/-- Left-to-right parsing leaves only one possible unpaired digit, a final one. -/
theorem parse_digits (s : ℕ) (hs : 2 ≤ s) :
    ∃ ps : List Piece, ∃ t : Bool, (∀ p ∈ ps, p.good) ∧
      toDigits s = word (ps.map Piece.num) ++ (if t then [1] else []) := by
  have hd : ∀ d ∈ toDigits s, d < 10 := by
    intro d h
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)
  obtain ⟨j,as,h,ha⟩ := atoms (toDigits s) hd
  have hz : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have hh := (legal hs).2.1
      rw [h, List.replicate_succ] at hh
      simp at hh
  subst j
  simp only [List.replicate_zero,List.nil_append] at h
  rw [h]
  exact groupAtoms as ha

theorem val_append_one (l : List ℕ) : val (l ++ [1]) = 1 + 10 * val l := by
  simp [val,List.reverse_append,Nat.ofDigits]

theorem ordinary_parse {s : ℕ} (hs : 2 ≤ s) (he : s % 10 ≠ 1) :
    ∃ ps : List Piece, (∀ p ∈ ps, p.good) ∧ toDigits s = word (ps.map Piece.num) := by
  obtain ⟨ps,t,hps,ht⟩ := parse_digits s hs
  cases t with
  | false => exact ⟨ps,hps,by simpa using ht⟩
  | true =>
    simp only [↓reduceIte] at ht
    have hv := congrArg val ht
    rw [Alphabet.decode, val_append_one] at hv
    omega

end A401163.Normalize
