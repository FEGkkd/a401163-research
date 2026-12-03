import SuffixLift

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
open A401163.Normalization A401163.Normalize A401163.RoundEight

namespace A401163.Interior

/-- Ordered tokens of k consecutive copies, including the empty word. -/
def copies (B : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => copies B k ++ B

private theorem rep_digs (n : ℕ) : toDigits (repdigit n) = List.replicate n 3 := by
  simpa only [threes_word,repdigit] using canonical (List.replicate n (3:ℕ))

private theorem follow_rt {a b c : ℕ} (p : Relation.TransGen Step a b)
    (h : Relation.ReflTransGen Step b c) : Relation.TransGen Step a c := by
  induction h with
  | refl => exact p
  | tail _ h ih => exact ih.tail h

private theorem freeze_rt {a b : ℕ} (h : Relation.ReflTransGen Step a b)
    (B : List ℕ) (hp : PrimeWord B) :
    Relation.ReflTransGen Step (after a B) (after b B) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (freeze_step e B hp)

/-- Emit the rightmost copy first and keep it frozen while emitting the others. -/
theorem emit_copies {s : ℕ} {B : List ℕ} (p : Relation.TransGen Step (repdigit s) (val (word B)))
    (hb : PrimeWord B) (k : ℕ) :
    Relation.ReflTransGen Step (repdigit (s*k)) (val (word (copies B k))) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have fst := pad_path (s*k) p
    have src : prependThrees (repdigit s) (s*k) = repdigit (s*(k+1)) := by
      change val (List.replicate (s*k) 3 ++ toDigits (repdigit s)) =
        val (List.replicate (s*(k+1)) 3)
      rw [rep_digs,Nat.mul_succ,List.replicate_add]
    have dst : prependThrees (val (word B)) (s*k) = after (repdigit (s*k)) B := by
      simp only [prependThrees,canonical,after,rep_digs]
    rw [src,dst] at fst
    have rest := freeze_rt ih B hb
    simpa only [after,canonical,copies,word_append] using fst.to_reflTransGen.trans rest

/-- A resettable cell grows to any sufficiently long string of its own copies. -/
theorem multiply_cell {s t : ℕ} {B : List ℕ}
    (emit : Relation.TransGen Step (repdigit s) (val (word B))) (hb : PrimeWord B)
    (reset : Relation.TransGen Step (val (word B)) (repdigit t))
    (ht : 5 ≤ t) (d : ℕ) (hd : t+30 ≤ s*d) :
    Relation.TransGen Step (val (word B)) (val (word (copies B d))) :=
  follow_rt (reset.trans (conductor ht hd)) (emit_copies emit hb d)

private theorem guarded_edge (x : ℕ) (hx : 2 ≤ x) :
    Step (val (word [33,x,13])) (val (word ([3,11] ++ x.primeFactorsList ++ [13]))) := by
  apply step_iff_factor_groups.mpr
  let G : List (List ℕ) := [[3,11],x.primeFactorsList,[13]]
  have xn : x ≠ 0 := by omega
  refine ⟨G,?_,⟨[3,11],by simp [G],by decide⟩,?_,?_⟩
  · intro g hg
    simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · refine ⟨by simp,?_,by decide⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> decide
    · exact ⟨(Nat.primeFactorsList_ne_nil _).mpr hx,
        fun p hp => Nat.prime_of_mem_primeFactorsList hp,Nat.primeFactorsList_sorted _⟩
    · refine ⟨by simp,?_,by decide⟩
      intro r hr
      have h : r = 13 := by simpa using hr
      subst r
      decide
  · simp [G,Nat.prod_primeFactorsList xn]
  · simp [G]

/-- The cut before the last 1 of q and the guard 3 produces the token 13.
The 33 segment ensures actual activity, regardless of the raw prefix of q. -/
theorem cut_guarded_last_one (m q : ℕ) (D : List ℕ) (hd : toDigits q = D ++ [1]) :
    ∃ x t, toDigits x = List.replicate (m+1) 3 ++ D ∧ 5 ≤ t ∧
      Step (cursor (8+m) [q,3]) (cursor 5 ([3,11] ++ x.primeFactorsList ++ [13])) ∧
      Relation.ReflTransGen Step (cursor 5 ([3,11] ++ x.primeFactorsList ++ [13])) (repdigit t) := by
  let X := List.replicate (m+1) 3 ++ D
  let x := val X
  have eqX : X = 3 :: (List.replicate m 3 ++ D) := by simp [X,List.replicate_succ]
  have hx : 2 ≤ x := by
    change 2 ≤ val X
    rw [eqX,show (3 :: (List.replicate m 3 ++ D)) = [3] ++ (List.replicate m 3 ++ D) from rfl,Growth.appendVal]
    change 2 ≤ 3*10^_ + _
    have : 0 < 10^(List.replicate m 3 ++ D).length := by positivity
    omega
  have dx : toDigits x = X := by
    apply digits_of_segment
    · refine ⟨by simp [eqX],by simp [eqX],by change x ≠ 1; omega⟩
    · intro d hh
      rcases List.mem_append.mp hh with hh | hh
      · rw [List.eq_of_mem_replicate hh]; decide
      · have e : d ∈ toDigits q := hd ▸ List.mem_append_left _ hh
        exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using e)
  let T : List ℕ := [3,11] ++ x.primeFactorsList ++ [13]
  have tp : PrimeWord T := by
    intro r hr
    simp only [T,List.append_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl | rfl) | h | rfl
    · decide
    · decide
    · exact Nat.prime_of_mem_primeFactorsList h
    · decide
  obtain ⟨t,ht,rt⟩ := normalize_tail 5 T (by decide) tp
  have cut := pad_step 5 (guarded_edge x hx)
  have hs : cursor (8+m) [q,3] = prependThrees (val (word [33,x,13])) 5 := by
    have hlen : 8+m = (5+2)+(m+1) := by omega
    unfold prependThrees
    rw [canonical [33,x,13]]
    simp only [cursor,word_cons,show word [] = [] from rfl,
      List.append_nil,hlen,List.replicate_add,hd,dx,X,show toDigits 33 = [3,3] by decide,
      show toDigits 13 = [1,3] by decide,show toDigits 3 = [3] by decide,
      List.append_assoc]
    rfl
  refine ⟨x,t,dx,ht,?_,rt⟩
  rw [hs]
  simpa only [prependThrees,canonical,cursor] using cut

#print axioms emit_copies
#print axioms multiply_cell
#print axioms cut_guarded_last_one

end A401163.Interior
