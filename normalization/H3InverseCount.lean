import H3InverseDepth

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree
namespace A401163.Normalization

private structure Pool where
  ready : List (List ℕ)
  wait : List (List ℕ)
  more : List (List ℕ)

private def bump : List ℕ → List ℕ
  | [] => []
  | h :: t => (h+1) :: t

/- A singleton costs one position. Opening a longer chunk costs three;
each additional source digit costs one. The auxiliary lists implement these
costs without estimating any overlaps between distinct cut sequences. -/
private def pool : ℕ → Pool
  | 0 => ⟨[[]],[],[]⟩
  | n+1 =>
    let p := pool n
    ⟨[] :: (p.ready.map (1 :: ·) ++ p.wait), p.more,
      p.ready.map (2 :: ·) ++ p.more.map bump⟩

private def cost (m : ℕ) : ℕ := if m=1 then 1 else m+1

private theorem long_more {t : List ℕ} {n : ℕ} (h : t ∈ (pool n).ready) (e : ℕ) :
    (2+e)::t ∈ (pool (n+1+e)).more := by
  induction e with
  | zero => exact List.mem_append_left _ (List.mem_map.mpr ⟨t,h,rfl⟩)
  | succ e ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(2+e)::t,ih,rfl⟩)

private theorem long_ready {t : List ℕ} {n : ℕ} (h : t ∈ (pool n).ready) (e : ℕ) :
    (2+e)::t ∈ (pool (n+((2+e)+1))).ready := by
  rw [show n+((2+e)+1) = (n+1+e)+1+1 by omega]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (long_more h e))

private theorem cover (w : List ℕ) (pos : ∀ m ∈ w, 0 < m) (L : ℕ)
    (h : (w.map cost).sum ≤ L) : w ∈ (pool L).ready := by
  induction w generalizing L with
  | nil => cases L <;> exact List.mem_cons_self
  | cons m t ih =>
    have hm := pos m (by simp)
    simp only [List.map_cons,List.sum_cons] at h
    let n := L-cost m
    have eq : L = n + cost m := by dsimp [n]; omega
    have htail := ih (fun v hv => pos v (by simp [hv])) n (by dsimp [n]; omega)
    rw [eq]
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,htail,rfl⟩))
      | succ e =>
        have eqm : e+1+1 = 2+e := by omega
        rw [eqm]
        simpa only [cost,if_neg (show ¬ 2+e=1 by omega)] using long_ready htail e

private theorem pool_size (L : ℕ) :
    ((pool L).ready.length : ℚ) ≤ 20*(9/5 : ℚ)^L ∧
    ((pool L).wait.length : ℚ) ≤ 14*(9/5 : ℚ)^L ∧
    ((pool L).more.length : ℚ) ≤ 25*(9/5 : ℚ)^L := by
  induction L with
  | zero => norm_num [pool]
  | succ L ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    have pos : 1 ≤ (9/5 : ℚ)^L := one_le_pow₀ (by norm_num)
    simp only [pool,List.length_cons,List.length_append,List.length_map,Nat.cast_add,
      Nat.cast_one,pow_succ]
    constructor
    · linarith
    · constructor <;> linarith

private def render (w : List ℕ) := val ((w.map (fun j => image (List.replicate j 3))).flatten)

private theorem result_digits (ss : List (List ℕ))
    (hl : ∀ s ∈ ss, LegalSeg s) (hd : ∀ s ∈ ss, ∀ d ∈ s, d < 10) :
    toDigits (val (ss.map image).flatten) = (ss.map image).flatten := by
  let fs := ss.flatMap (fun s => (val s).primeFactorsList)
  have e : (ss.map image).flatten = word fs := by
    dsimp only [fs]
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,word_append]
      rw [image_eq_factor_word (hl s (by simp)) (hd s (by simp)),
        ih (fun v hv => hl v (by simp [hv])) (fun v hv => hd v (by simp [hv]))]
  rw [e,canonical]

private theorem pure_digits (k : ℕ) : toDigits (repdigit k) = List.replicate k 3 := by
  have h : ∀ n, word (List.replicate n 3) = List.replicate n 3 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,word_cons,show toDigits 3 = [3] by decide,ih]
  simpa only [h,repdigit] using Alphabet.canonical (List.replicate k 3)

private theorem weight_sum_le (ss : List (List ℕ))
    (h : ∀ s ∈ ss, cost s.length ≤ (image s).length) :
    ((ss.map List.length).map cost).sum ≤ (ss.map image).flatten.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simpa only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append] using
      Nat.add_le_add (h s (by simp)) (ih (fun x hx => h x (by simp [hx])))

private def firstPool (L : ℕ) := (pool L).ready.map render

private theorem first_mem {k y L : ℕ} (step : Step (repdigit k) y)
    (height : (toDigits y).length ≤ L) : y ∈ firstPool L := by
  obtain ⟨ss,src,hl,_,rfl⟩ := step
  rw [pure_digits] at src
  have allThree {s : List ℕ} (hs : s ∈ ss) (d : ℕ) (hd : d ∈ s) : d = 3 :=
    List.eq_of_mem_replicate (src ▸ List.mem_flatten.mpr ⟨s,hs,hd⟩)
  have isrep (s : List ℕ) (hs : s ∈ ss) : s = List.replicate s.length 3 :=
    List.eq_replicate_of_mem (allThree hs)
  have fd : ∀ s ∈ ss, ∀ d ∈ s, d < 10 := fun _ hs d hd => allThree hs d hd ▸ (by decide)
  rw [result_digits ss hl fd] at height
  apply List.mem_map.mpr
  refine ⟨ss.map List.length, cover _ ?_ _ ((weight_sum_le _ ?_).trans height),?_⟩
  · intro j hj
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    exact List.length_pos_iff.mpr (hl _ hs).1
  · intro s hs
    have hpos := List.length_pos_iff.mpr (hl _ hs).1
    by_cases he : s.length = 1
    · have es : s = [3] := (isrep s hs).trans (by rw [he]; rfl)
      rw [es]
      decide
    · have e := image_eq_factor_word (hl _ hs) (fd _ hs)
      rw [e,cost,if_neg he]
      have value : val s = repdigit s.length := congrArg val (isrep s hs)
      rw [value]
      exact composite_pure_chunk_cost _ (by omega)
  · unfold render
    congr 2
    rw [List.map_map]
    exact List.map_congr_left (fun s hs => congrArg image (isrep s hs).symm)

/-- A cardinal bound on actual one-step endpoints, with arbitrary pure sources. -/
theorem one_step_endpoint_count (L : ℕ) (E : Finset ℕ)
    (h : ∀ y ∈ E, (toDigits y).length ≤ L ∧ ∃ k, Step (repdigit k) y) :
    (E.card : ℚ) ≤ 20 * (9/5 : ℚ)^L := by
  have sub : E ⊆ (firstPool L).toFinset := by
    intro y hy
    obtain ⟨l,k,s⟩ := h _ hy
    exact List.mem_toFinset.mpr (first_mem s l)
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp only [firstPool,List.length_map] at bound
  exact le_trans (by exact_mod_cast bound) (pool_size L).1

#print axioms one_step_endpoint_count

private def prependDigit (d : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[d]]
  | s::ss => (d::s)::ss

/-- Every bit either introduces a cut or extends the existing first piece.
Duplicate or illegal partitions are harmless for the upper estimate. -/
private def masks : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | d :: t =>
    let M := masks t
    M.map ([d] :: ·) ++ M.map (prependDigit d)

private theorem masks_size (d : List ℕ) : (masks d).length = 2^d.length := by
  induction d with
  | nil => rfl
  | cons d t ih => simp [masks,ih,pow_succ, Nat.mul_two]

private theorem in_masks (d : List ℕ) (ss : List (List ℕ)) (nonempty : ∀ s ∈ ss, s ≠ [])
    (src : ss.flatten = d) : ss ∈ masks d := by
  induction d generalizing ss with
  | nil =>
    cases ss with
    | nil => exact List.mem_cons_self
    | cons s ss =>
      have hs := nonempty s (by simp)
      simp [hs] at src
  | cons a ds ih =>
    cases ss with
    | nil => simp at src
    | cons s ss =>
      cases s with
      | nil => exact False.elim (nonempty [] (by simp) rfl)
      | cons b bs =>
        change b :: (bs ++ ss.flatten) = a :: ds at src
        obtain ⟨rfl,rem⟩ := List.cons.inj src
        cases bs with
        | nil =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨ss, ih ss (fun s hs => nonempty s (by simp [hs])) rem,rfl⟩
        | cons c cs =>
          apply List.mem_append_right
          apply List.mem_map.mpr
          refine ⟨(c::cs)::ss,ih _ ?_ rem,rfl⟩
          intro s hs
          rcases List.mem_cons.mp hs with rfl | h
          · simp
          · exact nonempty s (by simp [h])

private def nextAt (L n : ℕ) : List ℕ :=
  if (toDigits n).length ≤ L then
    (masks (toDigits n)).map (fun ss => val (ss.map image).flatten)
  else []

private theorem nextAt_size (L n : ℕ) : (nextAt L n).length ≤ 2^L := by
  unfold nextAt
  split_ifs with h
  · simpa only [List.length_map,masks_size] using Nat.pow_le_pow_right (by decide : 0 < 2) h
  · simp

private theorem nextAt_mem {x y L : ℕ} (h : Step x y) (height : (toDigits x).length ≤ L) :
    y ∈ nextAt L x := by
  obtain ⟨ss,src,hl,_,rfl⟩ := h
  simp only [nextAt,if_pos height,List.mem_map]
  exact ⟨ss,in_masks _ _ (fun s hs => (hl s hs).1) src,rfl⟩

private theorem step_length {x y : ℕ} (h : Step x y) : (toDigits x).length ≤ (toDigits y).length := by
  obtain ⟨ss,src,hl,_,rfl⟩ := h
  have hd {s} (hs : s ∈ ss) (d : ℕ) (hm : d ∈ s) : d < 10 := by
    have mem : d ∈ toDigits x := src ▸ List.mem_flatten.mpr ⟨s,hs,hm⟩
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using mem)
  rw [← src,result_digits ss hl (fun _ => hd)]
  exact (Growth.combine ss hl).1

private theorem expand_size (P : List ℕ) (L : ℕ) :
    (P.flatMap (nextAt L)).length ≤ P.length * 2^L := by
  induction P with
  | nil => simp
  | cons x P ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have h := nextAt_size L x
    omega

/-- Positive paths of at most three steps in the original transition relation
with an arbitrary pure-three source length. -/
def WithinThree (y : ℕ) : Prop := ∃ k : ℕ,
  Step (repdigit k) y ∨
  (∃ u, Step (repdigit k) u ∧ Step u y) ∨
  (∃ u v, Step (repdigit k) u ∧ Step u v ∧ Step v y)

/-- Count all integer endpoints of height L after one, two or three steps,
without constraints on splitting across the digit boundaries of the target. -/
theorem three_step_endpoint_count (L : ℕ) (E : Finset ℕ)
    (he : ∀ y ∈ E, (toDigits y).length ≤ L ∧ WithinThree y) :
    (E.card : ℚ) ≤ 60 * (36/5 : ℚ)^L := by
  let F := firstPool L
  let B := F.flatMap (nextAt L)
  let C := B.flatMap (nextAt L)
  have sub : E ⊆ (F++B++C).toFinset := by
    intro y hy
    obtain ⟨height,k,path⟩ := he y hy
    apply List.mem_toFinset.mpr
    simp only [List.mem_append]
    rcases path with h | ⟨u,a,b⟩ | ⟨u,v,a,b,c⟩
    · exact Or.inl (Or.inl (first_mem h height))
    · have length := (step_length b).trans height
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨u,first_mem a length,nextAt_mem b length⟩))
    · have lv := (step_length c).trans height
      have lu := (step_length b).trans lv
      have vb : v ∈ B := List.mem_flatMap.mpr ⟨u,first_mem a lu,nextAt_mem b lu⟩
      exact Or.inr (List.mem_flatMap.mpr ⟨v,vb,nextAt_mem c lv⟩)
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp only [List.length_append] at bound
  have nB : B.length ≤ F.length*2^L := expand_size _ _
  have nC : C.length ≤ (F.length*2^L)*2^L :=
    (expand_size _ _).trans (Nat.mul_le_mul_right _ nB)
  have nF : (F.length : ℚ) ≤ 20*(9/5 : ℚ)^L := by
    simpa only [F,firstPool,List.length_map] using (pool_size L).1
  have sum : E.card ≤ F.length + F.length*2^L + F.length*2^L*2^L := by omega
  have qsum : (E.card : ℚ) ≤ F.length + F.length*(2:ℚ)^L + F.length*(2:ℚ)^L*(2:ℚ)^L := by
    exact_mod_cast sum
  have one : 1 ≤ (2:ℚ)^L := one_le_pow₀ (by norm_num)
  have hh : (F.length : ℚ) ≤ F.length*(2:ℚ)^L := by
    simpa using mul_le_mul_of_nonneg_left one (show (0:ℚ) ≤ F.length by positivity)
  have hh2 : F.length*(2:ℚ)^L ≤ F.length*(2:ℚ)^L*(2:ℚ)^L := by
    simpa using mul_le_mul_of_nonneg_left one (show 0 ≤ F.length*(2:ℚ)^L by positivity)
  calc
    (E.card : ℚ) ≤ 3*(F.length*(2:ℚ)^L*(2:ℚ)^L) := by linarith
    _ ≤ 3*((20*(9/5:ℚ)^L)*(2:ℚ)^L*(2:ℚ)^L) := by gcongr
    _ = 60*(36/5 : ℚ)^L := by
      rw [show (36/5 : ℚ) = 9/5*2*2 by norm_num, mul_pow,mul_pow]
      ring

#print axioms three_step_endpoint_count

end A401163.Normalization
