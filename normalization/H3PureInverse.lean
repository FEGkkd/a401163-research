import FactorGroups
import Conductor

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

private theorem digit_multiple (ds : List ℕ) (hu : ∀ d ∈ ds, 3 ∣ d) : 3 ∣ val ds := by
  induction ds with
  | nil => exact dvd_zero _
  | cons d ds ih =>
    change 3 ∣ val ([d] ++ ds)
    rw [Growth.appendVal, show val [d] = d by simp [val]]
    exact dvd_add (dvd_mul_of_dvd_left (hu d (by simp)) _) (ih (fun e he => hu e (by simp [he])))

private lemma all_three (l : List ℕ) (he : ∀ p ∈ l, p = 3) : l = List.replicate l.length 3 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons,List.replicate_succ]
    exact congrArg₂ List.cons (he a (by simp)) (ih (fun p hp => he p (by simp [hp])))

private lemma pure_word (k : ℕ) : word (List.replicate k 3) = List.replicate k 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,word_cons,show toDigits 3 = [3] by decide,ih]

private lemma pure_concat (E : List ℕ) :
    word ((E.map (fun e => List.replicate e 3)).flatten) = List.replicate E.sum 3 := by
  induction E with
  | nil => rfl
  | cons e t ih =>
    simp only [List.map_cons,List.flatten_cons,word_append,pure_word,ih,List.sum_cons,List.replicate_add]

private theorem groups_pure {G : List (List ℕ)} (hg : ∀ g ∈ G, GoodGroup g)
    (h : ∀ d ∈ word G.flatten, 3 ∣ d) :
    G = (G.map List.length).map (fun e => List.replicate e 3) := by
  conv_lhs => rw [← List.map_id G]
  rw [List.map_map]
  apply List.map_congr_left
  intro g hm
  apply all_three
  intro p hp
  have good := (hg g hm).2.1 p hp
  have pd : 3 ∣ p := by
    rw [← decode p]
    apply digit_multiple
    intro d hd
    apply h d
    apply List.mem_flatten.mpr
    exact ⟨toDigits p,List.mem_map.mpr ⟨p,List.mem_flatten.mpr ⟨g,hm,hp⟩,rfl⟩,hd⟩
  exact ((Nat.dvd_prime good).mp pd).resolve_left (by decide) |>.symm

/-- Any image consisting only of digits divisible by three consists entirely of threes. -/
theorem pure_of_digits_multiple {n m : ℕ} (hm : Step n m) (hd : ∀ d ∈ toDigits m, 3 ∣ d) :
    ∃ k, toDigits m = List.replicate k 3 := by
  obtain ⟨G,good,_,_,e⟩ := step_iff_factor_groups.mp hm
  have eq : toDigits m = word G.flatten := by rw [e,canonical]
  have h := groups_pure good (eq ▸ hd)
  exact ⟨_,eq.trans ((congrArg (fun g : List (List ℕ) => word g.flatten) h).trans (pure_concat _))⟩

/-- Exact inverse description, with multiplicities and at least one genuine merge. -/
theorem step_pure_iff {n k : ℕ} : Step n (repdigit k) ↔
    ∃ E : List ℕ, (∀ e ∈ E, 0 < e) ∧ (∃ e ∈ E, 2 ≤ e) ∧ E.sum = k ∧
      n = val (word (E.map (fun e => 3^e))) := by
  constructor
  · intro m
    obtain ⟨G,good,⟨g,hg,len⟩,src,tgt⟩ := step_iff_factor_groups.mp m
    have eq : List.replicate k 3 = word G.flatten := by
      have c := canonical (List.replicate k 3)
      rw [pure_word] at c
      exact c.symm.trans ((congrArg toDigits tgt).trans (canonical _))
    have form := groups_pure good (by
      intro d hd
      rw [← eq] at hd
      rw [List.eq_of_mem_replicate hd])
    refine ⟨G.map List.length,?_,⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,len⟩,?_,?_⟩
    · intro e he
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
      exact List.length_pos_iff.mpr (good g hg).1
    · have h := (congrArg (fun gs : List (List ℕ) => word gs.flatten) form).trans (pure_concat _)
      rw [← eq] at h
      simpa using (congrArg List.length h).symm
    · calc
        n = val (word (G.map List.prod)) := src
        _ = val (word (((G.map List.length).map (fun e => List.replicate e 3)).map List.prod)) :=
            congrArg (fun gs : List (List ℕ) => val (word (gs.map List.prod))) form
        _ = _ := by simp [List.map_map,Function.comp_def]
  · rintro ⟨E,positive,⟨e,he,genuine⟩,rfl,rfl⟩
    let G := E.map (fun e => List.replicate e 3)
    apply step_iff_factor_groups.mpr
    refine ⟨G,?_,⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,by simpa using genuine⟩,?_,?_⟩
    · intro g hg
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      refine ⟨by simp [Nat.ne_of_gt (positive j hj)],?_,?_⟩
      · intro p hp
        rw [List.eq_of_mem_replicate hp]
        decide
      · exact List.sortedLE_replicate _
    · simp [G,List.map_map,Function.comp_def]
    · exact congrArg val (pure_concat E).symm

private lemma word_multiple_three (L : List ℕ) (h : ∀ p ∈ L, 3 ∣ p) : 3 ∣ val (word L) := by
  induction L with
  | nil => exact dvd_zero _
  | cons p L ih =>
    rw [word_cons,Growth.appendVal,decode]
    exact dvd_add (dvd_mul_of_dvd_left (h p (by simp)) _) (ih (fun q hq => h q (by simp [hq])))

private lemma le_word {v : ℕ} {L : List ℕ} (hv : v ∈ L) : v ≤ val (word L) := by
  induction L with
  | nil => simp at hv
  | cons p L ih =>
    rw [word_cons,Growth.appendVal,decode]
    rcases List.mem_cons.mp hv with rfl | h
    · have powpos : 0 < 10^(word L).length := by positivity
      nlinarith
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem pure_predecessor_composite {n k : ℕ} (h : Step n (repdigit k)) :
    9 ≤ n ∧ 3 ∣ n ∧ ¬ n.Prime := by
  obtain ⟨E,pos,⟨e,he,ge⟩,_,rfl⟩ := step_pure_iff.mp h
  have low := le_word (List.mem_map.mpr ⟨e,he,rfl⟩ :
    3^e ∈ E.map (fun i => 3^i))
  have nine : 9 ≤ 3^e := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ge
  have div := word_multiple_three (E.map (fun i => 3^i)) (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact dvd_pow_self _ (pos i hi).ne')
  refine ⟨nine.trans low,div,fun hp => ?_⟩
  have h3 := ((Nat.dvd_prime hp).mp div).resolve_left (by decide)
  omega

/-- Every {1,2}-composition containing a double has an unreachable predecessor:
the corresponding candidate contains a 9 and otherwise has only 3s and 9s. -/
theorem small_composition_dead (E : List ℕ) (h : ∀ e ∈ E, e = 1 ∨ e = 2)
    (two : 2 ∈ E) : ¬ ∃ p, Step p (val (word (E.map (fun i => 3^i)))) := by
  let nums := E.map (fun i => (3:ℕ)^i)
  have good : ∀ d ∈ word nums, 3 ∣ d := by
    intro d hd
    obtain ⟨digits,hdig,hD⟩ := List.mem_flatten.mp hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hdig
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    rcases h e he with rfl|rfl
    · change d ∈ [3] at hD
      obtain rfl := List.mem_singleton.mp hD
      decide
    · change d ∈ [9] at hD
      obtain rfl := List.mem_singleton.mp hD
      decide
  have nine : 9 ∈ word nums := by
    apply List.mem_flatten.mpr
    refine ⟨toDigits 9,List.mem_map.mpr ⟨9, List.mem_map.mpr ⟨2,two,by decide⟩,rfl⟩,?_⟩
    decide
  rintro ⟨p,hp⟩
  have e := canonical nums
  obtain ⟨k,eq⟩ := pure_of_digits_multiple hp (e.symm ▸ good)
  rw [← e,eq] at nine
  have := List.eq_of_mem_replicate nine
  omega

/-- A single triple group supplies arbitrarily long pure endpoints at distance two. -/
theorem two_step_pure_family (b : ℕ) :
    Step (val ([1,4] ++ List.replicate b 3)) (val ([2,7] ++ List.replicate b 3)) ∧
    Step (val ([2,7] ++ List.replicate b 3)) (repdigit (3+b)) := by
  let B := List.replicate b 3
  have h : ∀ p ∈ ([] : List ℕ) ++ B, Nat.Prime p := by
    intro p hp
    have e : p = 3 := List.eq_of_mem_replicate (by simpa [B] using hp : p ∈ List.replicate b 3)
    rw [e]; decide
  have a := factorChunk [] B (n:=14) h (by decide) (by decide)
  have c := factorChunk [] B (n:=27) h (by decide) (by decide)
  have d14 : toDigits 14 = [1,4] := by decide
  have d27 : toDigits 27 = [2,7] := by decide
  have w14 : word (Nat.primeFactorsList 14) = [2,7] := by decide +kernel
  have w27 : word (Nat.primeFactorsList 27) = [3,3,3] := by decide +kernel
  simp only [show word [] = [] from rfl,List.nil_append,B,pure_word,d14,d27,w14,w27] at a c
  refine ⟨a,?_⟩
  simpa only [repdigit,List.replicate_add,show List.replicate 3 (3:ℕ) = [3,3,3] from rfl] using c

theorem prime_two_steps_to_pure :
    Nat.Prime 1433 ∧ Step 1433 2733 ∧ Step 2733 (repdigit 5) := by
  exact ⟨by norm_num1, two_step_pure_family 2⟩

#print axioms two_step_pure_family
#print axioms prime_two_steps_to_pure
#print axioms small_composition_dead
#print axioms step_pure_iff
#print axioms pure_predecessor_composite
#print axioms pure_of_digits_multiple
end A401163.Normalization
