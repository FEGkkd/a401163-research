import FactorGroups
import Conductor

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

/-- The ordinary decimal repunit, including the empty value at length zero. -/
def ones (j : ℕ) : ℕ := val (List.replicate j 1)

private theorem ones_add (j k : ℕ) : ones (j+k) = ones j * 10^k + ones k := by
  simp only [ones,List.replicate_add,Growth.appendVal,List.length_replicate]

private theorem ones_succ (j : ℕ) : ones (j+1) = 10 * ones j + 1 := by
  rw [ones_add, show ones 1 = 1 from rfl, pow_one, Nat.mul_comm]

private theorem ones_mono : StrictMono ones :=
  strictMono_nat_of_lt_succ (fun j => by rw [ones_succ]; omega)

private theorem ones_dvd (j k : ℕ) (h : j ∣ k) : ones j ∣ ones k := by
  obtain ⟨r,rfl⟩ := h
  induction r with
  | zero => exact dvd_zero _
  | succ r ih =>
    rw [Nat.mul_succ,ones_add]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private theorem ones_mod (j : ℕ) : ones j % 3 = j % 3 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ones_succ]; omega

theorem repdigit_eq_three_ones (j : ℕ) : repdigit j = 3 * ones j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ones_succ,repdigit,List.replicate_add,Growth.appendVal,List.length_replicate,
      show val (List.replicate 1 3) = 3 from rfl,pow_one]
    change repdigit j * 10 + 3 = _
    rw [ih]; ring

/-- Multiplying a prime by pure factors of three can make a pure decimal
run of threes only for the exceptional prime 37 or a prime-length repunit. -/
theorem single_terminal_factor {j s p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h : 3^s*p = repdigit j) : p = 37 ∨ (s = 1 ∧ j.Prime ∧ p = ones j) := by
  by_cases ep : p = 37
  · exact Or.inl ep
  right
  rw [repdigit_eq_three_ones] at h
  have h3j : ¬ 3 ∣ j := by
    intro hd
    have hu : 37 ∣ ones j := dvd_trans (by decide : 37 ∣ ones 3) (ones_dvd _ _ hd)
    have hq : 37 ∣ 3^s*p := h ▸ dvd_mul_of_dvd_right hu _
    rcases (show Nat.Prime 37 by decide).dvd_mul.mp hq with e | e
    · have := (show Nat.Prime 37 by decide).dvd_of_dvd_pow e
      norm_num at this
    · rcases (Nat.dvd_prime hp).mp e with h | h <;> omega
  have hu : ¬ 3 ∣ ones j := by
    rw [Nat.dvd_iff_mod_eq_zero, ones_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact h3j
  cases s with
  | zero =>
    simp only [pow_zero,one_mul] at h
    have h3 : 3 ∣ p := h ▸ dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp h3 with e | e <;> omega
  | succ s =>
    have e : 3^s*p = ones j := by rw [pow_succ] at h; nlinarith
    cases s with
    | succ s =>
      exact False.elim (hu (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _))
    | zero =>
      simp only [pow_zero,one_mul] at e
      refine ⟨rfl,?_,e⟩
      have j2 : 2 ≤ j := by
        by_contra! small
        have := hp.two_le
        interval_cases j <;> norm_num [ones,val,Nat.ofDigits] at * <;> omega
      apply Nat.prime_def_lt'.mpr ⟨j2,?_⟩
      intro a ha lt dv
      have d := ones_dvd _ _ dv
      have lower : 1 < ones a := (show ones 1 < ones a from ones_mono (by omega))
      have upper := ones_mono lt
      exact ne_of_lt upper (by
        rcases (Nat.dvd_prime (e ▸ hp)).mp d with bad | good
        · omega
        · exact good)

/-- When a pure source has a one-step inverse certificate whose tokenization
ends with an intact p following singleton threes, p belongs to the narrow
arithmetic family above. The grouping itself and its arities are arbitrary. -/
theorem pure_source_terminal_token {groups : List (List ℕ)} {k a p : ℕ}
    (good : ∀ g ∈ groups, GoodGroup g)
    (source : word (groups.map List.prod) = List.replicate k 3)
    (tokenization : groups.flatten = List.replicate a 3 ++ [p])
    (hp : p.Prime) (hp3 : 3 < p) : p = 37 ∨ ∃ j, j.Prime ∧ p = ones j := by
  obtain eg | ⟨G,g,eg⟩ := List.eq_nil_or_concat' groups
  · simp [eg] at tokenization
  have gm : g ∈ groups := by simp [eg]
  obtain ez | ⟨V,v,ez⟩ := List.eq_nil_or_concat' g
  · exact False.elim ((good g gm).1 ez)
  have te : (G.flatten ++ V) ++ [v] = List.replicate a 3 ++ [p] := by
    simpa only [eg,ez,List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc] using tokenization
  have ev : v = p := by
    have eq := congrArg List.getLast? te
    simpa using eq
  have pre : G.flatten ++ V = List.replicate a 3 := by
    have eq := congrArg List.dropLast te
    simpa using eq
  have pureV : V = List.replicate V.length 3 := List.eq_replicate_of_mem (fun d hd =>
    List.eq_of_mem_replicate (pre ▸ List.mem_append_right _ hd))
  have gp : g.prod = 3^V.length*p := by
    rw [ez,List.prod_append,List.prod_cons,List.prod_nil,mul_one,ev]
    conv_lhs => lhs; rw [pureV,List.prod_replicate]
  have sd : ∀ d ∈ toDigits g.prod, d = 3 := by
    intro d hd
    have mem : d ∈ word (groups.map List.prod) := by
      unfold word
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨g,gm,rfl⟩,rfl⟩,hd⟩
    exact List.eq_of_mem_replicate (source ▸ mem)
  have e : 3^V.length*p = repdigit (toDigits g.prod).length := by
    rw [← gp,repdigit,← List.eq_replicate_of_mem sd,Alphabet.decode]
  obtain h | ⟨_,pr,unit⟩ := single_terminal_factor hp hp3 e
  · exact Or.inl h
  · exact Or.inr ⟨_,pr,unit⟩

#print axioms pure_source_terminal_token

private theorem repeat_unit_digits {d : ℕ} (hd : toDigits d = [d]) (k : ℕ) :
    word (List.replicate k d) = List.replicate k d := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,word_cons,hd,ih]

/-- The last prime token may even start before the distinguished suffix p.
If it contains p without splitting its digits, no new large suffix is obtained. -/
theorem pure_source_uncut_suffix {groups : List (List ℕ)} {T : List ℕ}
    {k t b p q : ℕ} (good : ∀ g ∈ groups, GoodGroup g)
    (source : word (groups.map List.prod) = List.replicate k 3)
    (ends : groups.flatten = T ++ [q]) (earlier : word T = List.replicate t 3)
    (uncut : toDigits q = List.replicate b 3 ++ toDigits p) (large : 37 < p) :
    b = 0 ∧ ∃ j, j.Prime ∧ p = ones j := by
  have prime (u : ℕ) (hu : u ∈ groups.flatten) : u.Prime := by
    obtain ⟨g,hg,hm⟩ := List.mem_flatten.mp hu
    exact (good g hg).2.1 u hm
  have pq := prime q (by simp [ends])
  have hT : T = List.replicate T.length 3 := List.eq_replicate_of_mem (by
    intro u hu
    have pu := prime u (by simp [ends,hu])
    have hd : ∀ d ∈ toDigits u, d = 3 := by
      intro d h
      have mem : d ∈ word T := List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,h⟩
      exact List.eq_of_mem_replicate (earlier ▸ mem)
    have e : u = repdigit (toDigits u).length := by
      rw [repdigit,← List.eq_replicate_of_mem hd,Alphabet.decode]
    rw [repdigit_eq_three_ones] at e
    have dvd : 3 ∣ u := e ▸ dvd_mul_right _ _
    rcases (Nat.dvd_prime pu).mp dvd with e | e <;> omega)
  have ev := congrArg val uncut
  rw [Alphabet.decode,Growth.appendVal,Alphabet.decode] at ev
  have ql : 37 < q := by omega
  obtain h | ⟨j, pj, eq⟩ := pure_source_terminal_token good source (ends.trans (congrArg (· ++ [q]) hT)) pq (by omega)
  · omega
  have hu := Alphabet.canonical (List.replicate j 1)
  rw [repeat_unit_digits (by decide : toDigits 1 = [1])] at hu
  change toDigits (ones j) = List.replicate j 1 at hu
  have digits : List.replicate b 3 ++ toDigits p = List.replicate j 1 :=
    uncut.symm.trans ((congrArg toDigits eq).trans hu)
  have bz : b = 0 := by
    by_contra hn
    have hmem : 3 ∈ List.replicate b 3 ++ toDigits p :=
      List.mem_append_left _ (List.mem_replicate.mpr ⟨hn,rfl⟩)
    rw [digits] at hmem
    exact (by decide : (3 : ℕ) ≠ 1) (List.eq_of_mem_replicate hmem)
  have qp : q = p := by
    rw [bz] at uncut
    simpa only [List.replicate_zero,List.nil_append,Alphabet.decode] using congrArg val uncut
  exact ⟨bz,j,pj,qp ▸ eq⟩

#print axioms pure_source_uncut_suffix

end A401163.Normalization
