import FactorGroups

open OMA.S_oeis_a401163 Alphabet

namespace A401163.Interior

/-- The canonical expansion of the first number is a literal suffix of the second. -/
def DigitSuffix (r n : ℕ) : Prop := ∃ a : List ℕ, toDigits n = a ++ toDigits r

/-- A prime with no shorter canonical prime suffix. -/
def SuffixAtom (q : ℕ) : Prop :=
  q.Prime ∧ ∀ r, r.Prime → DigitSuffix r q → (toDigits q).length ≤ (toDigits r).length

theorem digitSuffix_trans {r q p : ℕ} (hr : DigitSuffix r q) (hq : DigitSuffix q p) :
    DigitSuffix r p := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hq
  exact ⟨b ++ a, by rw [hb,ha,List.append_assoc]⟩

theorem prime_has_suffix_atom {p : ℕ} (hp : p.Prime) :
    ∃ q, DigitSuffix q p ∧ SuffixAtom q := by
  classical
  let f : ℕ → Prop := fun j => ∃ q : ℕ, q.Prime ∧ DigitSuffix q p ∧ (toDigits q).length = j
  have h : ∃ j, f j := ⟨_,p,hp,⟨[], by simp⟩,rfl⟩
  obtain ⟨q,hq,hs,hlen⟩ := Nat.find_spec h
  refine ⟨q,hs,hq,?_⟩
  intro r hr hs'
  rw [hlen]
  exact Nat.find_min' h ⟨r,hr,digitSuffix_trans hs' hs,rfl⟩

private theorem compare_tails {a b r s : List ℕ} (he : a ++ r = b ++ s) :
    (∃ t, r = t ++ s) ∨ (∃ t, s = t ++ r) := by
  induction a generalizing b with
  | nil => exact Or.inl ⟨b,he⟩
  | cons x a ih =>
    cases b with
    | nil => exact Or.inr ⟨x::a,he.symm⟩
    | cons y b => exact ih (List.cons.inj he).2

/-- At an output ending in an atom, the last prime token covers the whole atom.
The prefix `b` can be any digits, including the beginning of a factor. -/
theorem last_prime_covers_atom {q r : ℕ} {a b : List ℕ}
    (hq : SuffixAtom q) (hr : r.Prime) (he : a ++ toDigits q = b ++ toDigits r) :
    DigitSuffix q r := by
  rcases compare_tails he with ⟨t,ht⟩ | ht
  · have hl := hq.2 r hr ⟨t,ht⟩
    rw [ht,List.length_append] at hl
    have hzero : t.length = 0 := by omega
    have ht0 : t = [] := List.length_eq_zero_iff.mp hzero
    exact ⟨[],by simpa [ht0] using ht.symm⟩
  · exact ht

private theorem flatten_two (G : List (List ℕ)) (ha : ∃ g ∈ G, 2 ≤ g.length) :
    2 ≤ G.flatten.length := by
  induction G with
  | nil => simp at ha
  | cons g G ih =>
    obtain ⟨v,hv,hlen⟩ := ha
    rcases List.mem_cons.mp hv with h | h
    · subst v
      simp only [List.flatten_cons,List.length_append]
      omega
    · have hb := ih ⟨v,h,hlen⟩
      simp only [List.flatten_cons,List.length_append]
      omega

private theorem digits_pos {r : ℕ} (hr : r.Prime) : 0 < (toDigits r).length := by
  apply List.length_pos_iff.mpr
  intro he
  have h := decode r
  rw [he] at h
  change 0 = r at h
  have := hr.two_le
  omega

/-- No positive path can finish at an atom: even its final edge is impossible. -/
theorem no_step_to_atom {n q : ℕ} (hq : SuffixAtom q) : ¬ Step n q := by
  intro step
  obtain ⟨G,good,ha,_,tgt⟩ := A401163.Normalization.step_iff_factor_groups.mp step
  have h2 := flatten_two G ha
  have prime : ∀ p ∈ G.flatten, Nat.Prime p := by
    intro p hp
    obtain ⟨g,hg,hp'⟩ := List.mem_flatten.mp hp
    exact (good g hg).2.1 p hp'
  have eq : toDigits q = word G.flatten := by rw [tgt,canonical]
  rcases List.eq_nil_or_concat' G.flatten with e | ⟨U,r,e⟩
  · simp [e] at h2
  · rw [e] at prime eq h2
    have hr := prime r (by simp)
    have hh : toDigits q = word U ++ toDigits r := by simpa [word_append,word] using eq
    have bound := hq.2 r hr ⟨word U,hh⟩
    rw [hh,List.length_append] at bound
    cases U with
    | nil => simp at h2
    | cons u T =>
      have hu := digits_pos (prime u (by simp))
      simp only [word_cons,List.length_append] at bound
      omega

theorem no_path_to_atom {n q : ℕ} (hq : SuffixAtom q) : ¬ Relation.TransGen Step n q := by
  intro path
  cases path with
  | single h => exact no_step_to_atom hq h
  | tail _ h => exact no_step_to_atom hq h

/-- A prime suffix of a number ending in a long string of zeros and a 1
retains that residue and must be larger than the modulus. -/
theorem prime_suffix_one {p q k : ℕ} (hq : q.Prime) (hs : DigitSuffix q p)
    (_hk : 0 < k) (hmod : p % 10^k = 1) :
    q % 10^k = 1 ∧ 10^k < q := by
  obtain ⟨a,ha⟩ := hs
  have eq : p = val a * 10^(toDigits q).length + q := by
    conv_lhs => rw [← decode p,ha,Growth.appendVal,decode]
  have ltq : q < 10^(toDigits q).length := by
    simpa [Growth.enc,Growth.decode] using Growth.bound [q]
  have low := digits_pos hq
  have hq2 := hq.two_le
  have below (i : ℕ) (hi : i ≤ (toDigits q).length) : p % 10^i = q % 10^i := by
    have dv : 10^i ∣ val a * 10^(toDigits q).length :=
      dvd_mul_of_dvd_right (pow_dvd_pow 10 hi) _
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,zero_add,Nat.mod_mod]
  have bigger : k < (toDigits q).length := by
    by_contra! h
    have dv : 10^(toDigits q).length ∣ 10^k := pow_dvd_pow 10 h
    have sm := below _ (le_refl _)
    rw [← Nat.mod_mod_of_dvd p dv,hmod,Nat.mod_eq_of_lt (one_lt_pow' (by decide : 1 < 10) (by omega)),Nat.mod_eq_of_lt ltq] at sm
    omega
  have reduced := (below k bigger.le).symm.trans hmod
  refine ⟨reduced,?_⟩
  by_contra! le
  rcases le.eq_or_lt with e | l
  · rw [e,Nat.mod_self] at reduced
    contradiction
  · rw [Nat.mod_eq_of_lt l] at reduced
    omega

#print axioms prime_has_suffix_atom
#print axioms last_prime_covers_atom
#print axioms no_path_to_atom
#print axioms prime_suffix_one

end A401163.Interior
