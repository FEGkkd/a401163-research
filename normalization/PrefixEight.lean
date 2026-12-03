import Growth
import Sweep

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

/-- One group acts by translation on decimal prefixes modulo eight powers of three. -/
private def groupWord : List ℕ := List.replicate 728 3737 ++ [7117]

private def groups : ℕ → List ℕ
  | 0 => []
  | n + 1 => groups n ++ groupWord

private abbrev Z := ZMod 6561

private theorem width : (word groupWord).length = 2916 := by decide +kernel

private theorem group_value : (val (word groupWord) : Z) = 4838 := by decide +kernel

private theorem translate (d : List ℕ) (k : ℕ) :
    (val (d ++ word (groups k)) : Z) = val d + k * 4838 := by
  induction k with
  | zero => simp [groups, word]
  | succ k ih =>
    rw [groups, word_append, ← List.append_assoc, Growth.appendVal, width]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ]
    rw [ih, group_value, show (10 : Z)^2916 = 1 by decide +kernel]
    ring

private theorem group_ending (d : List ℕ) (k : ℕ) :
    (val (d ++ word (groups (k+1))) : ZMod 2) = 1 := by
  rw [groups, groupWord, word_append, word_append, ← List.append_assoc, ← List.append_assoc,
    Growth.appendVal]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    show (word [7117]).length = 4 by decide, show val (word [7117]) = 7117 by decide]
  have h : ((10 : ℕ) : ZMod 2)^4 = 0 := by decide
  rw [h, mul_zero, zero_add]
  decide

private theorem allowed (k : ℕ) : ∀ p ∈ groups k, alphabet p := by
  induction k with
  | zero => simp [groups]
  | succ k ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih _ hp
    · change p ∈ List.replicate 728 3737 ++ [7117] at hp
      rcases List.mem_append.mp hp with h | h
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl rfl
      · simp only [List.mem_singleton] at h
        exact Or.inr (Or.inl h)

private theorem threes_first (k u : ℕ) (odd : ¬ 2 ∣ u) :
    (3^k*u).primeFactorsList = List.replicate k 3 ++ u.primeFactorsList := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := 3^k*u
    have huv : u ≠ 0 := fun h => odd (h ▸ dvd_zero _)
    have hv : 0 < v := Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero huv)
    have hodd : ¬ 2 ∣ 3*v := by
      intro h
      have three : Nat.Prime 2 := by decide
      rcases three.dvd_mul.mp h with h | h
      · norm_num at h
      · rcases three.dvd_mul.mp h with h | h
        · have := three.dvd_of_dvd_pow h
          norm_num at this
        · exact odd h
    have hm : (3*v).minFac = 3 := by
      have lo := (Nat.minFac_prime (n := 3*v) (by omega)).two_le
      have hi := Nat.minFac_le_of_dvd (n := 3*v) (m := 3) (by decide) (dvd_mul_right _ _)
      have hn := (Nat.minFac_eq_two_iff (3*v)).not.mpr hodd
      omega
    have expand : (3*v).primeFactorsList = (3*v).minFac :: ((3*v)/(3*v).minFac).primeFactorsList := by
      generalize he : 3*v = x
      cases x with
      | zero => omega
      | succ x =>
        cases x with
        | zero => omega
        | succ x => rw [Nat.primeFactorsList]
    rw [show 3^(k+1)*u = 3*v from by dsimp [v]; ring, expand, hm,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3), List.replicate_succ]
    simp [v, ih]

/-- Every active word with a unit-ending tail reaches eight initial threes followed
by a word of prime tokens. Both stages consist of legal original steps. -/
theorem active_to_eight (A B : List ℕ) (hp : ∀ p ∈ A ++ B, Nat.Prime p)
    (hc : Nat.Coprime (val ([3,3,3] ++ word B)) 10) :
    ∃ T : List ℕ, (∀ p ∈ T, Nat.Prime p) ∧
      Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B)) (cursor 8 T) := by
  let d := word A ++ [3,3,3]
  let b := word B
  let z : Z := (-(val b : Z) * 5905^b.length - val d) * 5114
  let k := z.val + 6560
  let n := val ((d ++ word (groups (k+1))) ++ b)
  have hcoef : (k+1 : ℕ) = z.val + 6561 := rfl
  have hz : ((k+1 : ℕ) : Z) = z := by
    rw [hcoef, Nat.cast_add, ZMod.natCast_zmod_val]
    have h : (6561 : Z) = 0 := by decide
    simpa using congrArg (fun a : Z => z+a) h
  have hdiv : 6561 ∣ n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change ((val ((d ++ word (groups (k+1))) ++ b) : ℕ) : Z) = 0
    rw [Growth.appendVal, Nat.cast_add, Nat.cast_mul, translate, hz]
    push_cast
    have i : (5114 : Z)*4838 = 1 := by decide
    have j : (5905 : Z)*10 = 1 := by decide
    dsimp only [z]
    rw [mul_assoc (_ - _) 5114 4838, i, mul_one]
    rw [show ((val d : Z) + (-(val b : Z) * 5905^b.length - val d)) =
      -(val b : Z) * 5905^b.length by ring, mul_assoc, ← mul_pow, j, one_pow]
    ring
  have hnodd : ¬ 2 ∣ n := by
    intro h
    have hz2 := (ZMod.natCast_eq_zero_iff n 2).mpr h
    have hsame : (n : ZMod 2) = (val ([3,3,3] ++ word B) : ZMod 2) := by
      dsimp only [n,b]
      rw [Growth.appendVal, Growth.appendVal [3,3,3], Nat.cast_add, Nat.cast_mul,
        Nat.cast_add, Nat.cast_mul, group_ending]
      rw [show val [3,3,3] = 333 by decide, show ((333 : ℕ) : ZMod 2) = 1 by decide]
    rw [hsame] at hz2
    have h2 := (ZMod.natCast_eq_zero_iff _ _).mp hz2
    have hh := Nat.dvd_gcd h2 (by decide : 2 ∣ 10)
    rw [hc.gcd_eq_one] at hh
    norm_num at hh
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun e => hnodd (e ▸ dvd_zero _))
  have hn : 6561 ≤ n := Nat.le_of_dvd hn0 hdiv
  have composite : ¬ n.Prime := by
    intro hprime
    have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6561) hdiv
    rcases (Nat.dvd_prime hprime).mp h3 with h | h <;> omega
  obtain ⟨u, he⟩ := hdiv
  have ou : ¬ 2 ∣ u := fun h => hnodd (he ▸ dvd_mul_of_dvd_right h 6561)
  have factors : n.primeFactorsList = List.replicate 8 3 ++ u.primeFactorsList := by
    rw [he]
    exact threes_first 8 u ou
  have nonempty : groups (k+1) ≠ [] := by
    intro h
    have hm : 7117 ∈ groups (k+1) := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    rw [h] at hm
    exact List.not_mem_nil hm
  have path := Alphabet.embedding A B (groups (k+1)) hp nonempty (allowed _)
  change Relation.TransGen Step _ n at path
  have step : Step n (val (word n.primeFactorsList)) := by
    refine ⟨[toDigits n], by simp, ?_, ⟨toDigits n, by simp, by simpa only [Alphabet.decode] using composite⟩, ?_⟩
    · intro s hs
      obtain rfl := List.mem_singleton.mp hs
      exact Alphabet.legal (by omega)
    · simp [image, Alphabet.decode, composite, word]
  rw [factors, word_append, show word (List.replicate 8 3) = List.replicate 8 3 by decide] at step
  exact ⟨_, fun _ h => Nat.prime_of_mem_primeFactorsList h, path.tail step⟩

#print axioms active_to_eight

end A401163.Normalization
