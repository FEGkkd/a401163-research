import Growth
import Alphabet

open OMA.S_oeis_a401163 Alphabet

namespace A401163.Normalization

theorem unit_suffix_iff (a b : List ℕ) (hb : b ≠ []) :
    (val (a ++ b)).Coprime 10 ↔ (val b).Coprime 10 := by
  have h : 10 ∣ 10^b.length := dvd_pow_self 10 (by simpa using hb)
  have e : val (a ++ b) % 10 = val b % 10 := by
    rw [Growth.appendVal, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _)]
    simp
  unfold Nat.Coprime
  rw [Nat.gcd_comm (val (a ++ b)), Nat.gcd_rec 10 (val (a ++ b)), e,
    ← Nat.gcd_rec, Nat.gcd_comm]

private theorem unit_image {s : List ℕ} (hl : LegalSeg s) (hu : (val s).Coprime 10) :
    image s ≠ [] ∧ (val (image s)).Coprime 10 := by
  by_cases hp : (val s).Prime
  · simpa [image,hp] using And.intro hl.1 hu
  have h2 : 2 ≤ val s := by
    have hz : val s ≠ 0 := by
      intro h
      rw [h] at hu
      norm_num at hu
    have := hl.2.2
    omega
  obtain e | ⟨L,q,e⟩ := List.eq_nil_or_concat' (val s).primeFactorsList
  · exact False.elim (((Nat.primeFactorsList_ne_nil _).mpr h2) e)
  have hm : q ∈ (val s).primeFactorsList := by simp [e]
  have hq := Nat.prime_of_mem_primeFactorsList hm
  have hqu := hu.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hm)
  have hd : toDigits q ≠ [] := (Alphabet.legal hq.two_le).1
  have im : image s = word L ++ toDigits q := by
    simp [image, hp, e, ← word_append, word]
  rw [im]
  exact ⟨by simp [hd], (unit_suffix_iff _ _ hd).mpr (by simpa [decode] using hqu)⟩

theorem step_units {x y : ℕ} (h : Step x y) (hu : x.Coprime 10) : y.Coprime 10 := by
  obtain ⟨ss, src, legal', ⟨w, hw, _⟩, rfl⟩ := h
  obtain he | ⟨L,s,he⟩ := List.eq_nil_or_concat' ss
  · simp [he] at hw
  have hs := legal' s (by simp [he])
  have e : x = val (L.flatten ++ s) := by
    rw [← Alphabet.decode x, ← src, he]
    simp
  rw [e] at hu
  obtain ⟨hne,hc⟩ := unit_image hs ((unit_suffix_iff _ _ hs.1).mp hu)
  simpa only [he,List.map_append,List.map_cons,List.map_nil,List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil] using
    ((unit_suffix_iff (L.map image).flatten (image s) hne).mpr hc)

theorem path_units {x y : ℕ} (h : Relation.ReflTransGen Step x y)
    (hu : x.Coprime 10) : y.Coprime 10 := by
  induction h with
  | refl => exact hu
  | tail _ step ih => exact step_units step ih

private theorem no_digit_step {p y : ℕ} (hp : p.Prime) (hd : toDigits p = [p]) :
    ¬ Step p y := by
  rintro ⟨ss, he, hl, ⟨s,hs,hn⟩, _⟩
  have sub := List.sublist_flatten_of_mem hs
  rw [he, hd] at sub
  rcases List.sublist_singleton.mp sub with e | e
  · exact (hl s hs).1 e
  · have ev : val s = p := by rw [e, ← hd, Alphabet.decode]
    exact hn (ev ▸ hp)

theorem eligible_prime_units {p : ℕ} (hp : p.Prime) (hs : ∃ y, Step p y) : p.Coprime 10 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro divides
  change p ∣ 2 * 5 at divides
  obtain ⟨y,step⟩ := hs
  rcases hp.dvd_mul.mp divides with h | h
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
    rcases e with rfl | rfl
    · exact Nat.not_prime_one hp
    · exact no_digit_step hp (by decide) step
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    rcases e with rfl | rfl
    · exact Nat.not_prime_one hp
    · exact no_digit_step hp (by decide) step

theorem active_tail_units (A B : List ℕ)
    (hu : (val (word A ++ [3,3,3] ++ word B)).Coprime 10) :
    (val ([3,3,3] ++ word B)).Coprime 10 := by
  apply (unit_suffix_iff (word A) ([3,3,3] ++ word B) (by simp)).mp
  simpa only [List.append_assoc] using hu

#print axioms step_units
#print axioms eligible_prime_units
#print axioms active_tail_units

end A401163.Normalization
