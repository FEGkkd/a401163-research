import Alphabet
import Growth

open OMA.S_oeis_a401163 Alphabet

namespace A401163.Normalization

theorem factorChunk (A B : List ℕ) {n : ℕ} (hp : ∀ p ∈ A ++ B, Nat.Prime p)
    (hn : 2 ≤ n) (hc : ¬ Nat.Prime n) :
    Step (val (word A ++ toDigits n ++ word B))
      (val (word A ++ word n.primeFactorsList ++ word B)) := by
  have h := local_move A [n] B hp (by simpa using hn) ⟨n, by simp, hc⟩
  simpa [word, image, decode, hc] using h

theorem digits_of_segment {s : List ℕ} (hs : LegalSeg s) (hd : ∀ d ∈ s, d < 10) :
    toDigits (val s) = s := by
  unfold toDigits val
  rw [Nat.digits_ofDigits 10 (by decide) s.reverse
    (by simpa using hd) (by
      intro h
      have hn : s ≠ [] := hs.1
      have hh := hs.2.1
      simpa [List.getLast_reverse, List.head?_eq_some_head hn] using hh), List.reverse_reverse]

theorem image_eq_factor_word {s : List ℕ} (hs : LegalSeg s) (hd : ∀ d ∈ s, d < 10) :
    image s = word (val s).primeFactorsList := by
  by_cases hp : (val s).Prime
  · simp [image, hp, Nat.primeFactorsList_prime hp, word, digits_of_segment hs hd]
  · simp [image, hp, word]

theorem segment_two_le {s : List ℕ} (hs : LegalSeg s) : 2 ≤ val s := by
  obtain ⟨hne, hh, h1⟩ := hs
  cases s with
  | nil => contradiction
  | cons d t =>
    have hd : d ≠ 0 := by simpa using hh
    have h : val (d :: t) = d * 10 ^ t.length + val t := by
      simpa [val, Nat.ofDigits] using Growth.appendVal [d] t
    have hpos : 0 < d * 10 ^ t.length := Nat.mul_pos (by omega) (by positivity)
    omega

theorem factors_all (C : List ℕ) (hc : ∀ v ∈ C, 2 ≤ v) :
    Relation.ReflTransGen Step (val (word C)) (val (word (C.flatMap Nat.primeFactorsList))) := by
  have eqn : ((C.map toDigits).map image).flatten = word (C.flatMap Nat.primeFactorsList) := by
    induction C with
    | nil => rfl
    | cons v C ih =>
      have h := image_eq_factor_word (legal (hc v (by simp))) (s := toDigits v)
        (fun d hd => Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using hd))
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, word_append, decode] at h ⊢
      rw [h, ih (fun x hx => hc x (by simp [hx]))]
  by_cases allp : ∀ v ∈ C, Nat.Prime v
  · rw [← eqn, keep C allp]
  · push Not at allp
    have h := local_move [] C [] (by simp) hc allp
    rw [← eqn]
    exact .single (by simpa only [show word [] = [] from rfl, List.nil_append, List.append_nil] using h)

/-- Each nonempty group in an inverse move lists the prime factors of one input segment. -/
def GoodGroup (g : List ℕ) : Prop := g ≠ [] ∧ (∀ p ∈ g, Nat.Prime p) ∧ g.SortedLE

theorem step_iff_factor_groups {n m : ℕ} : Step n m ↔
    ∃ groups : List (List ℕ), (∀ g ∈ groups, GoodGroup g) ∧
      (∃ g ∈ groups, 2 ≤ g.length) ∧
      n = val (word (groups.map List.prod)) ∧ m = val (word groups.flatten) := by
  constructor
  · rintro ⟨segs, hs, hlegal, ⟨bad, hb, hcomp⟩, rfl⟩
    have hd {s : List ℕ} (h : s ∈ segs) : ∀ d ∈ s, d < 10 := by
      intro d hd
      have ha : d ∈ segs.flatten := List.mem_flatten.mpr ⟨s,h,hd⟩
      rw [hs] at ha
      exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using ha)
    let f := fun s : List ℕ => (val s).primeFactorsList
    have prod {s} (h : s ∈ segs) : (f s).prod = val s :=
      Nat.prod_primeFactorsList (by have := segment_two_le (hlegal s h); omega)
    refine ⟨segs.map f, ?_, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨s, h, rfl⟩ := List.mem_map.mp hg
      refine ⟨?_, fun _ h => Nat.prime_of_mem_primeFactorsList h, Nat.primeFactorsList_sorted _⟩
      intro he
      have hh := prod h
      rw [he] at hh
      exact (hlegal s h).2.2 (by simpa using hh.symm)
    · refine ⟨f bad,List.mem_map.mpr ⟨bad,hb,rfl⟩,?_⟩
      have hprod := prod hb
      have hh := segment_two_le (hlegal bad hb)
      cases he : f bad with
      | nil => simp [he] at hprod; omega
      | cons p t =>
        cases t with
        | nil =>
          have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (he ▸ List.mem_cons_self)
          simp [he] at hprod
          exact (hcomp (hprod ▸ hp)).elim
        | cons q t => simp
    · have e : ((segs.map f).map List.prod).map toDigits = segs := by
        simp only [List.map_map]
        conv_rhs => rw [← List.map_id segs]
        exact List.map_congr_left (fun s h => by simp [Function.comp_apply, prod h, digits_of_segment (hlegal s h) (hd h)])
      simpa only [word, e, hs, decode]
    · congr 1
      unfold word
      rw [List.map_flatten, List.flatten_flatten, List.map_map]
      congr 1
      simp only [List.map_map]
      exact List.map_congr_left (fun s h => image_eq_factor_word (hlegal s h) (hd h))
  · rintro ⟨groups, hgood, ⟨g,hg,hl⟩, rfl, rfl⟩
    have hfac {l} (h : l ∈ groups) : l.prod.primeFactorsList = l := by
      have good := hgood l h
      exact (Nat.primeFactorsList_unique rfl good.2.1).symm.eq_of_sortedLE
        (Nat.primeFactorsList_sorted _) good.2.2
    have htwo {l} (h : l ∈ groups) : 2 ≤ l.prod := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l (hgood l h).1
      have hmem : p ∈ l.prod.primeFactorsList := by rwa [hfac h]
      exact le_trans ((hgood l h).2.1 p hp).two_le (Nat.le_of_mem_primeFactorsList hmem)
    have hnot : ¬g.prod.Prime := by
      intro pp
      have e := (Nat.primeFactorsList_prime pp).symm.trans (hfac hg)
      have := congrArg List.length e
      simp at this
      omega
    have step := local_move [] (groups.map List.prod) [] (by simp)
      (fun v h => by obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h; exact htwo hl)
      ⟨g.prod, List.mem_map.mpr ⟨g,hg,rfl⟩, hnot⟩
    have e : (((groups.map List.prod).map toDigits).map image).flatten = word groups.flatten := by
      unfold word
      rw [List.map_flatten, List.flatten_flatten]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro l hl
      have himg := image_eq_factor_word (legal (htwo hl))
        (fun d hd => Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using hd))
      simpa [Function.comp_apply, word, decode, hfac hl] using himg
    simpa only [show word [] = [] from rfl, List.nil_append, List.append_nil, e] using step

end A401163.Normalization
