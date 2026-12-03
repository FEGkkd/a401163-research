import OMAReductions.R_oeis_a401163_R2

-- Credit: @FEGkkd

/- Growth.lean -/
section GrowthPart
namespace OMA.S_oeis_a401163
namespace Growth

lemma appendVal (a b : List ℕ) :
    val (a ++ b) = val a * 10 ^ b.length + val b := by
  simp [val, Nat.ofDigits_append, Nat.mul_comm, Nat.add_comm]

lemma decode (n : ℕ) : val (toDigits n) = n := by
  simp [val, toDigits, Nat.ofDigits_digits]

def enc (l : List ℕ) := (l.map toDigits).flatten

lemma bound (l : List ℕ) : val (enc l) < 10 ^ (enc l).length := by
  unfold val
  rw [← List.length_reverse (as := enc l)]
  apply Nat.ofDigits_lt_base_pow_length (by decide)
  intro x hx
  simp only [List.mem_reverse, enc, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨p, _, rfl⟩, hp⟩ := hx
  exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using hp)

lemma productBound (a : ℕ) (l : List ℕ) (h : ∀ x ∈ a::l, 0 < x) :
    (a::l).prod ≤ val (enc (a::l)) ∧
    (l ≠ [] → (a::l).prod < val (enc (a::l))) := by
  induction l generalizing a with
  | nil => simp [enc, decode]
  | cons b t ih =>
    have hb := (ih b (fun x hx => h x (by simp [hx]))).1
    have hsum := bound (b::t)
    have ha := h a (by simp)
    have hmul := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hb hsum) ha
    change a * (b::t).prod ≤ val (toDigits a ++ enc (b::t)) ∧ _
    rw [appendVal, decode]
    constructor
    · omega
    · intro _
      change a * (b::t).prod < val (toDigits a ++ enc (b::t))
      rw [appendVal, decode]
      omega

lemma seg (s : List ℕ) (h : LegalSeg s) :
    s.length ≤ (image s).length ∧ val s ≤ val (image s) ∧
    (¬ (val s).Prime → val s < val (image s)) := by
  by_cases hp : (val s).Prime
  · simp [image, hp]
  rw [image, if_neg hp]
  change s.length ≤ (enc _).length ∧ val s ≤ val (enc _) ∧ _
  obtain ⟨hn, hh, h1⟩ := h
  cases s with
  | nil => contradiction
  | cons d t =>
    have hd : d ≠ 0 := by simpa using hh
    have hv : val (d::t) = d * 10 ^ t.length + val t := by
      simpa [val, Nat.ofDigits] using appendVal [d] t
    have hlow : 10 ^ t.length ≤ val (d::t) := by
      rw [hv]
      exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)
    let n := val (d::t)
    have hpos : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 10 ^ t.length) hlow).ne'
    have hprod := Nat.prod_primeFactorsList hpos
    have hstrict : n < val (enc n.primeFactorsList) := by
      cases e : n.primeFactorsList with
      | nil => simp [e] at hprod; exact False.elim (h1 hprod.symm)
      | cons a l =>
        have hpa : a.Prime := Nat.prime_of_mem_primeFactorsList (e ▸ List.mem_cons_self)
        have hne : l ≠ [] := by
          rintro rfl
          simp [e] at hprod
          apply hp
          change n.Prime
          rwa [← hprod]
        rw [← hprod, e]
        exact (productBound a l (fun x hx => (Nat.prime_of_mem_primeFactorsList (e ▸ hx)).pos)).2 hne
    refine ⟨?_, hstrict.le, fun _ => hstrict⟩
    have hpow := lt_of_le_of_lt hlow (lt_trans hstrict (bound _))
    simp only [List.length_cons]
    change t.length + 1 ≤ (enc n.primeFactorsList).length
    by_contra! bad
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : (enc n.primeFactorsList).length ≤ t.length))) hpow

lemma combine (ss : List (List ℕ)) (h : ∀ s ∈ ss, LegalSeg s) :
    ss.flatten.length ≤ (ss.map image).flatten.length ∧
    val ss.flatten ≤ val (ss.map image).flatten ∧
    ((∃ s ∈ ss, ¬ (val s).Prime) → val ss.flatten < val (ss.map image).flatten) := by
  induction ss with
  | nil => simp
  | cons s t ih =>
    obtain ⟨hs, hv, hlt⟩ := seg s (h _ (by simp))
    obtain ⟨ht, hw, hi⟩ := ih (fun x hx => h _ (by simp [hx]))
    simp only [List.flatten_cons, List.map_cons, List.length_append, appendVal]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) ht
    have hm := Nat.mul_le_mul hv hpow
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨x, hx, hn⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have hm' := Nat.mul_lt_mul_of_pos_right (hlt hn) (by positivity : 0 < 10 ^ t.flatten.length)
      have hm'' := Nat.mul_le_mul_left (val (image x)) hpow
      omega
    · have := hi ⟨x, hx, hn⟩
      omega

theorem step_lt {n m : ℕ} (e : Step n m) : n < m := by
  obtain ⟨ss, hf, hl, hc, rfl⟩ := e
  simpa [hf, decode] using (combine ss hl).2.2 hc

end Growth
end OMA.S_oeis_a401163
end GrowthPart

/- Alphabet.lean -/
section AlphabetPart
open OMA.S_oeis_a401163
namespace Alphabet
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def word (l : List ℕ) := (l.map toDigits).flatten
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma word_append (a b : List ℕ) : word (a++b) = word a ++ word b := by simp [word]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma word_cons (a : ℕ) (b : List ℕ) : word (a::b) = toDigits a ++ word b := rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma decode (n : ℕ) : val (toDigits n) = n := by simp [val,toDigits,Nat.ofDigits_digits]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma canonical (l : List ℕ) : toDigits (val (word l)) = word l := by
  induction l with
  | nil => decide
  | cons a t ih =>
    rw [word_cons, ← ih]
    generalize val (word t) = b
    unfold val toDigits
    simp only [List.reverse_append,List.reverse_reverse,Nat.ofDigits_digits_append_digits]
    rw [← Nat.digits_append_digits (by decide : 0 < 10), List.reverse_append]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma legal {n : ℕ} (hn : 2 ≤ n) : LegalSeg (toDigits n) := by
  have h : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  refine ⟨by simpa [toDigits] using h, ?_, by rw [decode]; omega⟩
  simp only [toDigits,List.head?_reverse,List.getLast?_eq_some_getLast h,ne_eq,Option.some.injEq]
  exact Nat.getLast_digit_ne_zero _ (by omega)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma keep (l : List ℕ) (h : ∀ n ∈ l, Nat.Prime n) :
    ((l.map toDigits).map image).flatten = word l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hp := h a (by simp)
    simp only [List.map_cons,List.flatten_cons,word_cons]
    rw [ih (fun n hn => h n (by simp [hn]))]
    simp [image,decode,hp]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma local_move (A C B : List ℕ) (h : ∀ x ∈ A++B, Nat.Prime x)
    (hc : ∀ x ∈ C, 2 ≤ x) (hn : ∃ x ∈ C, ¬Nat.Prime x) :
    Step (val (word A ++ word C ++ word B))
      (val (word A ++ ((C.map toDigits).map image).flatten ++ word B)) := by
  let ss := (A ++ C ++ B).map toDigits
  refine ⟨ss, ?_, ?_, ?_, ?_⟩
  · change word (A++C++B) = _
    simpa only [word_append] using (canonical (A++C++B)).symm
  · intro s hs
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_append] at hn
    rcases hn with (ha|hc')|hb
    · exact legal (h n (by simp [ha])).two_le
    · exact legal (hc n hc')
    · exact legal (h n (by simp [hb])).two_le
  · obtain ⟨n,hn,hp⟩ := hn
    exact ⟨toDigits n, List.mem_map.mpr ⟨n,by simp [hn],rfl⟩, by simpa [decode] using hp⟩
  · simp only [ss,List.map_append,List.flatten_append]
    rw [keep A (fun n hn => h n (by simp [hn])), keep B (fun n hn => h n (by simp [hn]))]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def alphabet (d : ℕ) := d=3737 ∨ d=7117 ∨ d=7711
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
def tokens (d : ℕ) := if d=3737 then [3,7,37] else if d=7117 then [7,11,7] else [7,7,11]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma tokens_ok {d : ℕ} (h : alphabet d) : word (tokens d) = toDigits d ∧ ∀ x ∈ tokens d, Nat.Prime x := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma pump (A B : List ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) :
    Step (val (word A ++ [3,3,3] ++ word B)) (val (word A ++ [3,3,3,7] ++ word B)) := by
  have h' := local_move A [333] B h (by decide +kernel) ⟨333,by decide,by decide⟩
  rw [show word [333] = [3,3,3] by decide +kernel, show (([333].map toDigits).map image).flatten = [3,3,3,7] by decide +kernel] at h'
  exact h'

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma switch (A B : List ℕ) (d : ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) (hd : alphabet d) :
    Step (val (word A ++ [7,7,7] ++ word B)) (val (word A ++ toDigits d ++ word B)) := by
  rcases hd with rfl|rfl|rfl
  · rw [← show word [777] = [7,7,7] by decide +kernel, ← show (([777].map toDigits).map image).flatten = toDigits 3737 by decide +kernel]
    exact local_move A [777] B h (by decide +kernel) ⟨777,by decide,by decide⟩
  · rw [← show word [77,7] = [7,7,7] by decide +kernel, ← show (([77,7].map toDigits).map image).flatten = toDigits 7117 by decide +kernel]
    exact local_move A [77,7] B h (by decide +kernel) ⟨77,by decide,by decide⟩
  · rw [← show word [7,77] = [7,7,7] by decide +kernel, ← show (([7,77].map toDigits).map image).flatten = toDigits 7711 by decide +kernel]
    exact local_move A [7,77] B h (by decide +kernel) ⟨77,by decide,by decide⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma insert_block (A B : List ℕ) (d : ℕ) (h : ∀ x ∈ A++B, Nat.Prime x) (hd : alphabet d) :
    Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B))
      (val (word A ++ [3,3,3] ++ toDigits d ++ word B)) := by
  have h7 : Nat.Prime 7 := by decide
  have h3 : Nat.Prime 3 := by decide
  have e1 := pump A B h
  have e2 := pump A (7::B) (by simpa [List.mem_append, or_assoc, h7] using
    (show ∀ x, x ∈ A ∨ x = 7 ∨ x ∈ B → Nat.Prime x from by
      intro x hx; rcases hx with ha | rfl | hb
      · exact h _ (by simp [ha])
      · exact h7
      · exact h _ (by simp [hb])))
  have hctx : ∀ x ∈ A ++ (7::7::B), Nat.Prime x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with ha | rfl | rfl | hb
    · exact h _ (by simp [ha])
    · exact h7
    · exact h7
    · exact h _ (by simp [hb])
  have e3 := pump A (7::7::B) hctx
  have e4 := switch (A++[3,3,3]) B d (by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rcases hx with (ha | rfl) | hb
    · exact h _ (by simp [ha])
    · exact h3
    · exact h _ (by simp [hb])) hd
  have seven : toDigits 7 = [7] := by decide
  have threes : word [3,3,3] = [3,3,3] := by decide
  simp only [word_cons,seven,word_append,threes,List.append_assoc,List.cons_append,List.nil_append] at e1 e2 e3 e4 ⊢
  exact (((Relation.TransGen.single e1).tail e2).tail e3).tail e4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma pack (w : List ℕ) (h : ∀ d ∈ w, alphabet d) :
    ∃ T : List ℕ, word T = word w ∧ ∀ x ∈ T, Nat.Prime x := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons d t ih =>
    obtain ⟨T,hw,ht⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨hd,hp⟩ := tokens_ok (h d (by simp))
    refine ⟨tokens d ++ T, by simp [hd,hw], ?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hp x) (ht x)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem embedding :
  ∀ A B w : List ℕ, (∀ t ∈ A ++ B, Nat.Prime t) →
    w ≠ [] → (∀ d ∈ w, d = 3737 ∨ d = 7117 ∨ d = 7711) →
    Relation.TransGen Step
      (val ((A.map toDigits).flatten ++ [3,3,3] ++ (B.map toDigits).flatten))
      (val ((A.map toDigits).flatten ++ [3,3,3] ++ (w.map toDigits).flatten ++
        (B.map toDigits).flatten)) := by
  intro A B w hctx hnon hall
  change Relation.TransGen Step (val (word A ++ [3,3,3] ++ word B))
    (val (word A ++ [3,3,3] ++ word w ++ word B))
  induction w with
  | nil => contradiction
  | cons d t ih =>
    have hd := hall d (by simp)
    have ht : ∀ x ∈ t, alphabet x := fun x hx => hall x (by simp [hx])
    by_cases he : t = []
    · subst t
      simpa only [word_cons, show word [] = [] from rfl, List.append_nil] using insert_block A B d hctx hd
    · have first := ih he ht
      obtain ⟨T,hw,hp⟩ := pack t ht
      have last := insert_block A (T++B) d (by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with ha | hm | hb
        · exact hctx _ (by simp [ha])
        · exact hp x hm
        · exact hctx _ (by simp [hb])) hd
      simp only [word_append,hw,word_cons,List.append_assoc] at last first ⊢
      exact first.trans last

end Alphabet
end AlphabetPart

/- Tail.lean -/
section TailPart
namespace A401163

/-- The leftDigits product of the factorization cannot be small and nontrivial
when both the input and its last prime factor have sufficiently long 00...01 tails. -/
lemma incompatible_tails {x q C k l b : ℕ}
    (hx : x % 10^k = 1) (hq : q % 10^l = 1)
    (hxq : x = C*q) (hk : b ≤ k) (hl : b ≤ l)
    (hC : 2 ≤ C) (hsmall : C < 10^b) : False := by
  have hbase : 1 < 10^b := by omega
  have h1k : 1 < 10^k := lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide) hk)
  have h1l : 1 < 10^l := lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by decide) hl)
  have ex : Nat.ModEq (10^k) x 1 := by
    change x % 10^k = 1 % 10^k
    rwa [Nat.mod_eq_of_lt h1k]
  have eq : Nat.ModEq (10^l) q 1 := by
    change q % 10^l = 1 % 10^l
    rwa [Nat.mod_eq_of_lt h1l]
  have exb := ex.of_dvd (pow_dvd_pow 10 hk)
  have eqb := eq.of_dvd (pow_dvd_pow 10 hl)
  have ec : Nat.ModEq (10^b) x C := by simpa [hxq] using eqb.mul_left C
  have hb := ec.symm.trans exb
  change C % 10^b = 1 % 10^b at hb
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hbase] at hb
  omega

end A401163
end TailPart

/- round2/Amplification.lean -/
section AmplificationPart
open OMA.S_oeis_a401163
open Alphabet
namespace A401163.RoundTwo

lemma fragment {C : List ℕ} {src dst : ℕ} (A B : List ℕ)
    (ctx : ∀ p ∈ A ++ B, Nat.Prime p)
    (legal : ∀ n ∈ C, 2 ≤ n) (change : ∃ n ∈ C, ¬Nat.Prime n)
    (hin : word C = toDigits src)
    (hout : ((C.map toDigits).map image).flatten = toDigits dst) :
    Step (val (word A ++ toDigits src ++ word B))
      (val (word A ++ toDigits dst ++ word B)) := by
  simpa only [hin,hout] using local_move A C B ctx legal change

end A401163.RoundTwo
end AmplificationPart

/- round3/Absorption.lean -/
section AbsorptionPart
open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)

namespace A401163.RoundThree


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
abbrev Edge (A B : List ℕ) (s t : ℕ) :=
  Step (val (word A ++ toDigits s ++ word B)) (val (word A ++ toDigits t ++ word B))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
abbrev Path (A B : List ℕ) (s t : ℕ) :=
  Relation.TransGen Step (val (word A ++ toDigits s ++ word B))
    (val (word A ++ toDigits t ++ word B))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma factorImage {n : ℕ} {fs : List ℕ} (hn : ¬Nat.Prime n)
    (hprod : fs.prod = n) (hprime : ∀ p ∈ fs, Nat.Prime p)
    (hs : fs.Pairwise (· ≤ ·)) : image (toDigits n) = word fs := by
  have eq := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hprod hprime)
  simp only [image, Alphabet.decode, if_neg hn, ← eq, word]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb2 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3332 33333333333 := by
  have e0 : Edge A B 3332 32283 := by exact A401163.RoundTwo.fragment (C := [3, 332]) _ _ ctx (by decide +kernel) ⟨332, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 32283 322273 := by exact A401163.RoundTwo.fragment (C := [3, 2, 28, 3]) _ _ ctx (by decide +kernel) ⟨28, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 322273 3171313 := by exact A401163.RoundTwo.fragment (C := [3, 2227, 3]) _ _ ctx (by decide +kernel) ⟨2227, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 3171313 3374633 := by exact A401163.RoundTwo.fragment (C := [3, 17131, 3]) _ _ ctx (by decide +kernel) ⟨17131, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 3374633 32187333 := by exact A401163.RoundTwo.fragment (C := [3, 3746, 3, 3]) _ _ ctx (by decide +kernel) ⟨3746, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 32187333 33333333333 := by exact A401163.RoundTwo.fragment (C := [3, 2187, 3, 3, 3]) _ _ ctx (by decide +kernel) ⟨2187, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb5 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3335 3333333333 := by
  have e0 : Edge A B 3335 31157 := by exact A401163.RoundTwo.fragment (C := [33, 35]) _ _ ctx (by decide +kernel) ⟨33, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 31157 31389 := by exact A401163.RoundTwo.fragment (C := [3, 1157]) _ _ ctx (by decide +kernel) ⟨1157, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 31389 310463 := by exact A401163.RoundTwo.fragment (C := [31389]) _ _ ctx (by decide +kernel) ⟨31389, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 310463 325233 := by exact A401163.RoundTwo.fragment (C := [3, 1046, 3]) _ _ ctx (by decide +kernel) ⟨1046, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 325233 3372933 := by exact A401163.RoundTwo.fragment (C := [32523, 3]) _ _ ctx (by decide +kernel) ⟨32523, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 3372933 3333333333 := by exact A401163.RoundTwo.fragment (C := [3, 3, 729, 3, 3]) _ _ ctx (by decide +kernel) ⟨729, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb7 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 3337 3333333333 := by
  have e0 : Edge A B 3337 4771 := by exact A401163.RoundTwo.fragment (C := [3337]) _ _ ctx (by decide +kernel) ⟨3337, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 4771 22771 := by exact A401163.RoundTwo.fragment (C := [4, 7, 71]) _ _ ctx (by decide +kernel) ⟨4, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 22771 211771 := by exact A401163.RoundTwo.fragment (C := [22, 7, 71]) _ _ ctx (by decide +kernel) ⟨22, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 211771 279149 := by exact A401163.RoundTwo.fragment (C := [2, 11771]) _ _ ctx (by decide +kernel) ⟨11771, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 279149 2792733 := by exact A401163.RoundTwo.fragment (C := [2, 79, 14, 9]) _ _ ctx (by decide +kernel) ⟨14, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 2792733 3333333333 := by exact A401163.RoundTwo.fragment (C := [27, 9, 27, 3, 3]) _ _ ctx (by decide +kernel) ⟨27, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb11 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 333311 33333333333 := by
  have e0 : Edge A B 333311 3371143 := by exact A401163.RoundTwo.fragment (C := [3, 3, 3311]) _ _ ctx (by decide +kernel) ⟨3311, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 3371143 3753273 := by exact A401163.RoundTwo.fragment (C := [3, 371, 14, 3]) _ _ ctx (by decide +kernel) ⟨371, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 3753273 333139013 := by
    have hc : ¬Nat.Prime 375327 := by norm_num
    have hi : image (toDigits 375327) = word [3,3,3,13901] :=
      factorImage hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact fragment (C := [375327,3]) A B ctx (by decide +kernel)
      ⟨375327, by decide, hc⟩ (by decide +kernel) (by
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hi] <;>
          decide +kernel)
  have e3 : Edge A B 333139013 333147833 := by exact A401163.RoundTwo.fragment (C := [3331, 3901, 3]) _ _ ctx (by decide +kernel) ⟨3901, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 333147833 333273933 := by exact A401163.RoundTwo.fragment (C := [3, 3, 3, 1478, 3, 3]) _ _ ctx (by decide +kernel) ⟨1478, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 333273933 33333333333 := by exact A401163.RoundTwo.fragment (C := [3, 3, 3, 27, 3, 9, 3, 3]) _ _ ctx (by decide +kernel) ⟨27, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb13 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33313 3333333333 := by
  have e0 : Edge A B 33313 74759 := by exact A401163.RoundTwo.fragment (C := [33313]) _ _ ctx (by decide +kernel) ⟨33313, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 74759 237759 := by exact A401163.RoundTwo.fragment (C := [74, 7, 59]) _ _ ctx (by decide +kernel) ⟨74, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 237759 261619 := by exact A401163.RoundTwo.fragment (C := [2, 37759]) _ _ ctx (by decide +kernel) ⟨37759, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 261619 2431433 := by exact A401163.RoundTwo.fragment (C := [2, 61619]) _ _ ctx (by decide +kernel) ⟨61619, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 2431433 2432733 := by exact A401163.RoundTwo.fragment (C := [2, 43, 14, 3, 3]) _ _ ctx (by decide +kernel) ⟨14, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 2432733 3333333333 := by exact A401163.RoundTwo.fragment (C := [243, 27, 3, 3]) _ _ ctx (by decide +kernel) ⟨243, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb17 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33317 33333333333 := by
  have e0 : Edge A B 33317 333717 := by exact A401163.RoundTwo.fragment (C := [333, 17]) _ _ ctx (by decide +kernel) ⟨333, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 333717 3311239 := by exact A401163.RoundTwo.fragment (C := [3, 33717]) _ _ ctx (by decide +kernel) ⟨33717, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 3311239 33134133 := by exact A401163.RoundTwo.fragment (C := [331, 123, 9]) _ _ ctx (by decide +kernel) ⟨123, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 33134133 333314933 := by exact A401163.RoundTwo.fragment (C := [3, 3, 1341, 3, 3]) _ _ ctx (by decide +kernel) ⟨1341, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e4 : Edge A B 333314933 3333273333 := by exact A401163.RoundTwo.fragment (C := [3, 3, 3, 3, 14, 9, 3, 3]) _ _ ctx (by decide +kernel) ⟨14, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 3333273333 33333333333 := by exact A401163.RoundTwo.fragment (C := [3, 3, 3, 3, 27, 3, 3, 3, 3]) _ _ ctx (by decide +kernel) ⟨27, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem absorb19 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 33319 3333333333 := by
  have e0 : Edge A B 33319 3111129 := by exact A401163.RoundTwo.fragment (C := [33, 319]) _ _ ctx (by decide +kernel) ⟨33, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e1 : Edge A B 3111129 3337343 := by exact A401163.RoundTwo.fragment (C := [3, 111, 129]) _ _ ctx (by decide +kernel) ⟨111, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e2 : Edge A B 3337343 33117343 := by exact A401163.RoundTwo.fragment (C := [3, 33, 73, 43]) _ _ ctx (by decide +kernel) ⟨33, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e3 : Edge A B 33117343 33271433 := by
    have hc : ¬Nat.Prime 117343 := by norm_num
    have hi : image (toDigits 117343) = word [271,433] :=
      factorImage hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact fragment (C := [3,3,117343]) A B ctx (by decide +kernel)
      ⟨117343, by decide, hc⟩ (by decide +kernel) (by
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hi] <;>
          decide +kernel)
  have e4 : Edge A B 33271433 33272733 := by exact A401163.RoundTwo.fragment (C := [3, 3, 2, 7, 14, 3, 3]) _ _ ctx (by decide +kernel) ⟨14, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have e5 : Edge A B 33272733 3333333333 := by exact A401163.RoundTwo.fragment (C := [3, 3, 27, 27, 3, 3]) _ _ ctx (by decide +kernel) ⟨27, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (((((Relation.TransGen.single (show Step _ _ from e0)).tail e1).tail e2).tail e3).tail e4).tail e5
  exact path

end A401163.RoundThree
end AbsorptionPart

/- round3/Conductor.lean -/
section ConductorPart
open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)

namespace A401163.RoundThree

def repdigit (n : ℕ) := val (List.replicate n 3)

private lemma word_threes (n : ℕ) :
    word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

private lemma prime_context (k : ℕ) :
    ∀ p ∈ List.replicate k 3 ++ ([] : List ℕ), Nat.Prime p := by
  intro p hp
  have h : p ∈ List.replicate k (3 : ℕ) := by simpa using hp
  have eq : p = 3 := List.eq_of_mem_replicate h
  rw [eq]
  decide

theorem grow6 (n : ℕ) (hn : 5 ≤ n) :
    Relation.TransGen Step (repdigit n) (repdigit (n + 6)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have start : Edge A [] 33333 333311 := by
    exact A401163.RoundTwo.fragment (C := [3, 3, 3, 33]) _ _ (prime_context k) (by decide +kernel) ⟨33, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb11 A [] (prime_context k))
  change Relation.TransGen Step (val (word A ++ toDigits 33333 ++ word []))
    (val (word A ++ toDigits 33333333333 ++ word [])) at path
  simpa only [repdigit, A, word_threes, show word [] = [] from rfl, List.append_nil,
    show toDigits 33333 = List.replicate 5 3 by decide +kernel,
    show toDigits 33333333333 = List.replicate 11 3 by decide +kernel,
    Nat.add_assoc, show 5 + 6 = 11 by decide, List.replicate_add] using path

theorem grow7 (n : ℕ) (hn : 3 ≤ n) :
    Relation.TransGen Step (repdigit n) (repdigit (n + 7)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have start : Edge A [] 333 3337 := by
    exact A401163.RoundTwo.fragment (C := [333]) _ _ (prime_context k) (by decide +kernel) ⟨333, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  have path := (Relation.TransGen.single (show Step _ _ from start)).trans (absorb7 A [] (prime_context k))
  change Relation.TransGen Step (val (word A ++ toDigits 333 ++ word []))
    (val (word A ++ toDigits 3333333333 ++ word [])) at path
  simpa only [repdigit, A, word_threes, show word [] = [] from rfl, List.append_nil,
    show toDigits 333 = List.replicate 3 3 by decide +kernel,
    show toDigits 3333333333 = List.replicate 10 3 by decide +kernel,
    Nat.add_assoc, show 3 + 7 = 10 by decide, List.replicate_add] using path

private lemma extend6 {x n : ℕ} (path : Relation.TransGen Step x (repdigit n))
    (hn : 5 ≤ n) (a : ℕ) : Relation.TransGen Step x (repdigit (n + 6 * a)) := by
  induction a with
  | zero => simpa using path
  | succ a ih =>
    rw [show n + 6 * (a + 1) = n + 6 * a + 6 by omega]
    exact ih.trans (grow6 _ (by omega))

private lemma extend7 {x n : ℕ} (path : Relation.TransGen Step x (repdigit n))
    (hn : 3 ≤ n) (a : ℕ) : Relation.TransGen Step x (repdigit (n + 7 * a)) := by
  induction a with
  | zero => simpa using path
  | succ a ih =>
    rw [show n + 7 * (a + 1) = n + 7 * a + 7 by omega]
    exact ih.trans (grow7 _ (by omega))

private lemma represent (d : ℕ) (hd : 30 ≤ d) : ∃ a b : ℕ, d = 6 * a + 7 * b := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hs : d < 36
    · exact ⟨35 - d, d - 30, by omega⟩
    · obtain ⟨a,b,hab⟩ := ih (d - 6) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

theorem conductor {n m : ℕ} (hn : 5 ≤ n) (hm : n + 30 ≤ m) :
    Relation.TransGen Step (repdigit n) (repdigit m) := by
  obtain ⟨a, b, hab⟩ := represent (m - n) (by omega)
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [show m = (n + 7) + 7 * b by omega]
      exact extend7 (grow7 n (by omega)) (by omega) b
  | succ a =>
    rw [show m = (n + 6 + 6 * a) + 7 * b by omega]
    exact extend7 (extend6 (grow6 n hn) (by omega) a) (by omega) b

end A401163.RoundThree
end ConductorPart

theorem OMA.solution : OMA.R_oeis_a401163_R2.H2 := by
  intro n m hn hm
  exact A401163.RoundThree.conductor hn hm
