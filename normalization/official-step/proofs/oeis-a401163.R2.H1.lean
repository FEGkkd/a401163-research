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

/- round3/Sweep.lean -/
section SweepPart
open OMA.S_oeis_a401163 Alphabet

namespace A401163.RoundThree

def small (t : ℕ) : Prop := t ∈ [2,3,5,7,11,13,17,19]

def cursor (n : ℕ) (tail : List ℕ) := val (List.replicate n 3 ++ word tail)

private lemma prefix_digits (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

private def Eats (t : ℕ) := ∀ (n : ℕ), 4 ≤ n → ∀ (B : List ℕ),
  (∀ p ∈ B, Nat.Prime p) → ∃ k, n ≤ k ∧ Relation.ReflTransGen Step (cursor n (t :: B)) (cursor k B)

private lemma use_macro {u v t src dst : ℕ}
    (hu : u ≤ 4) (hv : u ≤ v)
    (hs : toDigits src = List.replicate u 3 ++ toDigits t)
    (ht : toDigits dst = List.replicate v 3)
    (edges : ∀ A B, (∀ p ∈ A ++ B, Nat.Prime p) → Path A B src dst) : Eats t := by
  intro n hn B hB
  obtain ⟨k, rfl⟩ : ∃ k, n = k + u := ⟨n-u, by omega⟩
  let A := List.replicate k (3 : ℕ)
  have hctx : ∀ p ∈ A ++ B, Nat.Prime p := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · have heq : p = 3 := List.eq_of_mem_replicate h
      rw [heq]
      decide
    · exact hB _ h
  have path := edges A B hctx
  change Relation.TransGen Step (val (word A ++ toDigits src ++ word B))
    (val (word A ++ toDigits dst ++ word B)) at path
  refine ⟨k + v, by omega, ?_⟩
  simpa only [cursor, A, prefix_digits, hs, ht, List.replicate_add,
    word_cons, List.append_assoc] using path.to_reflTransGen

private lemma eats_small {t : ℕ} (ht : small t) : Eats t := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use_macro (u := 3) (v := 11) (src := 3332) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb2
  · intro n hn B hB
    refine ⟨n + 1, by omega, ?_⟩
    have eq : cursor n (3 :: B) = cursor (n + 1) B := by
      simp [cursor, List.replicate_add, word_cons, show toDigits 3 = [3] by decide,
        List.append_assoc]
    rw [eq]
  · exact use_macro (u := 3) (v := 10) (src := 3335) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb5
  · exact use_macro (u := 3) (v := 10) (src := 3337) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb7
  · exact use_macro (u := 4) (v := 11) (src := 333311) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb11
  · exact use_macro (u := 3) (v := 10) (src := 33313) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb13
  · exact use_macro (u := 3) (v := 11) (src := 33317) (dst := 33333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb17
  · exact use_macro (u := 3) (v := 10) (src := 33319) (dst := 3333333333)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) absorb19

private lemma small_prime {p : ℕ} (hp : small p) : Nat.Prime p := by
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A pure run digests any finite list of small prime tokens. -/
theorem sweep (L : List ℕ) (hL : ∀ t ∈ L, small t) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m, n ≤ m ∧ Relation.ReflTransGen Step (cursor n L) (repdigit m) := by
  induction L generalizing n with
  | nil =>
    refine ⟨n, le_rfl, ?_⟩
    simpa only [cursor, repdigit, show word [] = [] from rfl, List.append_nil] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen Step (repdigit n) (repdigit n))
  | cons t L ih =>
    have htail : ∀ p ∈ L, small p := fun p hp => hL p (by simp [hp])
    obtain ⟨k, hk, head⟩ := eats_small (hL t (by simp)) n hn L
      (fun p hp => small_prime (htail p hp))
    obtain ⟨m, hm, tail⟩ := ih htail k (by omega)
    exact ⟨m, le_trans hk hm, head.trans tail⟩

end A401163.RoundThree
end SweepPart

/- round3/TailDescent.lean -/
section TailDescentPart
namespace A401163.RoundThree

/-- A nontrivial last factor of a short-coefficient number cannot keep its full tail. -/
theorem shorter_exception {m c t q : ℕ} (hm : 1 < m) (hc : c < m)
    (ht : 2 ≤ t) (hq : 1 < q) (h : c * m + 1 = t * q) :
    q % m ≠ 1 := by
  intro he
  have hmq : m ≤ q := by
    by_contra! hsmall
    rw [Nat.mod_eq_of_lt hsmall] at he
    omega
  have htc : t ≤ c := by
    by_contra! hbig
    have bound := Nat.mul_le_mul (show c + 1 ≤ t by omega) hmq
    rw [← h] at bound
    nlinarith
  have hx : (c * m + 1) % m = 1 := by simp [Nat.mod_eq_of_lt hm]
  rw [h, Nat.mul_mod, he, Nat.mul_one, Nat.mod_mod,
    Nat.mod_eq_of_lt (lt_of_le_of_lt htc hc)] at hx
  omega

end A401163.RoundThree
end TailDescentPart

/- round8/Crossing.lean -/
section CrossingPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.RoundEight


set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
def after (x : ℕ) (B : List ℕ) := val (toDigits x ++ word B)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem value_append (s t : List ℕ) :
    val (s ++ t) = val t + 10^t.length * val s := by
  simp [val, List.reverse_append, Nat.ofDigits_append]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem after_digits (x : ℕ) (B : List ℕ) :
    toDigits (after x B) = toDigits x ++ word B := by
  exact canonical (x :: B)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem freeze_step {x y : ℕ} (e : Step x y) (B : List ℕ)
    (hb : ∀ p ∈ B, Nat.Prime p) : Step (after x B) (after y B) := by
  obtain ⟨ss, hin, hlegal, ⟨s, hs, hc⟩, rfl⟩ := e
  refine ⟨ss ++ B.map toDigits, ?_, ?_, ⟨s, List.mem_append_left _ hs, hc⟩, ?_⟩
  · simp only [List.flatten_append, hin, after_digits, word]
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hlegal t h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact legal (hb p hp).two_le
  · rw [List.map_append, List.flatten_append, keep B hb]
    simp only [after, value_append, decode]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem freeze_path {x y : ℕ} (e : Relation.TransGen Step x y)
    (B : List ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    Relation.TransGen Step (after x B) (after y B) := by
  induction e with
  | single h => exact .single (freeze_step h B hb)
  | tail _ h ih => exact ih.tail (freeze_step h B hb)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem conductor_with_tail {j b : ℕ} (hj : 5 ≤ j) (hb : j+30 ≤ b)
    (B : List ℕ) (hB : ∀ p ∈ B, Nat.Prime p) :
    Relation.TransGen Step (after (repdigit j) B) (after (repdigit b) B) :=
  freeze_path (conductor hj hb) B hB

end A401163.RoundEight
end CrossingPart

/- normalization/FactorGroups.lean -/
section FactorGroupsPart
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
end FactorGroupsPart

/- normalization/DecimalUnits.lean -/
section DecimalUnitsPart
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


end A401163.Normalization
end DecimalUnitsPart

/- normalization/ActiveTokens.lean -/
section ActiveTokensPart
namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

/-- A marked sequence of three prime tokens in a word of prime tokens. -/
def Active (n : ℕ) : Prop :=
  ∃ A B : List ℕ, (∀ x ∈ A ++ B, Nat.Prime x) ∧
    n = val (word A ++ [3,3,3] ++ word B)

private theorem triple_of_count (L : List ℕ) (hs : L.Pairwise (· ≤ ·))
    (hc : 3 ≤ L.count 3) : ∃ U V, L = U ++ [3,3,3] ++ V := by
  induction L with
  | nil => simp at hc
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    by_cases small : 3 ≤ L.count 3
    · obtain ⟨U,V,h⟩ := ih hl small
      exact ⟨a::U,V,by simp [h]⟩
    · have a3 : a = 3 := by
        by_contra ne
        simp [ne] at hc
        omega
      subst a
      cases L with
      | nil => simp at hc
      | cons b L =>
        obtain ⟨hb,hl'⟩ := List.pairwise_cons.mp hl
        have b3 : b = 3 := by
          have lo := ha b (by simp)
          by_contra neq
          have nb : 3 ∉ L := fun h => by have := hb 3 h; omega
          simp [neq,List.count_eq_zero.mpr nb] at hc
        subst b
        cases L with
        | nil => simp at hc
        | cons c L =>
          have c3 : c = 3 := by
            have lo := hb c (by simp)
            have h' := (List.pairwise_cons.mp hl').1
            by_contra neq
            have nc : 3 ∉ L := fun h => by have := h' 3 h; omega
            simp [neq,List.count_eq_zero.mpr nc] at hc
          subst c
          exact ⟨[],L,rfl⟩

theorem factor_triple {n : ℕ} (hn : 0 < n) (hd : 27 ∣ n) :
    ∃ A B, n.primeFactorsList = A ++ [3,3,3] ++ B := by
  have h := Nat.primeFactorsList_sublist_of_dvd hd hn.ne'
  have cnt := h.count_le 3
  have h27 : Nat.primeFactorsList 27 = [3,3,3] := by decide +kernel
  rw [h27] at cnt
  apply triple_of_count _ (Nat.primeFactorsList_sorted n).pairwise
  simpa using cnt

/-- A large word of tokens contains a nonempty contiguous subword divisible by 27.
The coloring reads the suffix, so the common suffix cancels exactly. -/
theorem divisible_middle (L : List ℕ) (hlen : 27 ≤ L.length) :
    ∃ A M B : List ℕ, L = A ++ M ++ B ∧ M ≠ [] ∧ 27 ∣ val (word M) := by
  let f (i : Fin 28) : Fin 27 := ⟨val (word (L.drop i.val)) % 27, Nat.mod_lt _ (by decide)⟩
  have nInj : ¬Function.Injective f := by
    intro h
    have := Fintype.card_le_of_injective f h
    simp at this
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp nInj
  have move (i j : Fin 28) (hi : i.val < j.val) (eq : f i = f j) :
      ∃ A M B : List ℕ, L = A ++ M ++ B ∧ M ≠ [] ∧ 27 ∣ val (word M) := by
    let M := (L.drop i.val).take (j.val-i.val)
    let B := L.drop j.val
    have d : L.drop i.val = M ++ B := by
      have h := List.take_append_drop (j.val-i.val) (L.drop i.val)
      rw [List.drop_drop, show i.val + (j.val-i.val) = j.val by omega] at h
      exact h.symm
    have md := congrArg Fin.val eq
    change val (word (L.drop i.val)) % 27 = val (word B) % 27 at md
    rw [d, word_append, Growth.appendVal] at md
    have div : 27 ∣ val (word M) * 10 ^ (word B).length := by omega
    refine ⟨L.take i.val,M,B,?_,?_,?_⟩
    · rw [List.append_assoc, ← d, List.take_append_drop]
    · intro e
      have len := congrArg List.length e
      simp [M,List.length_take] at len
      omega
    · exact (show Nat.Coprime 27 (10 ^ (word B).length) from
        (by decide : Nat.Coprime 27 10).pow_right _).dvd_of_dvd_mul_right div
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h|h
  · exact move i j h he
  · exact move j i h he.symm

end A401163.Normalization
end ActiveTokensPart

/- normalization/ActiveEscape.lean -/
section ActiveEscapePart
namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

def factorNext (n : ℕ) : ℕ := val (word n.primeFactorsList)

theorem whole_move {x : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime) :
    Step x (factorNext x) := by
  refine ⟨[toDigits x],by simp,?_,?_,?_⟩
  · simpa using legal hx
  · exact ⟨toDigits x,by simp,by simpa [decode] using hc⟩
  · simp [factorNext,image,decode,hc,word]

/-- Two successive exceptional decimal endings cannot both have small leading
coefficients. This concerns the actual last factor, including a repeated maximum. -/
theorem incompatible_whole {x a b k l c : ℕ}
    (hx : 2 ≤ x) (hc : ¬ x.Prime) (ek : c ≤ k) (el : c ≤ l)
    (base : 1 < 10^c) (small : b < 10^c)
    (xe : x = a * 10^k + 1) (ye : factorNext x = b * 10^l + 1) : False := by
  obtain e | ⟨P,q,he⟩ := List.eq_nil_or_concat' x.primeFactorsList
  · exact ((Nat.primeFactorsList_ne_nil x).mpr (by omega)) e
  have prime_q := Nat.prime_of_mem_primeFactorsList (show q ∈ x.primeFactorsList from by simp [he])
  have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  rw [he,List.prod_append] at hprod
  simp only [List.prod_cons,List.prod_nil,mul_one] at hprod
  have prepr (p) (h : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [he]; simp [h])
  have Cge : 2 ≤ P.prod := by
    cases P with
    | nil => simp at hprod; exact False.elim (hc (hprod ▸ prime_q))
    | cons r t =>
      have r2 := (prepr r (by simp)).two_le
      have tp : 0 < t.prod := List.prod_pos (fun v hv => (prepr v (by simp [hv])).pos)
      change 2 ≤ r * t.prod
      nlinarith
  have Cpre : P.prod ≤ val (word P) := by
    cases P with
    | nil => simp at Cge
    | cons r t => exact (Growth.productBound r t (fun v hv => (prepr v hv).pos)).1
  let h := (toDigits q).length
  let Q := 10^h
  have qb : q < Q := by
    have e := Growth.bound [q]
    simpa [Q,h,Growth.enc,Growth.decode] using e
  have ya : val (word P) * Q + q = b * 10^l + 1 := by
    simpa [factorNext,he,word_append,Growth.appendVal,Q,h,word,decode] using ye
  have hlh : l ≤ h := by
    by_contra! lt
    have hd : Q ∣ 10^l := pow_dvd_pow 10 lt.le
    have hQ : 1 < Q := lt_trans prime_q.one_lt qb
    have my := congrArg (· % Q) ya
    have e : Q ∣ b * 10^l := dvd_mul_of_dvd_right hd _
    simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd e,Nat.mod_eq_of_lt qb,Nat.mod_eq_of_lt hQ] at my
    exact prime_q.ne_one my
  have hd : 10^l ∣ Q := pow_dvd_pow 10 hlh
  have eql : q % 10^l = 1 := by
    have my := congrArg (· % (10^l)) ya
    have e : 10^l ∣ val (word P) * Q := dvd_mul_of_dvd_right hd _
    have m1 : 1 < 10^l := base.trans_le (Nat.pow_le_pow_right (by decide) el)
    simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd e,Nat.mod_eq_of_lt m1] using my
  have Clt : P.prod < 10^c := by
    have hm : 10^l ≤ Q := Nat.pow_le_pow_right (by decide) hlh
    have hp := Nat.mul_le_mul_left (val (word P)) hm
    have q2 := prime_q.two_le
    by_contra! ng
    have hge : b < val (word P) := by omega
    have := Nat.mul_le_mul_right (10^l) hge
    nlinarith [show 0 < 10^l by positivity]
  apply A401163.incompatible_tails (x:=x) (C:=P.prod) (q:=q) (k:=k) (l:=l)
      (b:=c) _ eql hprod.symm ek el Cge Clt
  have m1 := base.trans_le (Nat.pow_le_pow_right (by decide) ek)
  simp [xe,Nat.add_mod,Nat.mod_eq_of_lt m1]

abbrev Hits (x : ℕ) := ∃ y, Relation.ReflTransGen Step x y ∧ (Nat.Prime y ∨ Active y)

/-- It suffices to classify all sufficiently large non-normalized states by a
single decimal exception. The whole-segment trajectory must leave any finite interval. -/
theorem hits_of_large_classification (T c : ℕ) (hc : 1 < 10^c)
    (classify : ∀ x, T ≤ x → ¬Hits x → ∃ a k, c ≤ k ∧ a < 10^c ∧ x = a*10^k+1)
    {n : ℕ} (hn : 2 ≤ n) : Hits n := by
  by_contra bad
  have nohit {u v : ℕ} (m : Relation.ReflTransGen Step u v) (hu : ¬Hits u) : ¬Hits v := by
    rintro ⟨z,p,h⟩
    exact hu ⟨z,m.trans p,h⟩
  have far : ∀ j, ∃ x, j+n ≤ x ∧ Relation.ReflTransGen Step n x := by
    intro j
    induction j with
    | zero => exact ⟨n,by omega,.refl⟩
    | succ j ih =>
      obtain ⟨x,h,p⟩ := ih
      have badx := nohit p bad
      have notp : ¬ x.Prime := fun hx => badx ⟨x,.refl,Or.inl hx⟩
      have m := whole_move (x:=x) (by omega) notp
      have e := Growth.step_lt m
      exact ⟨_,by omega,p.tail m⟩
  obtain ⟨x,big,p⟩ := far T
  have bx := nohit p bad
  have notp : ¬x.Prime := fun hp => bx ⟨x,.refl,Or.inl hp⟩
  have m := whole_move (x:=x) (by omega) notp
  have ygt := Growth.step_lt m
  obtain ⟨a,k,hk,_,eqx⟩ := classify x (by omega) bx
  obtain ⟨b,l,hl,hs,eqy⟩ := classify (factorNext x) (by omega) (nohit (p.tail m) bad)
  exact incompatible_whole (by omega) notp hk hl hc hs eqx eqy

end A401163.Normalization
end ActiveEscapePart

/- normalization/ActiveChunks.lean -/
section ActiveChunksPart
namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

private theorem flat_primes (S : List ℕ) : ∀ p ∈ S.flatMap Nat.primeFactorsList, Nat.Prime p := by
  intro p hp
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hp
  exact Nat.prime_of_mem_primeFactorsList h

private theorem flat_id (S : List ℕ) (hp : ∀ n ∈ S, Nat.Prime n) :
    S.flatMap Nat.primeFactorsList = S := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    simp [Nat.primeFactorsList_prime (hp a (by simp)),ih (fun n hn => hp n (by simp [hn]))]

private theorem between (e : Relation.ReflTransGen Step x y) (h : Hits y) : Hits x := by
  obtain ⟨z,p,hh⟩ := h
  exact ⟨z,e.trans p,hh⟩

theorem many_tokens_hit (L : List ℕ) (hp : ∀ x ∈ L, Nat.Prime x) (len : 27 ≤ L.length) :
    Hits (val (word L)) := by
  obtain ⟨A,M,B,e,ne,hd⟩ := divisible_middle L len
  subst L
  let n := val (word M)
  have hn : 2 ≤ n := by
    cases M with
    | nil => contradiction
    | cons t T =>
      have pt := hp t (by simp)
      have hb := (Growth.productBound t T (fun v hv => (hp v (List.mem_append_left _ (List.mem_append_right _ hv))).pos)).1
      have tp := List.prod_pos (show ∀ v ∈ T, 0 < v from fun v hv => (hp v (by simp [hv])).pos)
      change 2 ≤ val (word (t::T))
      change t * T.prod ≤ val (word (t::T)) at hb
      nlinarith [pt.two_le]
  have allp : ∀ x ∈ A ++ B, Nat.Prime x := by
    intro x hx
    rcases List.mem_append.mp hx with ha|hb <;> exact hp x (by simp_all)
  obtain ⟨U,V,he⟩ := factor_triple (n:=n) (by omega) hd
  let W := A ++ [n] ++ B
  have aw : ∀ x ∈ W, 2 ≤ x := by
    intro x hx
    simp only [W,List.mem_append,List.mem_singleton] at hx
    rcases hx with (ha|rfl)|hb
    · exact (allp x (by simp [ha])).two_le
    · exact hn
    · exact (allp x (by simp [hb])).two_le
  have eqW : word W = word (A ++ M ++ B) := by
    simp only [W,word_append,word_cons,show word [] = [] from rfl,List.append_nil,n,canonical]
  have step := factors_all W aw
  rw [eqW] at step
  have fp : W.flatMap Nat.primeFactorsList = (A ++ U) ++ [3,3,3] ++ (V ++ B) := by
    simp [W,List.flatMap_append,flat_id A (fun x hx => allp x (by simp [hx])),
      flat_id B (fun x hx => allp x (by simp [hx])),he,List.append_assoc]
  refine ⟨_,step,Or.inr ⟨A++U,V++B,?_,?_⟩⟩
  · intro x hx
    apply flat_primes W x
    rw [fp]
    simp only [List.mem_append] at hx ⊢
    tauto
  · rw [fp]
    simp only [word_append,show word [3,3,3] = [3,3,3] by decide +kernel]

theorem many_chunks_hit (L : List ℕ) (h : ∀ t ∈ L, 2 ≤ t) (len : 27 ≤ L.length) :
    Hits (val (word L)) := by
  apply between (factors_all L h)
  apply many_tokens_hit _ (flat_primes _)
  suffices L.length ≤ (L.flatMap Nat.primeFactorsList).length by omega
  clear len
  induction L with
  | nil => simp
  | cons a t ih =>
    have ne := (Nat.primeFactorsList_ne_nil a).mpr (by have := h a (by simp); omega)
    have lenp := List.length_pos_iff.mpr ne
    have iht : t.length ≤ (t.flatMap Nat.primeFactorsList).length := by
      exact ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem zero_chunk_hit (A B : List ℕ) {n : ℕ} (ha : ∀ x ∈ A++B, 2 ≤ x)
    (hn : 0 < n) (hdiv : 10^27 ∣ n) : Hits (val (word (A++[n]++B))) := by
  have hd2 : 2^27 ∣ n := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) 27) hdiv
  have h2 := (Nat.primeFactorsList_sublist_of_dvd hd2 hn.ne').length_le
  rw [Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 2),List.length_replicate] at h2
  have hlarge := Nat.le_of_dvd hn hdiv
  apply between (factors_all (A++[n]++B) (by
    intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|rfl)|h
    · exact ha x (by simp [h])
    · omega
    · exact ha x (by simp [h])))
  apply many_tokens_hit _ (flat_primes _)
  simp [List.flatMap_append]
  omega

end A401163.Normalization
end ActiveChunksPart

/- normalization/ParseDigits.lean -/
section ParseDigitsPart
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
end ParseDigitsPart

/- normalization/ActiveLength.lean -/
section ActiveLengthPart
namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet A401163.Normalize

theorem ordinary_length_bound (L : List Piece) (hgood : ∀ p ∈ L, p.good)
    (hz : ∀ p ∈ L, p.zeros < 27) (hlen : L.length < 27) :
    (word (L.map Piece.num)).length ≤ 728 := by
  have bound (p : Piece) (hp : p.good) (e : p.zeros < 27) :
      (toDigits p.num).length ≤ 28 := by
    have heq : toDigits p.num = toDigits p.head ++ List.replicate p.zeros 0 := by
      simp only [Piece.num,toDigits,Nat.digits_base_pow_mul (b:=10) (by decide) hp.1,
        List.reverse_append,List.reverse_replicate]
    rw [heq,List.length_append,List.length_replicate]
    obtain ⟨pos,h19,_,_⟩ := hp
    generalize hv : p.head = v at pos h19 ⊢
    have hsmall : (toDigits v).length ≤ 2 := by interval_cases v <;> decide +kernel
    omega
  suffices (word (L.map Piece.num)).length ≤ 28 * L.length by omega
  clear hlen
  induction L with
  | nil => simp [word]
  | cons p L ih =>
    have hd := bound p (hgood p (by simp)) (hz p (by simp))
    have ht := ih (fun v hv => hgood v (by simp [hv])) (fun v hv => hz v (by simp [hv]))
    simp only [List.map_cons,word_cons,List.length_append,List.length_cons]
    omega

end A401163.Normalization
end ActiveLengthPart

/- normalization/ActiveClassify.lean -/
section ActiveClassifyPart
open OMA.S_oeis_a401163 Alphabet A401163.Normalize

namespace A401163.Normalization

private theorem blocked_prefix (L : List Piece) (B : List ℕ)
    (hg : ∀ p ∈ L, p.good) (hb : ∀ b ∈ B, 2 ≤ b)
    (blocked : ¬ Hits (val (word (L.map Piece.num ++ B)))) :
    (word (L.map Piece.num)).length ≤ 728 := by
  have good : ∀ b ∈ L.map Piece.num ++ B, 2 ≤ b := by
    intro b h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (hg p hp).2.2.2
    · exact hb b h
  have hl : L.length < 27 := by
    by_contra! ge
    exact blocked (many_chunks_hit _ good (by simp; omega))
  apply ordinary_length_bound L hg _ hl
  intro p hp
  by_contra! ge
  obtain ⟨A,C,e⟩ := List.mem_iff_append.mp hp
  have eq : L.map Piece.num ++ B = A.map Piece.num ++ [p.num] ++ (C.map Piece.num ++ B) := by
    simp [e,List.append_assoc]
  apply blocked
  rw [eq]
  apply zero_chunk_hit
  · intro b h
    apply good
    rw [eq]
    simp only [List.mem_append,List.mem_singleton] at h ⊢
    tauto
  · have hh := (hg _ hp).2.2.2
    omega
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 10 ge) _

private theorem add_one_digit (a : ℕ) : toDigits (10*a+1) = toDigits a ++ [1] := by
  have c := Alphabet.canonical [a,1]
  have eq : word [a,1] = toDigits a ++ [1] := by
    simp [word, show toDigits 1 = [1] by decide]
  rw [eq, val_append_one, Alphabet.decode, Nat.add_comm 1] at c
  exact c

private theorem zero_value (k : ℕ) : val (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show (0 :: List.replicate k 0) = [0] ++ List.replicate k 0 from rfl,
      Growth.appendVal, ih, show val [0] = 0 from rfl, zero_mul, zero_add]

/-- In an avoiding trajectory the only numerically large states have a single
long run of zeros before a final one and a bounded leading coefficient. -/
theorem large_classification (x : ℕ) (hx : 10^2000+2 ≤ x) (avoid : ¬ Hits x) :
    ∃ a k : ℕ, 1000 ≤ k ∧ a < 10^1000 ∧ x = a * 10^k + 1 := by
  obtain ⟨ps,t,hps,eq⟩ := parse_digits x (by omega)
  cases t with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at eq
    have xv : x = val (word (ps.map Piece.num)) := by rw [← eq, Alphabet.decode]
    have hlen := blocked_prefix ps [] hps (by simp) (by simpa [← xv] using avoid)
    have b := Growth.bound (ps.map Piece.num)
    change val (word _) < 10^(word _).length at b
    have bound := b.trans_le (Nat.pow_le_pow_right (by decide) (show (word (ps.map Piece.num)).length ≤ 2000 by omega))
    omega
  | true =>
    simp only [↓reduceIte] at eq
    obtain he | ⟨L,p,he⟩ := List.eq_nil_or_concat' ps
    · rw [he] at eq
      have h := congrArg val eq
      change val (toDigits x) = 1 at h
      rw [Alphabet.decode] at h
      omega
    have hp : p.good := hps _ (by simp [he])
    have hL : ∀ q ∈ L, q.good := fun q hq => hps _ (by simp [he,hq])
    let v := 10*p.num+1
    have words : toDigits x = word (L.map Piece.num) ++ toDigits p.num ++ [1] := by
      simpa only [he,List.map_append,List.map_singleton, word_append,word_cons,
        show word [] = [] from rfl,List.append_nil] using eq
    have xv : x = val (word (L.map Piece.num ++ [v])) := by
      rw [← Alphabet.decode x, words]
      simp only [word_append, word_cons, show word [] = [] from rfl, List.append_nil,
        v, add_one_digit,List.append_assoc]
    have hlen := blocked_prefix L [v] hL (by
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      have := hp.2.2.2
      dsimp [v]; omega) (xv ▸ avoid)
    let A := L.map Piece.num ++ [p.head]
    have heads : (toDigits p.head).length ≤ 2 := by
      obtain ⟨h0,h19,_,_⟩ := hp
      generalize p.head = j at *
      interval_cases j <;> decide
    have lenA : (word A).length ≤ 1000 := by
      simp only [A,word_append,word_cons,show word [] = [] from rfl,List.append_nil,List.length_append]
      omega
    have aBound : val (word A) < 10^1000 :=
      (Growth.bound A).trans_le (Nat.pow_le_pow_right (by decide) lenA)
    have digits_p : toDigits p.num = toDigits p.head ++ List.replicate p.zeros 0 := by
      simp only [Piece.num, toDigits, Nat.digits_base_pow_mul (b := 10) (by decide) hp.1,
        List.reverse_append, List.reverse_replicate]
    have xdigits : toDigits x = word A ++ List.replicate p.zeros 0 ++ [1] := by
      simpa only [A,word_append,word_cons,show word [] = [] from rfl,List.append_nil,
        digits_p,List.append_assoc] using words
    have value : x = val (word A) * 10^(p.zeros+1) + 1 := by
      have e := congrArg val xdigits
      rw [Alphabet.decode,val_append_one,Growth.appendVal,List.length_replicate,zero_value] at e
      rw [e, pow_succ]
      ring
    refine ⟨val (word A),p.zeros+1,?_,aBound,value⟩
    by_contra! small
    have e : 10^(p.zeros+1) ≤ 10^1000 := Nat.pow_le_pow_right (by decide) small.le
    have m := Nat.mul_le_mul aBound.le e
    rw [← pow_add] at m
    omega


end A401163.Normalization
end ActiveClassifyPart

/- normalization/ActiveStart.lean -/
section ActiveStartPart
namespace A401163.Normalization
open OMA.S_oeis_a401163
open Alphabet

theorem composite_or_prime_to_active {n : ℕ} (hn : 2 ≤ n) : Hits n :=
  hits_of_large_classification (10^2000+2) 1000 (by norm_num) large_classification hn

theorem checked_active : 
  ∀ p : ℕ, p.Prime → (∃ m, Step p m) →
    ∃ x : ℕ, Relation.TransGen Step p x ∧ (x.Prime ∨
    ∃ A B : List ℕ, (∀ t ∈ A ++ B, Nat.Prime t) ∧
      Nat.Coprime (val ([3,3,3] ++ (B.map toDigits).flatten)) 10 ∧
      x = val ((A.map toDigits).flatten ++ [3,3,3] ++ (B.map toDigits).flatten)) := by
  intro p hp start
  obtain ⟨m,first⟩ := start
  have hu := eligible_prime_units hp ⟨m,first⟩
  have m2 : 2 ≤ m := (hp.two_le.trans (Growth.step_lt first).le)
  obtain ⟨x,rest,hx⟩ := composite_or_prime_to_active m2
  have path := Relation.TransGen.head' first rest
  refine ⟨x,path,?_⟩
  rcases hx with h | ⟨A,B,h,e⟩
  · exact Or.inl h
  · have xu := path_units rest (step_units first hu)
    exact Or.inr ⟨A,B,h,active_tail_units A B (e ▸ xu),e⟩

end A401163.Normalization
end ActiveStartPart

/- normalization/PrefixEight.lean -/
section PrefixEightPart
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


end A401163.Normalization
end PrefixEightPart

/- normalization/ParseMoves.lean -/
section ParseMovesPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundEight

namespace A401163.Normalize

def PrimeWord (l : List ℕ) := ∀ p ∈ l, Nat.Prime p

theorem threes_word (n : ℕ) : word (List.replicate n 3) = List.replicate n 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, word_cons, ih, show toDigits 3 = [3] by decide]

theorem cursor_after (n : ℕ) (ts B : List ℕ) : after (cursor n ts) B = cursor n (ts ++ B) := by
  have h : toDigits (cursor n ts) = List.replicate n 3 ++ word ts := by
    have e := Alphabet.canonical (List.replicate n (3:ℕ) ++ ts)
    rw [Alphabet.word_append, threes_word] at e
    exact e
  unfold after
  rw [h]
  simp only [cursor,Alphabet.word_append,List.append_assoc]

theorem freeze_refl {x y : ℕ} (e : Relation.ReflTransGen Step x y)
    (B : List ℕ) (hb : PrimeWord B) :
    Relation.ReflTransGen Step (after x B) (after y B) := by
  induction e with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (freeze_step h B hb)

/-- Rewrite all segments in the same cut, permitting a zero step exactly when all
segments were already prime. This works in arbitrary prime-token suffixes. -/
theorem split_at_cursor (n : ℕ) (C B : List ℕ) (hc : ∀ x ∈ C, 2 ≤ x) (hb : PrimeWord B) :
    Relation.ReflTransGen Step (cursor n (C ++ B))
      (cursor n (C.flatMap Nat.primeFactorsList ++ B)) := by
  have images : ((C.map toDigits).map image).flatten = word (C.flatMap Nat.primeFactorsList) := by
    induction C with
    | nil => rfl
    | cons a C ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, word_append]
      rw [ih (fun x hx => hc x (by simp [hx]))]
      simp only [image,decode]
      by_cases h : a.Prime
      · simp [h,Nat.primeFactorsList_prime h,word]
      · simp [h,word]
  by_cases ex : ∃ x ∈ C, ¬ Nat.Prime x
  · have ctx : ∀ x ∈ List.replicate n 3 ++ B, Nat.Prime x := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · have := List.eq_of_mem_replicate h
        subst p
        decide
      · exact hb _ h
    have e := local_move (List.replicate n 3) C B ctx hc ex
    exact Relation.ReflTransGen.single (by simpa only [threes_word, images, cursor,
      word_append, List.append_assoc] using e)
  · push Not at ex
    clear images hc
    have eq : C.flatMap Nat.primeFactorsList = C := by
      induction C with
      | nil => rfl
      | cons a C ih =>
        simp only [List.flatMap_cons, Nat.primeFactorsList_prime (ex a (by simp)), List.singleton_append]
        rw [ih (fun p hp => ex p (by simp [hp]))]
    rw [eq]

theorem factorWords_prime (C : List ℕ) : PrimeWord (C.flatMap Nat.primeFactorsList) := by
  intro x hx
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
  exact Nat.prime_of_mem_primeFactorsList hy

theorem good_small {p : Piece} (hp : p.good) (q : ℕ) (hq : q ∈ p.num.primeFactorsList) :
    small q := by
  have hqpr := Nat.prime_of_mem_primeFactorsList hq
  have hqd := Nat.dvd_of_mem_primeFactorsList hq
  have bound : q ≤ 19 := by
    rcases hqpr.dvd_mul.mp hqd with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 10) (hqpr.dvd_of_dvd_pow h)).trans (by decide)
    · exact (Nat.le_of_dvd hp.1 h).trans hp.2.1
  unfold small
  interval_cases q <;> first | decide | norm_num at hqpr

theorem pieces_small (ps : List Piece) (hg : ∀ p ∈ ps, p.good) :
    ∀ x ∈ (ps.map Piece.num).flatMap Nat.primeFactorsList, small x := by
  intro x hx
  obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact good_small (hg _ hp) _ hq

theorem eat_small_before (n : ℕ) (hn : 5 ≤ n) (T B : List ℕ)
    (hT : ∀ t ∈ T, small t) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (T ++ B)) (cursor k B) := by
  obtain ⟨k,hk,he⟩ := sweep T hT n (by omega)
  have d : repdigit k = cursor k [] := by simp [cursor,repdigit,word]
  rw [d] at he
  refine ⟨k,by omega,?_⟩
  simpa only [cursor_after, List.nil_append] using freeze_refl he B hb

theorem ordinary_absorb (s n : ℕ) (B : List ℕ) (hs : 2 ≤ s) (hx : s % 10 ≠ 1)
    (hn : 5 ≤ n) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (s :: B)) (cursor k B) := by
  obtain ⟨ps,hg,hw⟩ := ordinary_parse hs hx
  have eq : cursor n (s :: B) = cursor n (ps.map Piece.num ++ B) := by
    simp only [cursor,word_cons,hw,word_append]
  rw [eq]
  have hc : ∀ x ∈ ps.map Piece.num, 2 ≤ x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (hg _ hp).2.2.2
  have edge := split_at_cursor n _ B hc hb
  obtain ⟨k,hk,e⟩ := eat_small_before n hn _ B (pieces_small ps hg) hb
  exact ⟨k,hk,edge.trans e⟩


end A401163.Normalize
end ParseMovesPart

/- normalization/SmallExceptions.lean -/
section SmallExceptionsPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundEight
open A401163.Normalization

namespace A401163.Normalize


set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private def rules : List (ℕ × ℕ × ℕ × ℕ) := [
 (11,2,3311,71143),(31,7,333333331,1719607843),(41,2,3341,13257),
 (61,1,361,1919),(71,1,371,753),(101,1,3101,7443),(131,2,33131,74733),
 (151,1,3151,23137),(181,3,333181,2911489),(191,3,333191,674973),
 (401,1,3401,19179),(601,1,3601,13277),(701,2,33701,67503),
 (1091,2,331091,536247),(1201,2,331201,1373349),(1301,1,31301,113277),
 (1601,2,331601,2231487),(1801,1,31801,771159),(1901,1,31901,192373),
 (3001,2,333001,973433),(4001,2,334001,1917579),(7001,1,37001,163227),
 (9001,1,39001,43907),(13001,1,313001,1324077),(16001,1,316001,776449),
 (19001,2,3319001,7474143)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private def ruleOK (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (q,j,s,y) := r
  j ≤ 7 ∧ toDigits s = List.replicate j 3 ++ toDigits q ∧ 2 ≤ s ∧ ¬ s.Prime ∧
    word s.primeFactorsList = toDigits y ∧ 2 ≤ y ∧ y % 10 ≠ 1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem valid_fact {q j s y : ℕ} (fs : List ℕ)
    (h1 : j ≤ 7 ∧ toDigits s = List.replicate j 3 ++ toDigits q ∧ 2 ≤ s ∧
        word fs = toDigits y ∧ 2 ≤ y ∧ y % 10 ≠ 1)
    (hprod : fs.prod = s) (hs : fs.Pairwise (· ≤ ·)) (hlen : 2 ≤ fs.length)
    (hp : ∀ p ∈ fs, Nat.Prime p) : ruleOK (q,j,s,y) := by
  have he := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted s).pairwise
    (Nat.primeFactorsList_unique hprod hp)
  obtain ⟨hj,hd,hs2,hw,hy,hm⟩ := h1
  refine ⟨hj,hd,hs2,?_,by rwa [← he],hy,hm⟩
  intro h
  rw [Nat.primeFactorsList_prime h] at he
  simp [he] at hlen

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem rules_valid : ∀ r ∈ rules, ruleOK r := by
  intro r hr
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply valid_fact [7, 11, 43] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1
  · apply valid_fact [17, 19607843] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [13, 257] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [19, 19] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [7, 53] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [7, 443] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [7, 4733] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [23, 137] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [29, 11489] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [67, 4973] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [19, 179] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [13, 277] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [67, 503] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [53, 6247] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [13, 73, 349] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1
  · apply valid_fact [113, 277] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [223, 1487] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [7, 7, 11, 59] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num1
  · apply valid_fact [19, 23, 73] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1
  · apply valid_fact [97, 3433] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [19, 17579] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [163, 227] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [43, 907] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [13, 24077] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · apply valid_fact [7, 7, 6449] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1
  · apply valid_fact [7, 474143] (by decide +kernel) (by decide) (by decide) (by decide)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem cover : ∀ a : Fin 20, ∀ h : Fin 4, 0 < a.val → 0 < h.val →
    ∀ q ∈ (a.val * 10^h.val + 1).primeFactorsList, q % 10 = 1 →
      q ∈ rules.map Prod.fst := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem three_word (k : ℕ) : word (List.replicate k 3) = List.replicate k 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih, show toDigits 3 = [3] by decide]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem three_digits (k : ℕ) : toDigits (repdigit k) = List.replicate k 3 := by
  simpa only [repdigit, three_word] using canonical (List.replicate k 3)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem short_exception
    (ordinary : ∀ (s n : ℕ) (B : List ℕ), 2 ≤ s → s % 10 ≠ 1 → 5 ≤ n →
      (∀ p ∈ B, Nat.Prime p) → ∃ k, 5 ≤ k ∧
        Relation.ReflTransGen Step (cursor n (s :: B)) (cursor k B))
    {a h q n : ℕ} (ha : 0 < a) (ha' : a ≤ 19) (hh : 0 < h) (hh' : h ≤ 3)
    (hq : q ∈ (a * 10^h + 1).primeFactorsList)
    (hn : 5 ≤ n) (B : List ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (q :: B)) (cursor k B) := by
  have qp := Nat.prime_of_mem_primeFactorsList hq
  by_cases last : q % 10 = 1
  · have hm := cover ⟨a,by omega⟩ ⟨h,by omega⟩ ha hh q hq last
    obtain ⟨⟨u, j, s, y⟩, hr, heq⟩ := List.mem_map.mp hm
    change u = q at heq
    subst u
    obtain ⟨hj,hs,hs2,hsc,hy,hy2,hy1⟩ := rules_valid _ hr
    have hg : Relation.TransGen Step (cursor n (q :: B)) (cursor (n+30) (q :: B)) := by
      simpa only [after, three_digits, cursor] using
        conductor_with_tail hn (le_refl (n+30)) (q :: B) (by simpa [qp] using hb)
    let k := n+30-j
    have hlen : n+30 = k+j := by dsimp [k]; omega
    have hk : 5 ≤ k := by omega
    have hsuf : ∀ p ∈ List.replicate k 3 ++ B, p.Prime := by
      intro p hp
      rcases List.mem_append.mp hp with ht|ht
      · have he := List.eq_of_mem_replicate ht; subst p; decide
      · exact hb p ht
    have move := factorChunk (List.replicate k 3) B hsuf hs2 hsc
    have localStep : Step (cursor (n+30) (q :: B)) (cursor k (y :: B)) := by
      simpa only [cursor, hlen, List.replicate_add, word_cons, three_word, hs, hy,
        List.append_assoc] using move
    obtain ⟨m,hm,he⟩ := ordinary y k B hy2 hy1 hk hb
    exact ⟨m,hm, (hg.tail localStep).to_reflTransGen.trans he⟩
  · exact ordinary q n B qp.two_le last hn hb

end A401163.Normalize
end SmallExceptionsPart

/- normalization/ParseException.lean -/
section ParseExceptionPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalize

/-- Append h−1 zeros and then a one. The coefficient need not itself be prime. -/
theorem run_one_digits (a z : ℕ) (ha : 0 < a) :
    toDigits (10^(z+1)*a+1) = toDigits a ++ List.replicate z 0 ++ [1] := by
  have he : 10^(z+1)*a+1 = 10*(10^z*a)+1 := by ring
  rw [he]
  have hv : 0 < 10 * (10 ^ z * a) + 1 := by positivity
  simp only [toDigits, Nat.digits_def' (by decide : 1 < 10) hv]
  rw [show (10*(10^z*a)+1)%10 = 1 by omega,show (10*(10^z*a)+1)/10 = 10^z*a by omega]
  simp [Nat.digits_base_pow_mul (b := 10) (by decide) ha]

private theorem suffix_mod (l : List ℕ) (z : ℕ) :
    val (l ++ List.replicate z 0 ++ [1]) % (10^(z+1)) = 1 := by
  rw [val_append_one]
  have hv : val (l ++ List.replicate z 0) = 10^z * val l := by
    simp [val, List.reverse_append, Nat.ofDigits_append]
  rw [hv,show 1 + 10*(10^z*val l) = 1 + val l * 10^(z+1) by ring,Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  exact one_lt_pow' (by decide) (by omega)

theorem parse_cases {s : ℕ} (hs : 2 ≤ s) :
    (∃ ps : List Piece, (∀ p ∈ ps, p.good) ∧ toDigits s = word (ps.map Piece.num)) ∨
    ∃ (ps : List Piece) (a z : ℕ), (∀ p ∈ ps, p.good) ∧ 0 < a ∧ a ≤ 19 ∧
      toDigits s = word (ps.map Piece.num) ++ toDigits (10^(z+1)*a+1) ∧
      s % (10^(z+1)) = 1 := by
  obtain ⟨ps,t,hg,he⟩ := parse_digits s hs
  cases t with
  | false => exact Or.inl ⟨ps,hg,by simpa using he⟩
  | true =>
    simp only [↓reduceIte] at he
    cases ps using List.reverseRecOn with
    | nil =>
      have h := congrArg val he
      simp only [decode,List.map_nil,show word [] = [] from rfl,List.nil_append] at h
      have : val [1] = 1 := by decide
      omega
    | append_singleton ps p _ =>
      have hp := hg p (by simp)
      have he' : toDigits s = (word (ps.map Piece.num) ++ toDigits p.head) ++
          List.replicate p.zeros 0 ++ [1] := by
        have hn : toDigits p.num = toDigits p.head ++ List.replicate p.zeros 0 := by
          simp [toDigits,Piece.num,Nat.digits_base_pow_mul (b:=10) (by decide) hp.1]
        simpa only [List.map_append,List.map_cons,List.map_nil,Alphabet.word_append,
          word_cons, show word [] = [] from rfl, List.append_nil,hn,List.append_assoc] using he
      refine Or.inr ⟨ps,p.head,p.zeros,fun q h => hg _ (by simp [h]),hp.1,hp.2.1,?_,?_⟩
      · simpa only [run_one_digits _ _ hp.1,List.append_assoc] using he'
      · rw [← decode s,he',suffix_mod]

theorem cut_and_sweep (n : ℕ) (hn : 5 ≤ n) (ps : List Piece) (hg : ∀ p ∈ ps, p.good)
    (C B : List ℕ) (hc : ∀ c ∈ C, 2 ≤ c) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step
      (cursor n (ps.map Piece.num ++ C ++ B)) (cursor k (C.flatMap Nat.primeFactorsList ++ B)) := by
  have hpc : ∀ c ∈ ps.map Piece.num ++ C, 2 ≤ c := by
    intro c hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (hg _ hp).2.2.2
    · exact hc _ h
  have e := split_at_cursor n _ B hpc hb
  have hB : PrimeWord (C.flatMap Nat.primeFactorsList ++ B) := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact factorWords_prime C _ h
    · exact hb _ h
  obtain ⟨k,hk,ek⟩ := eat_small_before n hn _ _ (pieces_small ps hg) hB
  refine ⟨k,hk,e.trans ?_⟩
  simpa only [List.flatMap_append,List.append_assoc] using ek

theorem adjoin_seven (n : ℕ) (hn : 5 ≤ n) (B : List ℕ) (hb : PrimeWord B) :
    Step (cursor n B) (cursor n (7::B)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  let A := List.replicate k (3:ℕ)
  have ctx : ∀ p ∈ A ++ B, Nat.Prime p := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · exact hb _ h
  have e := Alphabet.pump A B ctx
  simpa only [cursor,A,threes_word,List.replicate_add,word_cons,
    show List.replicate 3 (3:ℕ) = [3,3,3] by decide,show toDigits 7=[7] by decide,
    List.append_assoc,List.cons_append,List.nil_append] using e

private theorem sevens_table (a : ℕ) (ha : 0<a) (ha' : a≤19) :
    ∃ (r c : ℕ), r ≤ 2 ∧ 0 < c ∧ c ≤ 7719 ∧ c % 3 = 2 ∧
      word (List.replicate r 7) ++ toDigits a = toDigits c := by
  let r := (2+3-(a%3))%3
  let c := val (word (List.replicate r 7) ++ toDigits a)
  refine ⟨r,c,?_⟩
  dsimp only [c,r]
  interval_cases a <;> decide +kernel

theorem grow_sevens (n : ℕ) (hn : 5≤n) (r : ℕ) (B : List ℕ) (hB : PrimeWord B) :
    Relation.ReflTransGen Step (cursor n B) (cursor n (List.replicate r 7 ++ B)) := by
  induction r with
  | zero => exact .refl
  | succ r ih =>
    have hctx : PrimeWord (List.replicate r 7 ++ B) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact hB _ h
    simpa only [List.replicate_succ,List.cons_append] using ih.tail (adjoin_seven n hn _ hctx)

theorem factors_drop (a z : ℕ) (ha : a < 10^(z+1))
    (hcomp : ¬ Nat.Prime (10^(z+1)*a+1)) (q : ℕ) (hq : q ∈ (10^(z+1)*a+1).primeFactorsList) :
    q % 10^(z+1) ≠ 1 := by
  have hd := Nat.dvd_of_mem_primeFactorsList hq
  have hp := Nat.prime_of_mem_primeFactorsList hq
  obtain ⟨t,ht⟩ := hd
  have htwo : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  apply shorter_exception (m := 10^(z+1)) (c := a) (t := t)
  · exact one_lt_pow' (by decide) (by omega)
  · exact ha
  · exact htwo
  · exact hp.one_lt
  · simpa only [Nat.mul_comm] using ht

/-- For a large exceptional window, every resulting prime token loses its old
residue 1, including when the exceptional chunk initially was itself prime. -/
theorem unfreeze_exception {a z n : ℕ} (ha : 0 < a) (ha' : a ≤ 19)
    (hz : 4 ≤ z+1) (hn : 5 ≤ n) (B : List ℕ) (hb : PrimeWord B) :
    ∃ T : List ℕ, PrimeWord T ∧ (∀ q ∈ T, q % 10^(z+1) ≠ 1) ∧
      Relation.ReflTransGen Step (cursor n ((10^(z+1)*a+1).primeFactorsList ++ B))
        (cursor n (T ++ B)) := by
  let x := 10^(z+1)*a+1
  have hbig : 10000 ≤ 10^(z+1) := (Nat.pow_le_pow_right (by decide : 0 < 10) hz : _)
  by_cases hp : x.Prime
  · obtain ⟨r,c,_,hc,hc',hm,hd⟩ := sevens_table a ha ha'
    let y := 10^(z+1)*c+1
    have hy : 3 ∣ y := by
      have hm10 : 10^(z+1) % 3 = 1 := by simp [Nat.pow_mod]
      apply Nat.dvd_of_mod_eq_zero
      change (10^(z+1)*c+1)%3 = 0
      rw [Nat.add_mod,Nat.mul_mod,hm10,hm]
    have hy' : ¬ y.Prime := by
      intro h
      have h3 := (Nat.dvd_prime h).mp hy
      have hlarge : 3 < y := by dsimp [y]; nlinarith
      omega
    refine ⟨y.primeFactorsList,fun _ h => Nat.prime_of_mem_primeFactorsList h,
      factors_drop c z (by omega) hy',?_⟩
    change Relation.ReflTransGen Step (cursor n (x.primeFactorsList ++ B)) _
    rw [Nat.primeFactorsList_prime hp]
    have hctx : PrimeWord (x::B) := by simpa [PrimeWord] using And.intro hp hb
    have g := grow_sevens n hn r _ hctx
    have heq : cursor n (List.replicate r 7 ++ (x :: B)) = cursor n ([y] ++ B) := by
      simp only [cursor,word_append,word_cons,List.singleton_append,x,y,run_one_digits _ _ ha,
        run_one_digits _ _ hc,List.append_assoc]
      rw [← hd]
      simp [List.append_assoc]
    have edge := split_at_cursor n [y] B (by simp; dsimp [y]; nlinarith) hb
    rw [heq] at g
    exact g.trans (by simpa using edge)
  · exact ⟨x.primeFactorsList,fun _ h => Nat.prime_of_mem_primeFactorsList h,
      factors_drop a z (by omega) hp,.refl⟩

end A401163.Normalize
end ParseExceptionPart

/- normalization/ParseTail.lean -/
section ParseTailPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalize

private def CanEat (s : ℕ) := ∀ (n : ℕ) (B : List ℕ), 5 ≤ n → PrimeWord B →
  ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (s::B)) (cursor k B)

private theorem eat_list (T : List ℕ) (hT : PrimeWord T) (he : ∀ q ∈ T, CanEat q)
    (n : ℕ) (hn : 5 ≤ n) (B : List ℕ) (hB : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (T++B)) (cursor k B) := by
  induction T generalizing n with
  | nil => exact ⟨n, hn, .refl⟩
  | cons p T ih =>
    have hb' : PrimeWord (T++B) := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hT q (by simp [h])
      · exact hB q h
    obtain ⟨m,hm,em⟩ := he p (by simp) n (T++B) hn hb'
    obtain ⟨k,hk,ek⟩ := ih (fun q h => hT q (by simp [h])) (fun q h => he q (by simp [h])) m hm
    exact ⟨k,hk,em.trans ek⟩

private theorem bounded_eat (k : ℕ) :
    ∀ s, 2 ≤ s → s % 10^(k+1) ≠ 1 → CanEat s := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hex n B hn hb
    rcases parse_cases hs with ⟨ps,hg,hw⟩ | ⟨ps,a,z,hg,ha,ha',hw,hsuf⟩
    · have ec := cut_and_sweep n hn ps hg [] B (by simp) hb
      have heq : cursor n (s :: B) = cursor n (ps.map Piece.num ++ B) := by
        simp only [cursor,word_cons,hw,word_append]
      rw [heq]
      simpa using ec
    · let x := 10^(z+1)*a+1
      have hx : 2 ≤ x := by
        have hpos : 0 < 10^(z+1)*a := by positivity
        dsimp [x]; omega
      have heq : cursor n (s :: B) = cursor n (ps.map Piece.num ++ [x] ++ B) := by
        simp only [cursor, List.singleton_append, Alphabet.word_append, Alphabet.word_cons,
          hw, List.append_assoc, x]
      obtain ⟨m,hm,em⟩ := cut_and_sweep n hn ps hg [x] B (by simpa using hx) hb
      rw [heq]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at em
      have hxp : PrimeWord x.primeFactorsList := fun _ h => Nat.prime_of_mem_primeFactorsList h
      by_cases small : z+1 ≤ 3
      · have he : ∀ q ∈ x.primeFactorsList, CanEat q := by
          intro q hq nm BM hnm hbm
          apply short_exception ordinary_absorb ha ha' (by omega : 0 < z+1) small _ hnm BM hbm
          simpa only [x,Nat.mul_comm] using hq
        obtain ⟨j,hj,ej⟩ := eat_list _ hxp he m hm B hb
        exact ⟨j,hj,em.trans ej⟩
      · have hzk : z < k := by
          by_contra! h
          have hm10 : 1 < 10^(k+1) := one_lt_pow' (by decide) (by omega)
          have hdiv : 10^(k+1) ∣ 10^(z+1) := pow_dvd_pow 10 (by omega)
          exact hex (by rw [← Nat.mod_mod_of_dvd s hdiv,hsuf,Nat.mod_eq_of_lt hm10])
        obtain ⟨T,hT,hdrop,eg⟩ := unfreeze_exception ha ha' (by omega : 4≤z+1) hm B hb
        have he : ∀ q ∈ T, CanEat q := fun q hq => ih z hzk q (hT _ hq).two_le (hdrop _ hq)
        obtain ⟨j,hj,ej⟩ := eat_list T hT he m hm B hb
        exact ⟨j,hj,em.trans (eg.trans ej)⟩

/-- Every canonical numeral ≥2 immediately following the pure leftDigits can be
absorbed, in any prime-word suffix, with at least five working digits retained. -/
theorem absorb_number (s n : ℕ) (B : List ℕ) (hs : 2 ≤ s) (hn : 5 ≤ n) (hb : PrimeWord B) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n (s::B)) (cursor k B) := by
  have ht : ∀ j : ℕ, j < 10^(j+1) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  exact bounded_eat s s hs (by rw [Nat.mod_eq_of_lt (ht s)]; omega) n B hn hb

/-- The entire prime-token suffix is absorbed on a single finite legal path. -/
theorem normalize_tail (n : ℕ) (T : List ℕ) (hn : 5 ≤ n) (hT : PrimeWord T) :
    ∃ k, 5 ≤ k ∧ Relation.ReflTransGen Step (cursor n T) (repdigit k) := by
  have he : ∀ q ∈ T, CanEat q := by
    intro q hq m B hm hb
    exact absorb_number q m B (hT _ hq).two_le hm hb
  obtain ⟨k,hk,h⟩ := eat_list T hT he n hn [] (by simp [PrimeWord])
  exact ⟨k,hk,by simpa only [List.append_nil, cursor, repdigit, show word [] = [] from rfl] using h⟩


end A401163.Normalize
end ParseTailPart

/- normalization/CheckedNormalization.lean -/
section CheckedNormalizationPart
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.Normalization

/-- Every eligible prime has a positive-length path either to a prime or to a pure run. -/
theorem checked_normalization : OMA.R_oeis_a401163_R2.H1 := by
  intro p hp hs
  obtain ⟨x, hx, hit⟩ := checked_active p hp hs
  rcases hit with hprime | ⟨A, B, hAB, hu, rfl⟩
  · exact ⟨x, hx, Or.inl hprime⟩
  · obtain ⟨T, hT, eight⟩ := active_to_eight A B hAB hu
    obtain ⟨k, hk, finish⟩ := A401163.Normalize.normalize_tail 8 T (by decide) hT
    have join {a b c : ℕ} (u : Relation.TransGen Step a b)
        (v : Relation.ReflTransGen Step b c) : Relation.TransGen Step a c := by
      induction v with
      | refl => exact u
      | tail _ edge ih => exact ih.tail edge
    exact ⟨repdigit k, join (hx.trans eight) finish, Or.inr ⟨k, hk, rfl⟩⟩

end A401163.Normalization
end CheckedNormalizationPart

theorem OMA.solution : OMA.R_oeis_a401163_R2.H1 :=
  A401163.Normalization.checked_normalization
