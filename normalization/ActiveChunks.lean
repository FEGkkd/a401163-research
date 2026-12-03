import ActiveEscape
import FactorGroups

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
