import ActiveTokens
import Tail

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
