import ParseMoves
import TailDescent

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
