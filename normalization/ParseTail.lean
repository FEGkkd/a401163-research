import ParseException
import SmallExceptions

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

/-- Every canonical numeral ≥2 immediately following the pure prefix can be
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

#print axioms absorb_number
#print axioms normalize_tail

end A401163.Normalize
