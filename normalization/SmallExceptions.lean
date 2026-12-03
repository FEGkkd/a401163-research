import FactorGroups
import Crossing

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundEight
open A401163.Normalization

namespace A401163.Normalize

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000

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

private def ruleOK (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (q,j,s,y) := r
  j ≤ 7 ∧ toDigits s = List.replicate j 3 ++ toDigits q ∧ 2 ≤ s ∧ ¬ s.Prime ∧
    word s.primeFactorsList = toDigits y ∧ 2 ≤ y ∧ y % 10 ≠ 1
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

private theorem cover : ∀ a : Fin 20, ∀ h : Fin 4, 0 < a.val → 0 < h.val →
    ∀ q ∈ (a.val * 10^h.val + 1).primeFactorsList, q % 10 = 1 →
      q ∈ rules.map Prod.fst := by decide +kernel

private theorem three_word (k : ℕ) : word (List.replicate k 3) = List.replicate k 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih, show toDigits 3 = [3] by decide]

private theorem three_digits (k : ℕ) : toDigits (repdigit k) = List.replicate k 3 := by
  simpa only [repdigit, three_word] using canonical (List.replicate k 3)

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

#print axioms short_exception
end A401163.Normalize
