import Refactor
import Sweep

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree

namespace A401163.RoundEight

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

def after (x : ℕ) (B : List ℕ) := val (toDigits x ++ word B)

private theorem value_append (s t : List ℕ) :
    val (s ++ t) = val t + 10^t.length * val s := by
  simp [val, List.reverse_append, Nat.ofDigits_append]

private theorem after_digits (x : ℕ) (B : List ℕ) :
    toDigits (after x B) = toDigits x ++ word B := by
  exact canonical (x :: B)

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

theorem freeze_path {x y : ℕ} (e : Relation.TransGen Step x y)
    (B : List ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    Relation.TransGen Step (after x B) (after y B) := by
  induction e with
  | single h => exact .single (freeze_step h B hb)
  | tail _ h ih => exact ih.tail (freeze_step h B hb)

def crossBlock (d : ℕ) : ℕ :=
  if d = 1 then 133 else if d = 3 then 33 else if d = 7 then 7333333 else 93

def borrowed (d : ℕ) : ℕ := if d = 1 then 2 else if d = 7 then 6 else 1

theorem cross_decimal {d : ℕ} (hd : d ∈ [1,3,7,9]) :
    toDigits (crossBlock d) = [d] ++ List.replicate (borrowed d) 3 ∧
    2 ≤ crossBlock d ∧ ¬(crossBlock d).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    norm_num [crossBlock, borrowed] <;> decide +kernel

/-- The last digit of the head is in the same composite segment as the next threes. -/
theorem crossing_step (u d : ℕ) (hu : 2 ≤ u) (hd : d ∈ [1,3,7,9])
    (B : List ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    Step (val (word [3,3,3,3] ++ word [u, crossBlock d] ++ word (3 :: B)))
      (val (word [3,3,3,3] ++ (([u, crossBlock d].map toDigits).map image).flatten ++
        word (3 :: B))) := by
  obtain ⟨_, hn, hc⟩ := cross_decimal hd
  apply local_move
  · intro p hp
    have hp' : p = 3 ∨ p ∈ B := by simpa using hp
    rcases hp' with rfl | h
    · decide
    · exact hb p h
  · simpa using And.intro hu hn
  · exact ⟨crossBlock d, by simp, hc⟩

theorem prime_bridge (B : List ℕ) (hb : ∀ p ∈ B, Nat.Prime p) :
    Edge [] B 3711 31237 ∧ Nat.Prime 31237 := by
  constructor
  · exact A401163.RoundTwo.fragment (C := [3711]) [] B (by simpa using hb)
      (by decide) ⟨3711, by decide, by norm_num⟩ (by decide +kernel) (by decide +kernel)
  · norm_num

theorem conductor_with_tail {j b : ℕ} (hj : 5 ≤ j) (hb : j+30 ≤ b)
    (B : List ℕ) (hB : ∀ p ∈ B, Nat.Prime p) :
    Relation.TransGen Step (after (repdigit j) B) (after (repdigit b) B) :=
  freeze_path (conductor hj hb) B hB

theorem marked_drop (q c : ℕ) (hq : Nat.Prime q) (hc : 0 < c) : c < q*c := by
  calc
    c = 1*c := by simp
    _ < q*c := Nat.mul_lt_mul_of_pos_right hq.one_lt hc

#print axioms freeze_path
#print axioms cross_decimal
#print axioms crossing_step
#print axioms prime_bridge
#print axioms conductor_with_tail
end A401163.RoundEight
