import Growth
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace OMA.S_oeis_a401163.Branch
def push (x : ℕ) := 7 + 10*x
lemma digits_push (x : ℕ) : toDigits (push x) = toDigits x ++ [7] := by
  simp [push, toDigits] <;> omega
lemma lift {x y : ℕ} (h : Step x y) : Step (push x) (push y) := by
  obtain ⟨ss,hf,hl,⟨s,hs,hc⟩,rfl⟩ := h
  refine ⟨ss ++ [[7]], ?_, ?_, ⟨s, by simp [hs], hc⟩, ?_⟩
  · simp [hf, digits_push]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hl _ ht
    · have : t = [7] := by simpa using ht
      subst t
      unfold LegalSeg
      decide +kernel
  · have h7 : image [7] = [7] := by decide +kernel
    simp [h7, push, val, Nat.ofDigits]

def orbit : ℕ → ℕ
  | 0 => 11333
  | n+1 => push (orbit n)

lemma first : Step 1193 (orbit 0) := by
  refine ⟨[[1,1],[9],[3]], by decide +kernel, ?_, ⟨[9], by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl) <;> unfold LegalSeg <;> decide +kernel

lemma onward (k : ℕ) : Step (orbit k) (orbit (k+1)) := by
  induction k with
  | zero =>
    refine ⟨[[1,1],[3,3,3]], by decide +kernel, ?_, ⟨[3,3,3], by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl) <;> unfold LegalSeg <;> decide +kernel
  | succ k ih => exact lift ih

lemma composite (k : ℕ) : ¬ (orbit k).Prime := by
  have hh : 7 ∣ orbit k ∧ 7 < orbit k := by
    induction k with
    | zero => decide
    | succ k ih =>
      change 7 ∣ 7 + 10 * orbit k ∧ 7 < 7 + 10 * orbit k
      exact ⟨dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih.1 _), by omega⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp hh.1 with h | h <;> omega

theorem fork_example : Nat.Prime 1193 ∧
    (∃ q, Nat.Prime q ∧ Relation.TransGen Step 1193 q) ∧
    (Step 1193 (orbit 0) ∧ ∀ k, Step (orbit k) (orbit (k+1)) ∧ ¬(orbit k).Prime) := by
  have h : Step 1193 11331 := by
    refine ⟨[[1,1],[9,3]], by decide +kernel, ?_, ⟨[9,3], by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl) <;> unfold LegalSeg <;> decide +kernel
  have h' : Step 11331 331259 := by
    refine ⟨[[1,1,3,3,1]], by decide +kernel, ?_, ⟨[1,1,3,3,1], by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
    intro s hs
    have : s = [1,1,3,3,1] := by simpa using hs
    subst s
    unfold LegalSeg
    decide +kernel
  exact ⟨by norm_num1, ⟨331259, by norm_num1, (Relation.TransGen.single h).tail h'⟩,
    first, fun k => ⟨onward k, composite k⟩⟩
end OMA.S_oeis_a401163.Branch