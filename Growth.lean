import OMAStatements.S_oeis_a401163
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