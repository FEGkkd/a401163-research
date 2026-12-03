import ActiveChunks
import ActiveLength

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

#print axioms large_classification

end A401163.Normalization
