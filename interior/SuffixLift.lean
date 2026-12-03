import FactorGroups
import ParseTail
import Padding

open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
open A401163.Normalization A401163.Normalize A401163.RoundEight

namespace A401163.Interior

/-- The cut is only a digit position. It need not be a factor boundary. -/
def Visible (t : List ℕ) : Prop :=
  ∃ s w, Relation.ReflTransGen Step (repdigit s) w ∧ ∃ a, toDigits w = a ++ t

def Exposed (B : List ℕ) : Prop :=
  ∀ n, 5 ≤ n → ∃ J, ∀ j, J ≤ j → Relation.TransGen Step (repdigit n) (cursor j B)

private theorem join_rt {a b c : ℕ} (h : Relation.TransGen Step a b)
    (g : Relation.ReflTransGen Step b c) : Relation.TransGen Step a c := by
  induction g with
  | refl => exact h
  | tail _ e ih => exact ih.tail e

private theorem rep_digits (s : ℕ) : toDigits (repdigit s) = List.replicate s 3 := by
  have e := canonical (List.replicate s (3 : ℕ))
  rw [threes_word] at e
  exact e

private theorem padded_rt {v w : ℕ} (h : Relation.ReflTransGen Step v w) (a : ℕ) :
    Relation.ReflTransGen Step (prependThrees v a) (prependThrees w a) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (pad_step _ e)

private theorem cursor_digits (s : ℕ) (B : List ℕ) :
    toDigits (cursor s B) = List.replicate s 3 ++ word B := by
  have e := canonical (List.replicate s (3:ℕ) ++ B)
  rwa [word_append,threes_word] at e

/-- Reserve five threes and attach an extra 3 to the discarded prefix,
so even an empty prefix or the single digit 1 gives a legal segment. -/
theorem prepare_cut {t : List ℕ} (h : Visible t) (n : ℕ) (hn : 5 ≤ n) :
    ∃ a x, 5 ≤ a ∧ 2 ≤ x ∧ Relation.TransGen Step (repdigit n)
      (val (List.replicate a 3 ++ toDigits x ++ t)) := by
  obtain ⟨s,w,hw,D,hD⟩ := h
  have hd : ∀ d ∈ D, d < 10 := by
    intro d hh
    have hm : d ∈ toDigits w := hD ▸ List.mem_append_left t hh
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [toDigits] using hm)
  let x := val ([3] ++ D)
  have eqn : x = 3 * 10^D.length + val D := Growth.appendVal [3] D
  have hx : 2 ≤ x := by
    have hpow : 0 < 10^D.length := by positivity
    omega
  have leg : LegalSeg ([3] ++ D) := ⟨by simp,by simp,by change x ≠ 1; omega⟩
  have dx : toDigits x = [3] ++ D := digits_of_segment leg (by simpa using And.intro (by decide : 3<10) hd)
  let a := n+30
  have seg := padded_rt hw (a+1)
  have left : prependThrees (repdigit s) (a+1) = repdigit (a+1+s) := by
    change val (List.replicate (a+1) 3 ++ toDigits (repdigit s)) = val (List.replicate (a+1+s) 3)
    rw [rep_digits,List.replicate_add (a+1) s]
  have right : prependThrees w (a+1) = val (List.replicate a 3 ++ toDigits x ++ t) := by
    simp only [prependThrees,hD,dx,List.replicate_add,List.replicate_one,List.append_assoc]
  rw [left,right] at seg
  exact ⟨a,x,by dsimp [a]; omega,hx,join_rt (conductor hn (by dsimp [a]; omega)) seg⟩

theorem exposed_iff_visible {B : List ℕ} (hp : PrimeWord B) :
    Exposed B ↔ Visible (word B) := by
  constructor
  · intro h
    obtain ⟨J,hJ⟩ := h 5 (by decide)
    exact ⟨5,_,(hJ J (le_refl _)).to_reflTransGen,_,cursor_digits J B⟩
  · intro h n hn
    obtain ⟨a,x,ha,hx,e⟩ := prepare_cut h n hn
    obtain ⟨b,hb,reset⟩ := absorb_number x a B hx ha hp
    have start : Relation.TransGen Step (repdigit n) (cursor a (x::B)) := by
      simpa only [cursor,word_cons,List.append_assoc] using e
    refine ⟨b+30,fun j hj => (join_rt start reset).trans ?_⟩
    simpa only [after,rep_digits,cursor] using conductor_with_tail hb hj B hp

theorem exposed_append {A B : List ℕ} (hA : Exposed A) (hB : Exposed B)
    (hp : PrimeWord B) : Exposed (A ++ B) := by
  intro n hn
  obtain ⟨K,hK⟩ := hB n hn
  let j := K+5
  have hj : 5 ≤ j := by dsimp [j]; omega
  obtain ⟨J,hJ⟩ := hA j hj
  refine ⟨J,fun k hk => (hK j (by dsimp [j]; omega)).trans ?_⟩
  have lifted := freeze_path (hJ k hk) B hp
  rw [cursor_after] at lifted
  simpa only [after,rep_digits,cursor] using lifted

private theorem factor_good {x : ℕ} (hx : 2 ≤ x) : GoodGroup x.primeFactorsList := by
  refine ⟨?_,fun p h => Nat.prime_of_mem_primeFactorsList h,Nat.primeFactorsList_sorted _⟩
  intro he
  have h := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
  rw [he,List.prod_nil] at h
  omega

/-- The first actual suffix step may coincide with refactoring the entire raw prefix. -/
theorem raw_prefix_step {x z y : ℕ} (hx : 2 ≤ x) (e : Step z y) :
    Step (val (toDigits x ++ toDigits z)) (val (word x.primeFactorsList ++ toDigits y)) := by
  obtain ⟨C,hC,active,zin,yout⟩ := step_iff_factor_groups.mp e
  have dz : toDigits z = word (C.map List.prod) := by rw [zin,canonical]
  have dy : toDigits y = word C.flatten := by rw [yout,canonical]
  apply step_iff_factor_groups.mpr
  refine ⟨x.primeFactorsList :: C,?_,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with eq | h
    · exact eq ▸ factor_good hx
    · exact hC g h
  · obtain ⟨g,hg,ha⟩ := active
    exact ⟨g,List.mem_cons_of_mem _ hg,ha⟩
  · simp only [List.map_cons,word_cons,Nat.prod_primeFactorsList (show x ≠ 0 by omega),dz]
  · simp only [List.flatten_cons,word_append,dy]

theorem visible_step {z y : ℕ} (h : Visible (toDigits z)) (e : Step z y) :
    Visible (toDigits y) := by
  obtain ⟨a,x,ha,hx,path⟩ := prepare_cut h 5 (by decide)
  have din : toDigits (val (toDigits x ++ toDigits z)) = toDigits x ++ toDigits z := by
    simpa only [word_cons,show word [] = [] from rfl,List.append_nil] using canonical [x,z]
  have dout : toDigits (val (word x.primeFactorsList ++ toDigits y)) = word x.primeFactorsList ++ toDigits y := by
    simpa only [word_append,word_cons,show word [] = [] from rfl,List.append_nil] using canonical (x.primeFactorsList ++ [y])
  have ed := pad_step a (raw_prefix_step hx e)
  unfold prependThrees at ed
  rw [din,dout] at ed
  rw [List.append_assoc] at path
  refine ⟨5,_,(path.tail ed).to_reflTransGen,List.replicate a 3 ++ word x.primeFactorsList,?_⟩
  have tail := prepend_digits (val (word x.primeFactorsList ++ toDigits y)) a
  simpa only [prependThrees,dout,List.append_assoc] using tail

theorem visible_path {z y : ℕ} (h : Visible (toDigits z)) (e : Relation.ReflTransGen Step z y) :
    Visible (toDigits y) := by
  induction e with
  | refl => exact h
  | tail _ edge ih => exact visible_step ih edge

theorem visible_suffix {t u : List ℕ} (h : Visible (t ++ u)) : Visible u := by
  obtain ⟨s,w,e,D,hd⟩ := h
  exact ⟨s,w,e,D ++ t,by rw [hd,List.append_assoc]⟩

end A401163.Interior
