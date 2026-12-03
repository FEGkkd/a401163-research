import Incidence
open OMA.S_oeis_a401163 Alphabet A401163.RoundThree A401163.RoundFour
namespace A401163.RoundTen

theorem three_rep (d : ℕ) : 3*repdigit d+1=10^d := by
  have z : appendThrees (0 : ℕ) d = repdigit d := by
    rw [decimal_append]
    simp [repdigit, show toDigits 0 = [] by decide]
  simpa only [z, Nat.mul_zero, Nat.zero_add, Nat.mul_one] using scale (0 : ℕ) d

theorem rep_join (a d : ℕ) : repdigit (a+d) = 10^a*repdigit d+repdigit a := by
  have big := three_rep (a+d)
  rw [pow_add] at big
  have carry := congrArg (fun n : ℕ => 10^a*n) (three_rep d)
  change 10^a * (3*repdigit d+1) = 10^a * 10^d at carry
  nlinarith only [big, carry, three_rep a]

theorem marked_gap {a d X r p : ℕ} (hp : p.Prime) (ten : ¬p ∣ 10) (unit : ¬p ∣ X)
    (h1 : p ∣ repdigit a * X + r) (h2 : p ∣ repdigit (a+d)*X+r) :
    p ∣ repdigit d := by
  rw [rep_join] at h2
  have eq : (10^a*repdigit d+repdigit a)*X+r =
      10^a*repdigit d*X+(repdigit a*X+r) := by ring
  rw [eq] at h2
  have diff := (Nat.dvd_add_left h1).mp h2
  rcases hp.dvd_mul.mp diff with left | right
  · rcases hp.dvd_mul.mp left with bad | ok
    · exact (ten (hp.dvd_of_dvd_pow bad)).elim
    · exact ok
  · exact (unit right).elim

#print axioms rep_join
#print axioms marked_gap
end A401163.RoundTen
