import Sweep
import R2
import TailDescent

open OMA.S_oeis_a401163
open A401163.RoundThree

theorem checked_length_hypothesis : OMA.R_oeis_a401163_R2.H2 := by
  intro n m hn hm
  exact conductor hn hm

theorem five_threes_escape :
    Nat.Prime 333337 ∧ Step (repdigit 5) 333337 := by
  constructor
  · norm_num1
  · have move : Edge [] [] 33333 333337 := by
      factorEdge (by simp) with [3,3,333] witness 333
    change Step (val (List.replicate 5 3)) 333337
    simpa only [Edge, Alphabet.word, List.map_nil, List.flatten_nil, List.nil_append,
      List.append_nil, Alphabet.decode, show List.replicate 5 3 = toDigits 33333 by decide]
      using move

#check OMA.R_oeis_a401163_R2.main
#print axioms OMA.R_oeis_a401163_R2.main
#print axioms checked_length_hypothesis
#print axioms A401163.RoundThree.sweep
#print axioms A401163.RoundThree.shorter_exception
#print axioms five_threes_escape
