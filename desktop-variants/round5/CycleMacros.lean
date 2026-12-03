import Absorption

open OMA.S_oeis_a401163 Alphabet
open A401163.RoundTwo (fragment)
open A401163.RoundThree (Edge Path)
namespace A401163.RoundFive.Cycle
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private lemma factorImage {n : ℕ} {fs : List ℕ} (hn : ¬Nat.Prime n)
    (hprod : fs.prod = n) (hprime : ∀ p ∈ fs, Nat.Prime p)
    (hs : fs.Pairwise (· ≤ ·)) : image (toDigits n) = word fs := by
  have eq := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hprod hprime)
  simp only [image, Alphabet.decode, if_neg hn, ← eq, word]


private lemma img2 : image (toDigits 2) = toDigits 2 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 2 by norm_num)]

private lemma img3 : image (toDigits 3) = toDigits 3 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 3 by norm_num)]

private lemma img5 : image (toDigits 5) = toDigits 5 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 5 by norm_num)]

private lemma nprime6 : ¬Nat.Prime 6 := by norm_num
private lemma img6 : image (toDigits 6) = word [2, 3] := by
  apply factorImage nprime6 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img7 : image (toDigits 7) = toDigits 7 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 7 by norm_num)]

private lemma nprime9 : ¬Nat.Prime 9 := by norm_num
private lemma img9 : image (toDigits 9) = word [3, 3] := by
  apply factorImage nprime9 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime10 : ¬Nat.Prime 10 := by norm_num
private lemma img10 : image (toDigits 10) = word [2, 5] := by
  apply factorImage nprime10 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img11 : image (toDigits 11) = toDigits 11 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 11 by norm_num)]

private lemma nprime15 : ¬Nat.Prime 15 := by norm_num
private lemma img15 : image (toDigits 15) = word [3, 5] := by
  apply factorImage nprime15 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img17 : image (toDigits 17) = toDigits 17 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 17 by norm_num)]

private lemma nprime25 : ¬Nat.Prime 25 := by norm_num
private lemma img25 : image (toDigits 25) = word [5, 5] := by
  apply factorImage nprime25 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img31 : image (toDigits 31) = toDigits 31 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 31 by norm_num)]

private lemma nprime33 : ¬Nat.Prime 33 := by norm_num
private lemma img33 : image (toDigits 33) = word [3, 11] := by
  apply factorImage nprime33 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime35 : ¬Nat.Prime 35 := by norm_num
private lemma img35 : image (toDigits 35) = word [5, 7] := by
  apply factorImage nprime35 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img47 : image (toDigits 47) = toDigits 47 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 47 by norm_num)]

private lemma nprime49 : ¬Nat.Prime 49 := by norm_num
private lemma img49 : image (toDigits 49) = word [7, 7] := by
  apply factorImage nprime49 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img71 : image (toDigits 71) = toDigits 71 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 71 by norm_num)]

private lemma nprime77 : ¬Nat.Prime 77 := by norm_num
private lemma img77 : image (toDigits 77) = word [7, 11] := by
  apply factorImage nprime77 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma img79 : image (toDigits 79) = toDigits 79 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 79 by norm_num)]

private lemma nprime111 : ¬Nat.Prime 111 := by norm_num
private lemma img111 : image (toDigits 111) = word [3, 37] := by
  apply factorImage nprime111 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime237 : ¬Nat.Prime 237 := by norm_num
private lemma img237 : image (toDigits 237) = word [3, 79] := by
  apply factorImage nprime237 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime355 : ¬Nat.Prime 355 := by norm_num
private lemma img355 : image (toDigits 355) = word [5, 71] := by
  apply factorImage nprime355 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime395 : ¬Nat.Prime 395 := by norm_num
private lemma img395 : image (toDigits 395) = word [5, 79] := by
  apply factorImage nprime395 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime553 : ¬Nat.Prime 553 := by norm_num
private lemma img553 : image (toDigits 553) = word [7, 79] := by
  apply factorImage nprime553 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime711 : ¬Nat.Prime 711 := by norm_num
private lemma img711 : image (toDigits 711) = word [3, 3, 79] := by
  apply factorImage nprime711 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private lemma nprime737 : ¬Nat.Prime 737 := by norm_num
private lemma img737 : image (toDigits 737) = word [11, 67] := by
  apply factorImage nprime737 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime777 : ¬Nat.Prime 777 := by norm_num
private lemma img777 : image (toDigits 777) = word [3, 7, 37] := by
  apply factorImage nprime777 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private lemma img911 : image (toDigits 911) = toDigits 911 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 911 by norm_num)]

private lemma img947 : image (toDigits 947) = toDigits 947 := by
  simp only [image, Alphabet.decode, if_pos (show Nat.Prime 947 by norm_num)]

private lemma nprime1357 : ¬Nat.Prime 1357 := by norm_num
private lemma img1357 : image (toDigits 1357) = word [23, 59] := by
  apply factorImage nprime1357 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime1379 : ¬Nat.Prime 1379 := by norm_num
private lemma img1379 : image (toDigits 1379) = word [7, 197] := by
  apply factorImage nprime1379 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime1779 : ¬Nat.Prime 1779 := by norm_num
private lemma img1779 : image (toDigits 1779) = word [3, 593] := by
  apply factorImage nprime1779 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime1954 : ¬Nat.Prime 1954 := by norm_num
private lemma img1954 : image (toDigits 1954) = word [2, 977] := by
  apply factorImage nprime1954 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime1961 : ¬Nat.Prime 1961 := by norm_num
private lemma img1961 : image (toDigits 1961) = word [37, 53] := by
  apply factorImage nprime1961 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime2359 : ¬Nat.Prime 2359 := by norm_num
private lemma img2359 : image (toDigits 2359) = word [7, 337] := by
  apply factorImage nprime2359 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime3379 : ¬Nat.Prime 3379 := by norm_num
private lemma img3379 : image (toDigits 3379) = word [31, 109] := by
  apply factorImage nprime3379 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime5933 : ¬Nat.Prime 5933 := by norm_num
private lemma img5933 : image (toDigits 5933) = word [17, 349] := by
  apply factorImage nprime5933 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime7117 : ¬Nat.Prime 7117 := by norm_num
private lemma img7117 : image (toDigits 7117) = word [11, 647] := by
  apply factorImage nprime7117 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime7471 : ¬Nat.Prime 7471 := by norm_num
private lemma img7471 : image (toDigits 7471) = word [31, 241] := by
  apply factorImage nprime7471 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime11647 : ¬Nat.Prime 11647 := by norm_num
private lemma img11647 : image (toDigits 11647) = word [19, 613] := by
  apply factorImage nprime11647 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime17133 : ¬Nat.Prime 17133 := by norm_num
private lemma img17133 : image (toDigits 17133) = word [3, 5711] := by
  apply factorImage nprime17133 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime18391 : ¬Nat.Prime 18391 := by norm_num
private lemma img18391 : image (toDigits 18391) = word [53, 347] := by
  apply factorImage nprime18391 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime31179 : ¬Nat.Prime 31179 := by norm_num
private lemma img31179 : image (toDigits 31179) = word [3, 19, 547] := by
  apply factorImage nprime31179 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private lemma nprime33571 : ¬Nat.Prime 33571 := by norm_num
private lemma img33571 : image (toDigits 33571) = word [59, 569] := by
  apply factorImage nprime33571 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime37533 : ¬Nat.Prime 37533 := by norm_num
private lemma img37533 : image (toDigits 37533) = word [3, 12511] := by
  apply factorImage nprime37533 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime53347 : ¬Nat.Prime 53347 := by norm_num
private lemma img53347 : image (toDigits 53347) = word [7, 7621] := by
  apply factorImage nprime53347 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime59569 : ¬Nat.Prime 59569 := by norm_num
private lemma img59569 : image (toDigits 59569) = word [71, 839] := by
  apply factorImage nprime59569 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime74739 : ¬Nat.Prime 74739 := by norm_num
private lemma img74739 : image (toDigits 74739) = word [3, 7, 3559] := by
  apply factorImage nprime74739 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private lemma nprime124111 : ¬Nat.Prime 124111 := by norm_num
private lemma img124111 : image (toDigits 124111) = word [13, 9547] := by
  apply factorImage nprime124111 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime329777 : ¬Nat.Prime 329777 := by norm_num
private lemma img329777 : image (toDigits 329777) = word [7, 47111] := by
  apply factorImage nprime329777 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime357337 : ¬Nat.Prime 357337 := by norm_num
private lemma img357337 : image (toDigits 357337) = word [31, 11527] := by
  apply factorImage nprime357337 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime375197 : ¬Nat.Prime 375197 := by norm_num
private lemma img375197 : image (toDigits 375197) = word [457, 821] := by
  apply factorImage nprime375197 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime733727 : ¬Nat.Prime 733727 := by norm_num
private lemma img733727 : image (toDigits 733727) = word [751, 977] := by
  apply factorImage nprime733727 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime3317377 : ¬Nat.Prime 3317377 := by norm_num
private lemma img3317377 : image (toDigits 3317377) = word [7, 473911] := by
  apply factorImage nprime3317377 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime5777947 : ¬Nat.Prime 5777947 := by norm_num
private lemma img5777947 : image (toDigits 5777947) = word [7, 825421] := by
  apply factorImage nprime5777947 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma nprime37575911 : ¬Nat.Prime 37575911 := by norm_num
private lemma img37575911 : image (toDigits 37575911) = word [457, 82223] := by
  apply factorImage nprime37575911 (by decide +kernel) _ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma edge77to711 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 77 711 := by
  exact fragment (C := [77]) A B ctx (by decide +kernel)
    ⟨77, by decide, nprime77⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img77] <;> decide +kernel)

private lemma edge711to3379 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 711 3379 := by
  exact fragment (C := [711]) A B ctx (by decide +kernel)
    ⟨711, by decide, nprime711⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img711] <;> decide +kernel)

private lemma edge3379to31179 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3379 31179 := by
  exact fragment (C := [33, 79]) A B ctx (by decide +kernel)
    ⟨33, by decide, nprime33⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img33, img79] <;> decide +kernel)

private lemma edge31179to319547 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 31179 319547 := by
  exact fragment (C := [31179]) A B ctx (by decide +kernel)
    ⟨31179, by decide, nprime31179⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31179] <;> decide +kernel)

private lemma edge319547to329777 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 319547 329777 := by
  exact fragment (C := [3, 1954, 7]) A B ctx (by decide +kernel)
    ⟨1954, by decide, nprime1954⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img1954, img7] <;> decide +kernel)

private lemma edge329777to747111 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 329777 747111 := by
  exact fragment (C := [329777]) A B ctx (by decide +kernel)
    ⟨329777, by decide, nprime329777⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img329777] <;> decide +kernel)

private lemma edge747111to3124111 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 747111 3124111 := by
  exact fragment (C := [7471, 11]) A B ctx (by decide +kernel)
    ⟨7471, by decide, nprime7471⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img7471, img11] <;> decide +kernel)

private lemma edge3124111to3139547 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3124111 3139547 := by
  exact fragment (C := [3, 124111]) A B ctx (by decide +kernel)
    ⟨124111, by decide, nprime124111⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img124111] <;> decide +kernel)

private lemma edge3139547to3157947 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3139547 3157947 := by
  exact fragment (C := [31, 395, 47]) A B ctx (by decide +kernel)
    ⟨395, by decide, nprime395⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img395, img47] <;> decide +kernel)

private lemma edge3157947to3357947 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3157947 3357947 := by
  exact fragment (C := [3, 15, 7, 947]) A B ctx (by decide +kernel)
    ⟨15, by decide, nprime15⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img15, img7, img947] <;> decide +kernel)

private lemma edge3357947to3577947 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3357947 3577947 := by
  exact fragment (C := [3, 35, 7, 947]) A B ctx (by decide +kernel)
    ⟨35, by decide, nprime35⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img35, img7, img947] <;> decide +kernel)

private lemma edge3577947to5777947 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3577947 5777947 := by
  exact fragment (C := [35, 7, 7, 947]) A B ctx (by decide +kernel)
    ⟨35, by decide, nprime35⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img35, img7, img947] <;> decide +kernel)

private lemma edge5777947to7825421 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 5777947 7825421 := by
  exact fragment (C := [5777947]) A B ctx (by decide +kernel)
    ⟨5777947, by decide, nprime5777947⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img5777947] <;> decide +kernel)

private lemma edge777to7117 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 777 7117 := by
  exact fragment (C := [77, 7]) A B ctx (by decide +kernel)
    ⟨77, by decide, nprime77⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img77, img7] <;> decide +kernel)

private lemma edge7117to11647 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 7117 11647 := by
  exact fragment (C := [7117]) A B ctx (by decide +kernel)
    ⟨7117, by decide, nprime7117⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img7117] <;> decide +kernel)

private lemma edge11647to19613 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 11647 19613 := by
  exact fragment (C := [11647]) A B ctx (by decide +kernel)
    ⟨11647, by decide, nprime11647⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img11647] <;> decide +kernel)

private lemma edge19613to37533 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 19613 37533 := by
  exact fragment (C := [1961, 3]) A B ctx (by decide +kernel)
    ⟨1961, by decide, nprime1961⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img1961, img3] <;> decide +kernel)

private lemma edge37533to312511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 37533 312511 := by
  exact fragment (C := [37533]) A B ctx (by decide +kernel)
    ⟨37533, by decide, nprime37533⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img37533] <;> decide +kernel)

private lemma edge312511to315511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 312511 315511 := by
  exact fragment (C := [31, 25, 11]) A B ctx (by decide +kernel)
    ⟨25, by decide, nprime25⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img25, img11] <;> decide +kernel)

private lemma edge315511to335511 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 315511 335511 := by
  exact fragment (C := [3, 15, 5, 11]) A B ctx (by decide +kernel)
    ⟨15, by decide, nprime15⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img15, img5, img11] <;> decide +kernel)

private lemma edge335511to357111 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 335511 357111 := by
  exact fragment (C := [3, 355, 11]) A B ctx (by decide +kernel)
    ⟨355, by decide, nprime355⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img355, img11] <;> decide +kernel)

private lemma edge357111to357337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 357111 357337 := by
  exact fragment (C := [3, 5, 7, 111]) A B ctx (by decide +kernel)
    ⟨111, by decide, nprime111⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img5, img7, img111] <;> decide +kernel)

private lemma edge357337to3111527 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 357337 3111527 := by
  exact fragment (C := [357337]) A B ctx (by decide +kernel)
    ⟨357337, by decide, nprime357337⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img357337] <;> decide +kernel)

private lemma edge3111527to3113527 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3111527 3113527 := by
  exact fragment (C := [3, 11, 15, 2, 7]) A B ctx (by decide +kernel)
    ⟨15, by decide, nprime15⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img11, img15, img2, img7] <;> decide +kernel)

private lemma edge3113527to3115727 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3113527 3115727 := by
  exact fragment (C := [3, 11, 35, 2, 7]) A B ctx (by decide +kernel)
    ⟨35, by decide, nprime35⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img11, img35, img2, img7] <;> decide +kernel)

private lemma edge3115727to3135727 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3115727 3135727 := by
  exact fragment (C := [31, 15, 7, 2, 7]) A B ctx (by decide +kernel)
    ⟨15, by decide, nprime15⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img15, img7, img2] <;> decide +kernel)

private lemma edge3135727to3235927 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3135727 3235927 := by
  exact fragment (C := [3, 1357, 2, 7]) A B ctx (by decide +kernel)
    ⟨1357, by decide, nprime1357⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img1357, img2, img7] <;> decide +kernel)

private lemma edge3235927to3733727 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3235927 3733727 := by
  exact fragment (C := [3, 2359, 2, 7]) A B ctx (by decide +kernel)
    ⟨2359, by decide, nprime2359⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img2359, img2, img7] <;> decide +kernel)

private lemma edge3733727to3751977 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3733727 3751977 := by
  exact fragment (C := [3, 733727]) A B ctx (by decide +kernel)
    ⟨733727, by decide, nprime733727⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img733727] <;> decide +kernel)

private lemma edge3751977to4578217 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3751977 4578217 := by
  exact fragment (C := [375197, 7]) A B ctx (by decide +kernel)
    ⟨375197, by decide, nprime375197⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img375197, img7] <;> decide +kernel)

private lemma edge777to3737 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 777 3737 := by
  exact fragment (C := [777]) A B ctx (by decide +kernel)
    ⟨777, by decide, nprime777⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img777] <;> decide +kernel)

private lemma edge3737to31167 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3737 31167 := by
  exact fragment (C := [3, 737]) A B ctx (by decide +kernel)
    ⟨737, by decide, nprime737⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img737] <;> decide +kernel)

private lemma edge31167to311237 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 31167 311237 := by
  exact fragment (C := [3, 11, 6, 7]) A B ctx (by decide +kernel)
    ⟨6, by decide, nprime6⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img11, img6, img7] <;> decide +kernel)

private lemma edge311237to311379 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 311237 311379 := by
  exact fragment (C := [3, 11, 237]) A B ctx (by decide +kernel)
    ⟨237, by decide, nprime237⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img11, img237] <;> decide +kernel)

private lemma edge311379to317197 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 311379 317197 := by
  exact fragment (C := [31, 1379]) A B ctx (by decide +kernel)
    ⟨1379, by decide, nprime1379⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img1379] <;> decide +kernel)

private lemma edge317197to3171337 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 317197 3171337 := by
  exact fragment (C := [31, 71, 9, 7]) A B ctx (by decide +kernel)
    ⟨9, by decide, nprime9⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img71, img9, img7] <;> decide +kernel)

private lemma edge3171337to3357117 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3171337 3357117 := by
  exact fragment (C := [3, 17133, 7]) A B ctx (by decide +kernel)
    ⟨17133, by decide, nprime17133⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img17133, img7] <;> decide +kernel)

private lemma edge3357117to5956917 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3357117 5956917 := by
  exact fragment (C := [33571, 17]) A B ctx (by decide +kernel)
    ⟨33571, by decide, nprime33571⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img33571, img17] <;> decide +kernel)

private lemma edge5956917to7183917 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 5956917 7183917 := by
  exact fragment (C := [59569, 17]) A B ctx (by decide +kernel)
    ⟨59569, by decide, nprime59569⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img59569, img17] <;> decide +kernel)

private lemma edge7183917to7533477 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 7183917 7533477 := by
  exact fragment (C := [7, 18391, 7]) A B ctx (by decide +kernel)
    ⟨18391, by decide, nprime18391⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img7, img18391] <;> decide +kernel)

private lemma edge7533477to7776217 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 7533477 7776217 := by
  exact fragment (C := [7, 53347, 7]) A B ctx (by decide +kernel)
    ⟨53347, by decide, nprime53347⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img7, img53347] <;> decide +kernel)

private lemma edge3379to31109 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3379 31109 := by
  exact fragment (C := [3379]) A B ctx (by decide +kernel)
    ⟨3379, by decide, nprime3379⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3379] <;> decide +kernel)

private lemma edge31109to312533 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 31109 312533 := by
  exact fragment (C := [31, 10, 9]) A B ctx (by decide +kernel)
    ⟨10, by decide, nprime10⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img10, img9] <;> decide +kernel)

private lemma edge312533to315533 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 312533 315533 := by
  exact fragment (C := [31, 25, 3, 3]) A B ctx (by decide +kernel)
    ⟨25, by decide, nprime25⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img25, img3] <;> decide +kernel)

private lemma edge315533to317793 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 315533 317793 := by
  exact fragment (C := [31, 553, 3]) A B ctx (by decide +kernel)
    ⟨553, by decide, nprime553⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img31, img553, img3] <;> decide +kernel)

private lemma edge317793to335933 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 317793 335933 := by
  exact fragment (C := [3, 1779, 3]) A B ctx (by decide +kernel)
    ⟨1779, by decide, nprime1779⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img1779] <;> decide +kernel)

private lemma edge335933to3317349 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 335933 3317349 := by
  exact fragment (C := [3, 3, 5933]) A B ctx (by decide +kernel)
    ⟨5933, by decide, nprime5933⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img5933] <;> decide +kernel)

private lemma edge3317349to3317377 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3317349 3317377 := by
  exact fragment (C := [3, 3, 17, 3, 49]) A B ctx (by decide +kernel)
    ⟨49, by decide, nprime49⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img17, img49] <;> decide +kernel)

private lemma edge3317377to7473911 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 3317377 7473911 := by
  exact fragment (C := [3317377]) A B ctx (by decide +kernel)
    ⟨3317377, by decide, nprime3317377⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3317377] <;> decide +kernel)

private lemma edge7473911to37355911 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 7473911 37355911 := by
  exact fragment (C := [74739, 11]) A B ctx (by decide +kernel)
    ⟨74739, by decide, nprime74739⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img74739, img11] <;> decide +kernel)

private lemma edge37355911to37575911 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 37355911 37575911 := by
  exact fragment (C := [3, 7, 35, 5, 911]) A B ctx (by decide +kernel)
    ⟨35, by decide, nprime35⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img3, img7, img35, img5, img911] <;> decide +kernel)

private lemma edge37575911to45782223 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Edge A B 37575911 45782223 := by
  exact fragment (C := [37575911]) A B ctx (by decide +kernel)
    ⟨37575911, by decide, nprime37575911⟩ (by decide +kernel) (by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, img37575911] <;> decide +kernel)

theorem path7825421 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 77 7825421 :=
  (((((((((((((Relation.TransGen.single (show Step _ _ from edge77to711 A B ctx)).tail (edge711to3379 A B ctx)).tail (edge3379to31179 A B ctx)).tail (edge31179to319547 A B ctx)).tail (edge319547to329777 A B ctx)).tail (edge329777to747111 A B ctx)).tail (edge747111to3124111 A B ctx)).tail (edge3124111to3139547 A B ctx)).tail (edge3139547to3157947 A B ctx)).tail (edge3157947to3357947 A B ctx)).tail (edge3357947to3577947 A B ctx)).tail (edge3577947to5777947 A B ctx)).tail (edge5777947to7825421 A B ctx))
#print axioms path7825421

theorem path4578217 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 777 4578217 :=
  (((((((((((((((((Relation.TransGen.single (show Step _ _ from edge777to7117 A B ctx)).tail (edge7117to11647 A B ctx)).tail (edge11647to19613 A B ctx)).tail (edge19613to37533 A B ctx)).tail (edge37533to312511 A B ctx)).tail (edge312511to315511 A B ctx)).tail (edge315511to335511 A B ctx)).tail (edge335511to357111 A B ctx)).tail (edge357111to357337 A B ctx)).tail (edge357337to3111527 A B ctx)).tail (edge3111527to3113527 A B ctx)).tail (edge3113527to3115727 A B ctx)).tail (edge3115727to3135727 A B ctx)).tail (edge3135727to3235927 A B ctx)).tail (edge3235927to3733727 A B ctx)).tail (edge3733727to3751977 A B ctx)).tail (edge3751977to4578217 A B ctx))
#print axioms path4578217

theorem path7776217 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 777 7776217 :=
  (((((((((((Relation.TransGen.single (show Step _ _ from edge777to3737 A B ctx)).tail (edge3737to31167 A B ctx)).tail (edge31167to311237 A B ctx)).tail (edge311237to311379 A B ctx)).tail (edge311379to317197 A B ctx)).tail (edge317197to3171337 A B ctx)).tail (edge3171337to3357117 A B ctx)).tail (edge3357117to5956917 A B ctx)).tail (edge5956917to7183917 A B ctx)).tail (edge7183917to7533477 A B ctx)).tail (edge7533477to7776217 A B ctx))
#print axioms path7776217

theorem path45782223 (A B : List ℕ) (ctx : ∀ p ∈ A ++ B, Nat.Prime p) :
    Path A B 77 45782223 :=
  (((((((((((((Relation.TransGen.single (show Step _ _ from edge77to711 A B ctx)).tail (edge711to3379 A B ctx)).tail (edge3379to31109 A B ctx)).tail (edge31109to312533 A B ctx)).tail (edge312533to315533 A B ctx)).tail (edge315533to317793 A B ctx)).tail (edge317793to335933 A B ctx)).tail (edge335933to3317349 A B ctx)).tail (edge3317349to3317377 A B ctx)).tail (edge3317377to7473911 A B ctx)).tail (edge7473911to37355911 A B ctx)).tail (edge37355911to37575911 A B ctx)).tail (edge37575911to45782223 A B ctx))
#print axioms path45782223

end A401163.RoundFive.Cycle
