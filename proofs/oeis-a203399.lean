import OMAStatements.S_oeis_a203399

/-!
# Refuting the vanishing part of the A203399 conjecture
For n = 18 the word (BBWBWW)^3 has period 6 and no reflection symmetry, so its dihedral orbit has
12 elements, although 12 does not divide 18. Hence T(18, 12) is not 0.
-/

open OMA.S_oeis_a203399

/-- The word (BBWBWW)^3 of length 18. -/
def w0 : Fin 18 → Bool := fun x => [true, true, false, true, false, false].getD (x.val % 6) false

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203399.main) := fun h => by
  have := (h 18 12 (by norm_num) (by norm_num)).2 (by norm_num)
  rw [T, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_image_of_mem _ (Finset.mem_univ w0)) (by decide +kernel)
