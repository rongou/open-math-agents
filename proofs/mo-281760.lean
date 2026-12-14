import OMAStatements.S_mo_281760
import Mathlib
open LaurentPolynomial OMA.S_mo_281760
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281760.main) := by
  intro h
  let a : LaurentPolynomial ℤ := T 1 - 1
  have ha : a ≠ 0 := by
    intro e
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) e
    norm_num [a] at he
  have ht : transfer a = 0 := by
    simp [transfer, a]
  have hi := h a (fun x y e => mul_right_cancel₀ ha e)
  have he : (0 : ℤ) = 1 := hi (by simp [ht])
  norm_num at he
