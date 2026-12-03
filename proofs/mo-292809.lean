import OMAStatements.S_mo_292809
import Mathlib
open Matrix
-- Original counterexample by @ivillar; statement by @etaubman.
-- Retains @rodolfoquint's negative-identity simplification (commit 66f37326).
-- Every principal submatrix of -1 is again -1, so all its determinants are nonzero.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292809.main) := by
  intro h
  have key := h ℚ 1 (-1) isSymm_one.neg (by simp)
    (by intro k hk _; simp [OMA.S_mo_292809.leadingMinor, submatrix_neg, submatrix_one, Fin.castLE_injective, det_neg])
    1 le_rfl one_pos
  unfold OMA.S_mo_292809.leadingMinor at key
  rw [det_fin_one, det_fin_zero] at key
  norm_num at key

