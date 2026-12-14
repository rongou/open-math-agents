import OMAStatements.S_mo_385528
import Mathlib
open OMA.S_mo_385528
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385528.main) := by
  intro h
  have := h (ZMod 3) (by rw [ZMod.ringChar_zmod_n]; norm_num) 2 (by unfold IsSquare; decide) ZMod.stdAddChar (by simpa using ZMod.isPrimitive_stdAddChar 3 one_ne_zero) (3/2) 3 (by norm_num) (by norm_num) (by norm_num) (Pi.single 0 1)
  simp [lpNorm, S_mo_385528.fourier, Pi.single_apply, S_mo_385528.mul, S_mo_385528.tr, apply_ite, Real.zero_rpow] at this
  norm_num [Real.inv_rpow, ← Real.rpow_neg] at this
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div, ← Real.rpow_neg (by norm_num), Real.rpow_le_rpow_left_iff (by norm_num)] at this
  norm_num at this
