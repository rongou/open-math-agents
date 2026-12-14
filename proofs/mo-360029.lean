import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hn
  dsimp only
  change jacobiSum χ χ = _
  split_ifs with h
  · have hi : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h
    conv_lhs => arg 2; rw [← hi]
    rw [jacobiSum_nontrivial_inv hn]
    congr 1
    have hs : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by
      rw [hcard, pow_two, Nat.mul_mod]
      have hb := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases (p % 4) <;> decide)
    obtain ⟨x, hx⟩ := hs
    have hu : x ≠ 0 := by rintro rfl; simp at hx
    rw [hx, map_mul, ← MulChar.mul_apply, h, MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]
  · rw [pow_two]
    exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum (by exact_mod_cast Fintype.card_ne_zero (α := F)) h (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
