import OMAStatements.S_mo_308699
import Mathlib.LinearAlgebra.Matrix.Block

open OMA.S_mo_308699

theorem OMA.solution : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g hg
  have hb : Matrix.BlockTriangular (g : Matrix (Fin n) (Fin n) k) id := by
    intro i j h
    exact hg i j h
  have hi : isUpperTri (↑g⁻¹ : Matrix (Fin n) (Fin n) k) := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    have h := Matrix.blockTriangular_inv_of_blockTriangular hb
    intro i j hij
    exact h hij
  refine ⟨hi, ?_⟩
  intro X hX i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : j < a
  · rw [hg a j ha, mul_zero]
  rw [Matrix.mul_apply]
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb' : b < i
  · rw [hi i b hb', zero_mul]
  rw [hX b a (by omega), mul_zero]
