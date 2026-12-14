import OMAStatements.S_mo_443809
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro H
  have hu : IsUnit (Matrix.diagonal ![(1 : ℂ), -1]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simp
  obtain ⟨c, hc⟩ := H 2 _ hu
  have he : (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • Matrix.diagonal ![(1 : ℂ), -1] =
      Matrix.diagonal ![1 - c, 1 + c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Matrix.diagonal_apply] <;> ring
  rw [he, spectrum_diagonal] at hc
  have h1 := hc (1 - c) ⟨0, rfl⟩
  have h2 := hc (1 + c) ⟨1, rfl⟩
  have h3 : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  have h4 : (1 - c) + (1 + c) = (2 : ℂ) := by ring
  rw [h4] at h3
  norm_num at h3
  linarith
