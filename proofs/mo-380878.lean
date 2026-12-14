import OMAStatements.S_mo_380878
import Mathlib

open OMA.S_mo_380878

theorem OMA.solution : type_of% @OMA.S_mo_380878.main := by
  refine ⟨⟨1, one_pos, fun q _ hq i j => ?_⟩, ⟨![0, !₂[0, 1], 0], ?_, ?_⟩⟩
  · by_cases h : i = j
    · subst h; simp
    · exact hq i j h
  · intro i j _
    fin_cases i <;> fin_cases j <;>
      simp [p, PiLp.inner_apply, Fin.sum_univ_two]
  · rintro ⟨a, b, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [p, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0
    have e0' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h1
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h2
    simp at e0 e0' e1 e2
    linarith
