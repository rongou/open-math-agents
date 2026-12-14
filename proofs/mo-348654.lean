import OMAStatements.S_mo_348654
import Mathlib
open OMA.S_mo_348654
theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  have hc : ∀ γ : ℝ, Continuous (fun t : ℝ => axisRotation (t * γ)) := by
    intro γ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop
  have ho : ∀ θ : ℝ, (axisRotation θ).transpose * axisRotation θ = 1 := by
    intro θ
    ext i j; fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq θ]
  have hd : ∀ θ : ℝ, (axisRotation θ).det = 1 := by
    intro θ
    simp [axisRotation, Matrix.det_fin_three]; nlinarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨hc α, hc β, ?_, fun t => ⟨ho _, hd _, ho _, hd _, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [axisRotation]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
