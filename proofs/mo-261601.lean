import OMAStatements.S_mo_261601
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_261601

theorem solutionAux : ∀ τ : ℂ, 0 < τ.im →
  let a := z₁ τ; let b := z₂ τ; let A := z₁ (star τ); let B := z₂ (star τ)
  ∀ η : Two, pair ((star τ - τ)⁻¹ • (wedge a A + wedge b B - wedge a B - wedge b A)) η = diagIntegral η := by
  intro τ hτ a b A B η
  have h : (starRingEnd ℂ) τ - τ ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  simp only [a, b, A, B, pair, wedge, z₁, z₂, diagIntegral]
  simp [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end OMA.S_mo_261601

theorem OMA.solution : type_of% @OMA.S_mo_261601.main := OMA.S_mo_261601.solutionAux
