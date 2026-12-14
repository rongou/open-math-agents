import OMAStatements.S_mo_452689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -(ContinuousLinearMap.adjoint J), ?_, ?_, ?_, ?_⟩
  · have := hJ.clm_comp (ContinuousLinearMap.adjoint J)
    simpa [ContinuousLinearMap.coe_comp] using this
  · intro φ ψ
    simp [ContinuousLinearMap.adjoint_inner_left]
  · intro e ψ
    simp [ContinuousLinearMap.adjoint_inner_left, inner_neg_left]
  · intro h φ hφ
    apply ext_inner_right ℝ
    intro ψ
    rw [hφ ψ]
    simp [inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left]
    ring
