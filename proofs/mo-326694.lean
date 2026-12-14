import OMAStatements.S_mo_326694
import Mathlib

open InnerProductSpace OMA.S_mo_326694 in
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf A
  have key : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left]
    congr 1
    change inner ℝ ((toDual ℝ E).symm (B x)) y = _
    exact toDual_symm_apply
  refine ⟨?_, ?_, key, ?_⟩
  · have h2 : HasFDerivAt (fun x => (energyRiesz E).symm (fderiv ℝ f x))
        (((energyRiesz E).symm : StrongDual ℝ E →L[ℝ] E).comp
          ((energyRiesz E).toContinuousLinearMap + B)) u :=
      ((energyRiesz E).symm : StrongDual ℝ E →L[ℝ] E).hasFDerivAt.comp u hf
    convert h2 using 1
    · funext x
      rfl
    · ext x
      simp [A]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    rw [key, real_inner_comm (A y) x, key, real_inner_comm x y, hB]
  · intro F _ _ _ J M hBJ
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [key, hBJ]
    simp [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
