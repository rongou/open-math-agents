import OMAStatements.S_mo_280569
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_280569.main := by
  intro C _ _ D _ _ A F _ _ G _ _ adj h
  have he : A = F.kernel := funext (fun X => propext (h X))
  subst A
  exact Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint adj
