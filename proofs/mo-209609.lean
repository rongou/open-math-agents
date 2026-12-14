import OMAStatements.S_mo_209609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209609.main := by
  intro a b c d l r x _ hn
  refine ⟨fun h y hy => ((h y hy).inv (hn y hy)).congr_deriv ?_, fun h y hy =>
    (((h y hy).inv (inv_ne_zero (hn y hy))).congr_of_eventuallyEq
      (.of_forall fun t => (inv_inv (x t)).symm)).congr_deriv ?_⟩
  all_goals have := hn y hy; field_simp; ring

