import OMAStatements.S_mo_233835
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233835.main := by
  intro f hf
  refine ⟨?_, ?_⟩
  · have e : ∀ q : Polynomial ℤ, (f.map C).eval q = f.comp q := fun q => eval_map _ _
    have h := sub_dvd_eval_sub (f + X) X (f.map C)
    rw [e, e, comp_X, add_sub_cancel_right] at h
    simpa using dvd_add h (dvd_refl f)
  · rw [natDegree_comp, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega), sq]
