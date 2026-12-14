import OMAStatements.S_arxiv_2610_35319
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS h
  have e : Sdot = -C - (S t).comp A + D.comp (S t) := by rw [← h]; abel
  subst e
  refine (hv.add (hS.clm_apply hu)).congr_deriv ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_add]
  abel
