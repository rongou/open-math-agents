import OMAStatements.S_mo_303926
import Mathlib

open OMA.S_mo_303926 in
-- Differentiate termwise; the identity is cos^2 + sin^2 = 1.
theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have h := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    have e : fp a b t = a * -Real.sin t + b * Real.cos t := by unfold fp; ring
    rw [e]; exact h
  · have h := ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
    have e : -f a b t = -a * Real.cos t + b * -Real.sin t := by unfold f; ring
    rw [e]; exact h
  · unfold f fp
    nlinarith [Real.sin_sq_add_cos_sq t]
