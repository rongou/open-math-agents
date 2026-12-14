import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1
import Mathlib

/-!
Step `Transcendental.transcendental_gompertzConstant.R1.H2`: `aeval (-x) p = aeval x (p.comp (-X))`
and `p ↦ p.comp (-X)` is an involution, so `aeval (-x)` is injective when `aeval x` is.
-/

open Polynomial in
theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H2 := by
  intro x h
  rw [transcendental_iff_injective] at h ⊢
  intro p q hpq
  have key : ∀ r : ℚ[X], aeval (-x) r = aeval x (r.comp (-X)) := by
    intro r
    rw [aeval_comp]
    simp
  have e : ∀ r : ℚ[X], (r.comp (-X)).comp (-X) = r := by
    intro r
    rw [comp_assoc]
    simp
  have hpq' : aeval x (p.comp (-X)) = aeval x (q.comp (-X)) := by
    rw [← key, ← key]
    exact hpq
  have := h hpq'
  rw [← e p, ← e q, this]
