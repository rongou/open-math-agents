import OMAReductions.R_Transcendental_exp_mul_pi_transcendental_R1
import Mathlib

/-! Each member of an algebraically independent family is transcendental. -/

theorem OMA.solution : OMA.R_Transcendental_exp_mul_pi_transcendental_R1.H2 := by
  intro h
  simpa using h.transcendental 0
