-- Upstream: statements/mo-348463.lean (declaration OMA.S_mo_348463.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_348463
import Mathlib

open OMA.S_mo_348463

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v dt hdt
  set V : NNReal := ⟨dt, hdt.le⟩ with hVdef
  have hV : V ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    exact hdt.ne' this
  have hg : ∀ m y, gaussDensity m dt y = ProbabilityTheory.gaussianPDFReal m V y :=
    fun m y => rfl
  have hpos : ∀ m y, 0 < gaussDensity m dt y := fun m y => by
    rw [hg]; exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ hV
  have hdt' : dt ≠ 0 := hdt.ne'
  constructor
  · have hlog : ∀ y, Real.log (gaussDensity (x + v * dt) dt y / gaussDensity x dt y) =
        v * y - (v * x + v ^ 2 * dt / 2) := by
      intro y
      simp only [gaussDensity]
      rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, Real.log_exp]
      field_simp
      ring
    simp_rw [hlog, hg]
    have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := x + v * dt) (f := fun y => v * y - (v * x + v ^ 2 * dt / 2)) hV
    simp only [smul_eq_mul] at h
    rw [← h, MeasureTheory.integral_sub, MeasureTheory.integral_const_mul, ProbabilityTheory.integral_id_gaussianReal,
      MeasureTheory.integral_const]
    · simp
      ring
    · exact ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).const_mul v
    · exact MeasureTheory.integrable_const _
  · simp [div_self (hpos _ _).ne']
