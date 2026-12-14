import OMAStatements.S_mo_352708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hμ
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    subst hΛ
    ext f
    simp
  · rintro ⟨Λ, hΛ, -⟩
    rw [← hΛ]
    infer_instance
