import OMAStatements.S_mo_144261

open OMA.S_mo_144261

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_144261.main := by
  intro X _ μ ψ hψ
  have h1 : eLpNorm ψ 2 μ = 1 := by
    rw [Lp.norm_def] at hψ
    exact (ENNReal.toReal_eq_one_iff _).1 hψ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
  have hne : (1 / (2 : ENNReal).toReal) ≠ 0 := by simp
  have h2 : ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ENNReal).toReal ∂μ = 1 := by
    apply ENNReal.rpow_left_injective hne
    show _ ^ (1 / (2 : ENNReal).toReal) = (1 : ENNReal) ^ (1 / (2 : ENNReal).toReal)
    rw [ENNReal.one_rpow]
    exact h1
  have key : ∀ x, ENNReal.ofReal (‖ψ x‖ ^ 2) = ‖ψ x‖ₑ ^ (2 : ENNReal).toReal := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ⟨μ.withDensity (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)),
    ⟨⟨?_⟩, fun s hs => withDensity_apply _ hs⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [key]
    exact h2
  · rintro ν ⟨_, hν⟩
    ext s hs
    rw [hν s hs, withDensity_apply _ hs]
