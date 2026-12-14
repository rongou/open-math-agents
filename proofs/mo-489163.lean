import OMAStatements.S_mo_489163
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hid hab
  have hφ : Measurable Real.arctan := Real.continuous_arctan.measurable
  have hid' := hid.comp hφ
  set U : Ω → ℝ := Real.arctan ∘ fun ω => max (X ω) (Y ω) with hU
  set V : Ω → ℝ := Real.arctan ∘ fun ω => a * X ω + b * Y ω with hV
  have hbound : ∀ x : ℝ, ‖Real.arctan x‖ ≤ Real.pi / 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hUi : Integrable U μ :=
    ⟨hid'.aemeasurable_fst.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := Real.pi / 2)
        (Filter.Eventually.of_forall fun ω => hbound _)⟩
  have hVi : Integrable V μ :=
    ⟨hid'.aemeasurable_snd.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := Real.pi / 2)
        (Filter.Eventually.of_forall fun ω => hbound _)⟩
  have hint : ∫ ω, U ω ∂μ = ∫ ω, V ω ∂μ := hid'.integral_eq
  have hle : ∀ᵐ ω ∂μ, V ω ≤ U ω := by
    filter_upwards [hnn] with ω hω
    simp only [hU, hV, Function.comp]
    apply Real.arctan_strictMono.monotone
    have h1 : X ω ≤ max (X ω) (Y ω) := le_max_left _ _
    have h2 : Y ω ≤ max (X ω) (Y ω) := le_max_right _ _
    have h3 : 0 ≤ max (X ω) (Y ω) := le_trans hω.1 h1
    nlinarith
  have hzero : V =ᵐ[μ] U := (integral_eq_iff_of_ae_le hVi hUi hle).mp hint.symm
  have heq : ∀ᵐ ω ∂μ, max (X ω) (Y ω) = a * X ω + b * Y ω := by
    filter_upwards [hzero] with ω hω
    simp only [hU, hV, Function.comp] at hω
    exact (Real.arctan_strictMono.injective hω).symm
  have hXY : X =ᵐ[μ] Y := by
    filter_upwards [heq, hnn] with ω h hω
    rcases le_total (X ω) (Y ω) with hxy | hxy
    · rw [max_eq_right hxy] at h
      nlinarith
    · rw [max_eq_left hxy] at h
      nlinarith
  refine ⟨hXY, fun hlt => ?_⟩
  filter_upwards [heq, hnn, hXY] with ω h hω hxy
  rw [hxy, max_self] at h
  simp only [Pi.zero_apply]
  rw [hxy]
  nlinarith
