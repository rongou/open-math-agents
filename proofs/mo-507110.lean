import OMAStatements.S_mo_507110
import Mathlib
-- Credit: @pankajarm

theorem x507_int (M : ℝ) (hM : 0 < M) (R : ℝ) (hR : 0 ≤ R) :
    ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) = R / (R + M) ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun s : ℝ => s / (s + M) ^ 2) (1 / (x + M) ^ 2 - 2 * x / (x + M) ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hxM : x + M ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun s : ℝ => s + M) 1 x := (hasDerivAt_id x).add_const M
    have h2 : HasDerivAt (fun s : ℝ => s / (s + M) ^ 2) _ x :=
      (hasDerivAt_id' x).div (h1.pow 2) (pow_ne_zero 2 hxM)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousOn (fun s : ℝ => 1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) (Set.uIcc 0 R) := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hxM : x + M ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · exact continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2) (pow_ne_zero 2 hxM)
    · exact (continuousAt_const.mul continuousAt_id).div ((continuousAt_id.add continuousAt_const).pow 3) (pow_ne_zero 3 hxM)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

theorem x507_lim (M : ℝ) (hM : 0 < M) :
    Filter.Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3))
      Filter.atTop (nhds 0) := by
  have heq : (fun R : ℝ => R / (R + M) ^ 2) =ᶠ[Filter.atTop]
      (fun R : ℝ => ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3)) := by
    filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    exact (x507_int M hM R hR).symm
  refine Filter.Tendsto.congr' heq ?_
  have hup : Filter.Tendsto (fun R : ℝ => 1 / (R + M)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun R : ℝ => R + M) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ M Filter.tendsto_id
    have h := this.inv_tendsto_atTop
    simp only [one_div]
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    have hRM : 0 < R + M := by linarith
    rw [div_le_div_iff₀ (by positivity) hRM]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  refine ⟨fun M hM => ⟨x507_int M hM, x507_lim M hM⟩, ?_⟩
  intro X b c hX h1 h2
  have h3 : (X + c) ^ 2 - b ^ 2 ≠ 0 := by
    have : (X + c) ^ 2 - b ^ 2 = (X + b + c) * (X - b + c) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring
