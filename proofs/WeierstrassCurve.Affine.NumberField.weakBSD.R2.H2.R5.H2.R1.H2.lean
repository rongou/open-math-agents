import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1
import Mathlib

namespace OMA.P_WbsdNFLogDerivBandH2

open Filter Topology

theorem h2 : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1.H2 := by
  intro L m hL hm
  obtain ⟨g, hg, hg1, hEq⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  -- the correction term tends to zero at `1`
  set h : ℂ → ℂ := fun z => (z - 1) * deriv g z / g z with hh
  have hcont : ContinuousAt h 1 :=
    ((continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt).div
      hg.continuousAt hg1
  have h0 : h 1 = 0 := by simp [hh]
  have hsmall : ∀ᶠ z in 𝓝 (1 : ℂ), ‖h z‖ < 1 / 2 := by
    have := hcont.tendsto
    rw [h0] at this
    exact (this.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun z hz => by simpa using hz
  -- local facts near `1`
  have hgan : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ g z := hg.eventually_analyticAt
  have hgne : ∀ᶠ z in 𝓝 (1 : ℂ), g z ≠ 0 := hg.continuousAt.eventually_ne hg1
  have hEq' : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 → L z = (z - 1) ^ m * g z := by
    rw [eventually_nhdsWithin_iff] at hEq
    filter_upwards [hEq] with z hz hz1
    simpa [smul_eq_mul] using hz hz1
  have hloc : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 →
      L =ᶠ[𝓝 z] fun w => (w - 1) ^ m * g w := by
    filter_upwards [hEq'.eventually_nhds] with z hz hz1
    filter_upwards [hz, isOpen_compl_singleton.mem_nhds hz1] with w hw hw1
    exact hw hw1
  have key : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 →
      L z ≠ 0 ∧ (z - 1) * logDeriv L z = m + h z := by
    filter_upwards [hEq', hloc, hgan, hgne] with z hz hzl hza hzn hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hLz : L z = (z - 1) ^ m * g z := hz hz1
    have hpow : HasDerivAt (fun w : ℂ => (w - 1) ^ m) ((m : ℂ) * (z - 1) ^ (m - 1)) z := by
      have h1 := hasDerivAt_zpow m (z - 1) (Or.inl hz1')
      have h2 : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
      have h3 := h1.comp z h2
      rw [mul_one] at h3
      exact h3
    have hprod := hpow.mul hza.differentiableAt.hasDerivAt
    have hder : deriv L z = (m : ℂ) * (z - 1) ^ (m - 1) * g z + (z - 1) ^ m * deriv g z := by
      rw [(hzl hz1).deriv_eq]
      exact hprod.deriv
    have hpm : (z - 1) ^ m ≠ 0 := zpow_ne_zero m hz1'
    refine ⟨by rw [hLz]; exact mul_ne_zero hpm hzn, ?_⟩
    rw [logDeriv_apply, hder, hLz, zpow_sub_one₀ hz1']
    simp only [hh]
    field_simp
  -- pass to real `x → 1⁺`
  have hreal : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  filter_upwards [hreal.eventually key, hreal.eventually hsmall, self_mem_nhdsWithin]
    with x hk hs hx
  have hx1 : (x : ℂ) ≠ 1 := by
    intro h'
    have : x = 1 := by exact_mod_cast h'
    rw [Set.mem_Ioi] at hx
    linarith
  obtain ⟨hne, heq⟩ := hk hx1
  refine ⟨hne, ?_⟩
  rw [heq, Complex.add_re, Complex.intCast_re]
  have hre : |(h (x : ℂ)).re| ≤ ‖h (x : ℂ)‖ := Complex.abs_re_le_norm _
  have : (m : ℝ) + (h (x : ℂ)).re - m = (h (x : ℂ)).re := by ring
  rw [this]
  linarith

end OMA.P_WbsdNFLogDerivBandH2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1.H2 := OMA.P_WbsdNFLogDerivBandH2.h2
