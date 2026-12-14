import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1
import Mathlib.Analysis.Calculus.LogDeriv

/-! The logarithmic-derivative bound for a meromorphic germ of finite order.
The residue calculation also appears in the parent BSD reduction by @ijohanne. -/

open Filter Topology

/-- Subtracting the order leaves the logarithmic derivative of the analytic factor,
multiplied by the centered variable. This remainder tends to zero. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H1_R1.H2 := by
  intro L m hL hm
  obtain ⟨g, hg, hg₁, heq⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let p (z : ℂ) := (z - 1) ^ m
  have hfactor : L =ᶠ[𝓝[≠] (1 : ℂ)] (fun z => p z * g z) := by
    simpa [Filter.EventuallyEq, p, smul_eq_mul] using heq
  have hderivEq := logDeriv_congr_nhdsNE hfactor
  have hnonzero : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), g z ≠ 0 := hg.continuousAt.eventually_ne hg₁
  have hlog : ContinuousAt (logDeriv g) (1 : ℂ) :=
    hg.deriv.continuousAt.div hg.continuousAt hg₁
  have hrem : ContinuousAt (fun z : ℂ => |((z - 1) * logDeriv g z).re|) 1 :=
    (Complex.continuous_re.continuousAt.comp ((continuousAt_id.sub continuousAt_const).mul hlog)).abs
  have hsmall : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), |((z - 1) * logDeriv g z).re| < 1 / 2 :=
    hrem.eventually_lt continuousAt_const (by norm_num)
  have hpunctured : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), z ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz
  have hnear : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      L z ≠ 0 ∧ |((z - 1) * logDeriv L z).re - (m : ℝ)| ≤ 1 / 2 := by
    filter_upwards [hpunctured, hfactor, hderivEq, hnonzero.filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds] with z hz hfact hderiv hgz hgan herr
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hpow : p z ≠ 0 := zpow_ne_zero _ hsub
    have hd : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
    have hp : logDeriv p z = (m : ℂ) / (z - 1) := by
      unfold p
      rw [logDeriv_fun_zpow hd, logDeriv_apply]
      change (m : ℂ) * (deriv (fun w : ℂ => id w - 1) z / (z - 1)) = _
      rw [deriv_sub_const, deriv_id', one_div, div_eq_mul_inv]
    have hid : (z - 1) * logDeriv L z = (m : ℂ) + (z - 1) * logDeriv g z := by
      rw [hderiv, logDeriv_mul z hpow hgz (hd.zpow (Or.inl hsub)) hgan.differentiableAt, hp, mul_add]
      field_simp
    refine ⟨hfact ▸ mul_ne_zero hpow hgz, ?_⟩
    rw [hid, Complex.add_re, Complex.intCast_re, add_sub_cancel_left]
    exact herr.le
  have hreal : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast ne_of_gt hx
  exact hreal.eventually hnear
