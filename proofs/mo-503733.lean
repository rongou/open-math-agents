-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @deepqntm, commit 623656cf49e433d46bd0eb9a04cb6ffcf508e513.
-- Proof adapted from lefttosolve2/open-math-agents PR #227029 by @shubhamphal, Apache-2.0.

import OMAStatements.S_mo_503733

/-!
# Smooth gradient approximation for finite Fisher information

We prove that on every nonempty smooth bounded Euclidean domain `Ω ⊆ ℝᵈ` (`d > 0`), for every
probability density `ρ ≥ 0` on `Ω` with distributional gradient `∇ρ = ρ v ∈ L¹(Ω)` and finite
Fisher information `v ∈ L²(ρ dx)`, the logarithmic derivative `v` lies in the `L²(ρ dx)`-closure
of `{∇φ : φ ∈ C^∞(ℝᵈ)}`, and in particular admits a sequence `φₙ` of `C¹(closure Ω)` functions
with `∫ ‖v - ∇φₙ‖² d(ρ dx) → 0`.

Proof outline:
1. By orthogonal duality in the real Hilbert space `L²(ρ dx; ℝᵈ)`, it suffices to show that
   every `w ∈ L²(ρ dx; ℝᵈ)` satisfying `∫ ⟨∇φ, w⟩ d(ρ dx) = 0` for all `φ ∈ C^∞(ℝᵈ)` also
   satisfies `∫ ⟨v, w⟩ d(ρ dx) = 0`. Note `J := 1_Ω · ρ w ∈ L¹(ℝᵈ; ℝᵈ)` is globally
   divergence-free on `ℝᵈ` (including zero normal flux across `∂Ω`).
2. Using a global smooth reflection diffeomorphism `ψ(y) = y + t(y) ∇r(y)` inverting the sign
   of the defining function `r` across `frontier Ω` (whose differential on `frontier Ω` is the
   orthogonal Householder reflection across `(∇r)⊥`), together with a squared cutoff `χ(r)²`
   and the Piola identity, we extend `(ρ, v)` to `(ρ̃, ṽ)` on all of `ℝᵈ` with `ρ̃ ≥ 1_Ω ρ ≥ 0`,
   global distributional gradient `∇ρ̃ = ρ̃ ṽ ∈ L¹(ℝᵈ)`, and `∫ ρ̃ ‖ṽ‖² < ∞`. We also show
   `volume (frontier Ω) = 0` via the Besicovitch Lebesgue density theorem.
3. Convolving with a radially symmetric smooth mollifier `η_ε`, Fubini yields
   `∫ ⟨∇ρ̃_ε, J_ε⟩ / (ρ̃_ε + δ) = ∫ ⟨∇(log(ρ̃_ε + δ) * η_ε), J⟩ = 0` for all `ε, δ > 0`.
   Pointwise Cauchy-Schwarz dominates the integrand by `G * η_ε` where
   `G = (1/2)(ρ̃ ‖ṽ‖² + 1_Ω ρ ‖w‖²) ∈ L¹(ℝᵈ)` (using `ρ̃_ε ≥ (1_Ω ρ)_ε`). Passing `δ → 0⁺` by
   dominated convergence and then `ε_m → 0⁺` along an a.e.-convergent `L¹` subsequence via
   Pratt's lemma gives `∫_Ω ρ ⟨v, w⟩ = 0`.
-/

namespace Mo503733Proof

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology Convolution

abbrev E (d : ℕ) := OMA.S_mo_503733.Space d

/-! ## Section 1: Symmetric smooth mollifier, `L¹` approximation, and Pratt convergence -/

section Mollifier

noncomputable def stdBump (d : ℕ) : ContDiffBump (0 : E d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def molKernel (d : ℕ) (ε : ℝ) (z : E d) : ℝ :=
  (ε⁻¹ ^ d) * (stdBump d).normed (volume : Measure (E d)) (ε⁻¹ • z)

lemma molKernel_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : E d) :
    0 ≤ molKernel d ε z :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) d) ((stdBump d).nonneg_normed (ε⁻¹ • z))

lemma molKernel_neg {d : ℕ} (ε : ℝ) (z : E d) :
    molKernel d ε (-z) = molKernel d ε z := by
  simp only [molKernel, smul_neg, ContDiffBump.normed_neg]

lemma molKernel_sub_comm {d : ℕ} (ε : ℝ) (x y : E d) :
    molKernel d ε (x - y) = molKernel d ε (y - x) := by
  rw [← molKernel_neg, neg_sub]

lemma molKernel_contDiff {d : ℕ} (ε : ℝ) :
    ContDiff ℝ ∞ (molKernel d ε) := by
  unfold molKernel
  exact contDiff_const.mul
    ((stdBump d).contDiff_normed.comp (contDiff_id.const_smul ε⁻¹))

lemma molKernel_eq_zero_of_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) {z : E d} (hz : ε ≤ ‖z‖) :
    molKernel d ε z = 0 := by
  unfold molKernel
  have h1 : (stdBump d).rOut ≤ ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    change (1 : ℝ) ≤ ε⁻¹ * ‖z‖
    rwa [le_inv_mul_iff₀ hε, mul_one]
  have hnot : ε⁻¹ • z ∉ Function.support ((stdBump d).normed (volume : Measure (E d))) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.mpr h1
  rw [Function.notMem_support.mp hnot, mul_zero]

lemma molKernel_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (molKernel d ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) ε) ?_
  intro z hz
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact molKernel_eq_zero_of_le hε hz.le

lemma molKernel_bdd {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E d, |molKernel d ε z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) ε).exists_bound_of_continuousOn
    (molKernel_contDiff ε).continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ ε
  · exact (hM z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
  · rw [molKernel_eq_zero_of_le hε (le_of_not_ge hz), abs_zero]
    exact le_max_right _ _

lemma molKernel_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (molKernel d ε) (volume : Measure (E d)) :=
  (molKernel_contDiff ε).continuous.integrable_of_hasCompactSupport
    (molKernel_hasCompactSupport hε)

lemma molKernel_integral {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : E d, molKernel d ε z = 1 := by
  unfold molKernel
  rw [integral_const_mul]
  have hfin : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hchg := Measure.integral_comp_smul (volume : Measure (E d))
    ((stdBump d).normed (volume : Measure (E d))) ε⁻¹
  have hpos : 0 < (ε⁻¹ ^ d)⁻¹ := inv_pos.mpr (pow_pos (inv_pos.mpr hε) d)
  rw [hfin, abs_of_pos hpos, smul_eq_mul, (stdBump d).integral_normed, mul_one] at hchg
  rw [hchg, mul_inv_cancel₀ (pow_ne_zero d (inv_ne_zero hε.ne'))]

lemma molKernel_fderiv_bdd {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E d, ‖fderiv ℝ (molKernel d ε) z‖ ≤ M := by
  have hcont : Continuous (fun z : E d => fderiv ℝ (molKernel d ε) z) :=
    (molKernel_contDiff ε).continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) (ε + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ ε + 1
  · exact (hM z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
  · have hzero : fderiv ℝ (molKernel d ε) z = 0 := by
      have hev : molKernel d ε =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
          (show ε < ‖z‖ by linarith [not_le.mp hz])] with w hw
        exact molKernel_eq_zero_of_le hε hw.le
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    rw [hzero, norm_zero]
    exact le_max_right _ _

noncomputable def molVec {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (f : E d → F) (x : E d) : F :=
  ∫ y : E d, molKernel d ε (x - y) • f y

noncomputable def molReal {d : ℕ} (ε : ℝ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∫ y : E d, molKernel d ε (x - y) * f y

lemma molVec_integrand_integrable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {f : E d → F} (hf : Integrable f) (x : E d) :
    Integrable (fun y : E d => molKernel d ε (x - y) • f y) := by
  obtain ⟨M, _, hM⟩ := molKernel_bdd hε
  refine Integrable.mono' (hf.norm.const_mul M) ?_ ?_
  · exact ((molKernel_contDiff ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM (x - y)) (norm_nonneg _)

lemma molReal_integrand_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E d → ℝ}
    (hf : Integrable f) (x : E d) :
    Integrable (fun y : E d => molKernel d ε (x - y) * f y) :=
  molVec_integrand_integrable hε hf x

lemma molReal_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : E d) : 0 ≤ molReal ε f x :=
  integral_nonneg fun y => mul_nonneg (molKernel_nonneg hε _) (hf y)

lemma molReal_mono {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f g : E d → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hfg : ∀ y, f y ≤ g y) (x : E d) :
    molReal ε f x ≤ molReal ε g x :=
  integral_mono (molReal_integrand_integrable hε hf x)
    (molReal_integrand_integrable hε hg x)
    fun y => mul_le_mul_of_nonneg_left (hfg y) (molKernel_nonneg hε _)

lemma molVec_prod_integrable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {f : E d → F} (hf : Integrable f) :
    Integrable (Function.uncurry fun x y : E d => molKernel d ε (x - y) • f y)
      ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y : E d => molKernel d ε (x - y) • f y)
      ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
    have hk : Continuous (fun p : E d × E d => molKernel d ε (p.1 - p.2)) :=
      (molKernel_contDiff ε).continuous.comp (continuous_fst.sub continuous_snd)
    exact hk.aestronglyMeasurable.smul (hf.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · simpa using ((molKernel_integrable hε).comp_sub_right y).smul_const (f y)
  · have hnorm : (fun y : E d => ∫ x : E d, ‖molKernel d ε (x - y) • f y‖) =
        fun y => ‖f y‖ := by
      ext y
      simp_rw [norm_smul, Real.norm_of_nonneg (molKernel_nonneg hε _), integral_mul_const,
        integral_sub_right_eq_self (molKernel d ε) y, molKernel_integral hε, one_mul]
    simpa only [Function.uncurry, hnorm] using hf.norm

lemma molVec_integrable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {f : E d → F} (hf : Integrable f) :
    Integrable (molVec ε f) :=
  (molVec_prod_integrable hε hf).integral_prod_left

lemma molReal_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E d → ℝ} (hf : Integrable f) :
    Integrable (molReal ε f) :=
  molVec_integrable hε hf

lemma molReal_integral_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E d → ℝ} (hf : Integrable f) :
    ∫ x : E d, molReal ε f x = ∫ y : E d, f y := by
  unfold molReal
  have hp : Integrable (Function.uncurry fun x y : E d => molKernel d ε (x - y) * f y)
      ((volume : Measure (E d)).prod (volume : Measure (E d))) :=
    molVec_prod_integrable hε hf
  rw [integral_integral_swap hp]
  congr 1
  ext y
  simp_rw [integral_mul_const, integral_sub_right_eq_self (molKernel d ε) y,
    molKernel_integral hε, one_mul]

lemma molVec_norm_integral_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {f : E d → F} (hf : Integrable f) :
    ∫ x : E d, ‖molVec ε f x‖ ≤ ∫ y : E d, ‖f y‖ := by
  have h1 : ∀ x : E d, ‖molVec ε f x‖ ≤ molReal ε (fun y => ‖f y‖) x := fun x => by
    calc ‖∫ y : E d, molKernel d ε (x - y) • f y‖
        ≤ ∫ y : E d, ‖molKernel d ε (x - y) • f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y : E d, molKernel d ε (x - y) * ‖f y‖ := by
          congr 1; ext y
          rw [norm_smul, Real.norm_of_nonneg (molKernel_nonneg hε _)]
  calc ∫ x : E d, ‖molVec ε f x‖
      ≤ ∫ x : E d, molReal ε (fun y => ‖f y‖) x :=
        integral_mono (molVec_integrable hε hf).norm (molReal_integrable hε hf.norm) h1
    _ = ∫ y : E d, ‖f y‖ := molReal_integral_eq hε hf.norm

lemma molVec_L1_tendsto {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E d → F} (hf : Integrable f) :
    Tendsto (fun ε : ℝ => ∫ x : E d, ‖molVec ε f x - f x‖) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨g, hg_supp, hg_cont, hfg⟩ :
      ∃ g : E d → F, HasCompactSupport g ∧ Continuous g ∧ ∫ x, ‖f x - g x‖ < η / 3 := by
    rcases hf.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < η / 4 by linarith)
      with ⟨g, hg_supp, hdist, hg_cont, _⟩
    exact ⟨g, hg_supp, hg_cont, lt_of_le_of_lt hdist (by linarith)⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ tsupport g ⊆ closedBall (0 : E d) R := by
    obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E d)
    exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  set volB : ℝ := (volume (closedBall (0 : E d) (R + 1))).toReal
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₀, hδ₀, hucδ⟩ := huc (η / (3 * (volB + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds
    (show (0 : ℝ) < min δ₀ 1 by positivity)] with ε hε_lt hε_pos
  change 0 < ε at hε_pos
  have hε_δ : ε < δ₀ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hsub_int : Integrable (fun y => f y - g y) := hf.sub hg_int
  have hmol_g_sub : ∀ x : E d, ‖molVec ε g x - g x‖ ≤ η / (3 * (volB + 1)) := fun x => by
    have hgx : g x = ∫ y : E d, molKernel d ε (x - y) • g x := by
      rw [integral_smul_const, integral_sub_left_eq_self (molKernel d ε) volume x,
        molKernel_integral hε_pos, one_smul]
    have hrew : molVec ε g x - g x =
        ∫ y : E d, molKernel d ε (x - y) • (g y - g x) := by
      unfold molVec
      have hki : Integrable (fun y : E d => molKernel d ε (x - y)) :=
        (molKernel_integrable hε_pos).comp_sub_left x
      have h1 := integral_sub (molVec_integrand_integrable hε_pos hg_int x)
        (hki.smul_const (g x))
      calc (∫ y : E d, molKernel d ε (x - y) • g y) - g x
          = (∫ y : E d, molKernel d ε (x - y) • g y) -
              (∫ y : E d, molKernel d ε (x - y) • g x) := by rw [← hgx]
        _ = ∫ y : E d, (molKernel d ε (x - y) • g y - molKernel d ε (x - y) • g x) := h1.symm
        _ = ∫ y : E d, molKernel d ε (x - y) • (g y - g x) := by
            congr 1; ext y; rw [smul_sub]
    rw [hrew]
    calc ‖∫ y : E d, molKernel d ε (x - y) • (g y - g x)‖
        ≤ ∫ y : E d, ‖molKernel d ε (x - y) • (g y - g x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E d, molKernel d ε (x - y) * (η / (3 * (volB + 1))) := by
          have hki : Integrable (fun y : E d => molKernel d ε (x - y)) :=
            (molKernel_integrable hε_pos).comp_sub_left x
          have hint_sub : Integrable (fun y : E d => ‖molKernel d ε (x - y) • (g y - g x)‖) :=
            ((molVec_integrand_integrable hε_pos hg_int x).sub (hki.smul_const (g x))).norm.congr
              (Eventually.of_forall fun y => by simp only [Pi.sub_apply, ← smul_sub])
          refine integral_mono hint_sub (hki.mul_const _) fun y => ?_
          rw [norm_smul, Real.norm_of_nonneg (molKernel_nonneg hε_pos _)]
          by_cases hxy : ‖x - y‖ < ε
          · refine mul_le_mul_of_nonneg_left ?_ (molKernel_nonneg hε_pos _)
            have hd : dist y x < δ₀ := by
              rw [dist_comm, dist_eq_norm]; exact hxy.trans hε_δ
            rw [← dist_eq_norm]; exact (hucδ hd).le
          · rw [molKernel_eq_zero_of_le hε_pos (le_of_not_gt hxy), zero_mul, zero_mul]
      _ = η / (3 * (volB + 1)) := by
          rw [integral_mul_const, integral_sub_left_eq_self (molKernel d ε) volume x,
            molKernel_integral hε_pos, one_mul]
  have hmol_g_supp : ∀ x : E d, x ∉ closedBall (0 : E d) (R + 1) →
      molVec ε g x - g x = 0 := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hgx : g x = 0 := by
      by_contra hne
      have := mem_closedBall_zero_iff.mp (hR.2 (subset_tsupport g hne))
      linarith
    have hmx : molVec ε g x = 0 := by
      unfold molVec
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : g y = 0
      · simp [hy]
      · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR.2 (subset_tsupport g hy))
        have hxy : ε ≤ ‖x - y‖ := by
          have := norm_sub_norm_le x y
          linarith
        simp [molKernel_eq_zero_of_le hε_pos hxy]
    simp [hmx, hgx]
  have hmol_g_int_le : ∫ x : E d, ‖molVec ε g x - g x‖ < η / 3 := by
    have h1 : ∫ x : E d, ‖molVec ε g x - g x‖ =
        ∫ x in closedBall (0 : E d) (R + 1), ‖molVec ε g x - g x‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      simp [hmol_g_supp x hx]
    rw [h1]
    have hfin : volume (closedBall (0 : E d) (R + 1)) < ⊤ := measure_closedBall_lt_top
    calc ∫ x in closedBall (0 : E d) (R + 1), ‖molVec ε g x - g x‖
        ≤ ∫ _ in closedBall (0 : E d) (R + 1), η / (3 * (volB + 1)) := by
          refine setIntegral_mono_on
            ((molVec_integrable hε_pos hg_int).sub hg_int).norm.integrableOn
            (integrableOn_const (hs := hfin.ne)) measurableSet_closedBall
            fun x _ => hmol_g_sub x
      _ = volB * (η / (3 * (volB + 1))) := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
      _ < η / 3 := by
          have hv : 0 ≤ volB := ENNReal.toReal_nonneg
          have hlt : volB < volB + 1 := by linarith
          calc volB * (η / (3 * (volB + 1)))
              = (η / 3) * (volB / (volB + 1)) := by field_simp
            _ < (η / 3) * 1 := by
                refine mul_lt_mul_of_pos_left ?_ (by linarith)
                rwa [div_lt_one (by linarith)]
            _ = η / 3 := mul_one _
  have htri : ∀ x : E d, ‖molVec ε f x - f x‖ ≤
      ‖molVec ε (fun y => f y - g y) x‖ + ‖molVec ε g x - g x‖ + ‖f x - g x‖ := fun x => by
    have hlin : molVec ε f x - molVec ε g x = molVec ε (fun y => f y - g y) x := by
      unfold molVec
      rw [← integral_sub (molVec_integrand_integrable hε_pos hf x)
        (molVec_integrand_integrable hε_pos hg_int x)]
      congr 1; ext y; rw [smul_sub]
    have heq : molVec ε f x - f x =
        (molVec ε f x - molVec ε g x) + (molVec ε g x - g x) - (f x - g x) := by abel
    rw [heq, hlin]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hi1 := (molVec_integrable hε_pos hsub_int).norm
  have hi2 := ((molVec_integrable hε_pos hg_int).sub hg_int).norm
  have hi3 := hsub_int.norm
  have htot : ∫ x : E d, ‖molVec ε f x - f x‖ < η := by
    calc ∫ x : E d, ‖molVec ε f x - f x‖
        ≤ ∫ x : E d, (‖molVec ε (fun y => f y - g y) x‖ +
            ‖molVec ε g x - g x‖ + ‖f x - g x‖) :=
          integral_mono ((molVec_integrable hε_pos hf).sub hf).norm ((hi1.add hi2).add hi3) htri
      _ = (∫ x, ‖molVec ε (fun y => f y - g y) x‖) +
            (∫ x, ‖molVec ε g x - g x‖) + (∫ x, ‖f x - g x‖) := by
          have hi1' : Integrable (fun x => ‖molVec ε (fun y => f y - g y) x‖) := hi1
          have hi2' : Integrable (fun x => ‖molVec ε g x - g x‖) := hi2
          have hi3' : Integrable (fun x => ‖f x - g x‖) := hi3
          have hi12' : Integrable (fun x =>
              ‖molVec ε (fun y => f y - g y) x‖ + ‖molVec ε g x - g x‖) := hi1'.add hi2'
          rw [integral_add hi12' hi3', integral_add hi1' hi2']
      _ < η / 3 + η / 3 + η / 3 := by
          have hm := (molVec_norm_integral_le hε_pos hsub_int).trans_lt hfg
          linarith
      _ = η := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact htot

lemma ae_tendsto_of_summable_L1_norm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {fn : ℕ → E d → F} {f : E d → F}
    (hint : ∀ m, Integrable (fun x => fn m x - f x))
    (hbound : ∀ m, ∫ x, ‖fn m x - f x‖ ≤ (1 / 2 : ℝ) ^ m) :
    ∀ᵐ x : E d, Tendsto (fun m => fn m x) atTop (𝓝 (f x)) := by
  have hsum : (∫⁻ x : E d, ∑' m : ℕ, ENNReal.ofReal ‖fn m x - f x‖) < ⊤ := by
    rw [lintegral_tsum fun m => (hint m).norm.aemeasurable.ennreal_ofReal]
    calc ∑' m : ℕ, ∫⁻ x : E d, ENNReal.ofReal ‖fn m x - f x‖
        = ∑' m : ℕ, ENNReal.ofReal (∫ x, ‖fn m x - f x‖) := by
          congr 1; ext m
          exact (ofReal_integral_eq_lintegral_ofReal (hint m).norm
            (Eventually.of_forall fun _ => norm_nonneg _)).symm
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
          ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hbound m)
      _ < ⊤ := by
          have hs : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
          exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ x : E d, (∑' m : ℕ, ENNReal.ofReal ‖fn m x - f x‖) ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum fun m =>
      (hint m).norm.aemeasurable.ennreal_ofReal) hsum.ne).mono fun _ h => h.ne
  filter_upwards [hae] with x hx
  have ht0 : Tendsto (fun m => ENNReal.ofReal ‖fn m x - f x‖) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
  have ht1 : Tendsto (fun m => ‖fn m x - f x‖) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp ht0
    simpa [Function.comp_def, norm_nonneg] using this
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht1

/-- Pointwise Cauchy-Schwarz inequality for mollification:
`‖(r • u) * η_ε‖² ≤ (r * η_ε) * ((r ‖u‖²) * η_ε)`. -/
lemma mol_cauchy_schwarz {d : ℕ} {ε : ℝ} (hε : 0 < ε) {r : E d → ℝ} {u : E d → E d}
    (hr_nn : ∀ y, 0 ≤ r y) (hr_int : Integrable r)
    (hru_int : Integrable (fun y => r y • u y))
    (hru2_int : Integrable (fun y => r y * ‖u y‖ ^ 2)) (x : E d) :
    ‖molVec ε (fun y => r y • u y) x‖ ^ 2 ≤
      molReal ε r x * molReal ε (fun y => r y * ‖u y‖ ^ 2) x := by
  have hrun_int : Integrable (fun y => r y * ‖u y‖) := by
    simpa [norm_smul, Real.norm_of_nonneg (hr_nn _)] using hru_int.norm
  set A : ℝ := molReal ε (fun y => r y * ‖u y‖ ^ 2) x
  set B : ℝ := molReal ε (fun y => r y * ‖u y‖) x
  set C : ℝ := molReal ε r x
  have hA_nn : 0 ≤ A := molReal_nonneg hε (fun y => mul_nonneg (hr_nn y) (sq_nonneg _)) x
  have hB_nn : 0 ≤ B := molReal_nonneg hε (fun y => mul_nonneg (hr_nn y) (norm_nonneg _)) x
  have hnorm_le_B : ‖molVec ε (fun y => r y • u y) x‖ ≤ B := by
    calc ‖∫ y, molKernel d ε (x - y) • (r y • u y)‖
        ≤ ∫ y, ‖molKernel d ε (x - y) • (r y • u y)‖ := norm_integral_le_integral_norm _
      _ = B := by
          unfold B molReal
          congr 1; ext y
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (molKernel_nonneg hε _),
            Real.norm_of_nonneg (hr_nn y)]
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t => by
    have hiA := (molReal_integrand_integrable hε hru2_int x).mul_const (t ^ 2)
    have hiB := (molReal_integrand_integrable hε hrun_int x).mul_const (2 * t)
    have hiC := molReal_integrand_integrable hε hr_int x
    have heq : A * t ^ 2 - 2 * B * t + C =
        ∫ y, molKernel d ε (x - y) * r y * (t * ‖u y‖ - 1) ^ 2 := by
      have h1 : A * t ^ 2 = ∫ y, molKernel d ε (x - y) * (r y * ‖u y‖ ^ 2) * t ^ 2 :=
        (integral_mul_const _ _).symm
      have h2 : 2 * B * t = ∫ y, molKernel d ε (x - y) * (r y * ‖u y‖) * (2 * t) := by
        rw [show 2 * B * t = B * (2 * t) by ring]
        exact (integral_mul_const _ _).symm
      have hiAB : Integrable (fun y =>
          molKernel d ε (x - y) * (r y * ‖u y‖ ^ 2) * t ^ 2 -
            molKernel d ε (x - y) * (r y * ‖u y‖) * (2 * t)) := hiA.sub hiB
      dsimp only [C, molReal]
      rw [h1, h2, ← integral_sub hiA hiB, ← integral_add hiAB hiC]
      congr 1; ext y; ring
    rw [heq]
    exact integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (molKernel_nonneg hε _) (hr_nn y)) (sq_nonneg _)
  have hBC : B ^ 2 ≤ C * A := by
    by_cases hA : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBp : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hBne)
        have := hquad ((C + 1) / (2 * B))
        rw [hA, zero_mul, zero_sub] at this
        have hsimp : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by field_simp
        linarith
      simp [hB0, hA]
    · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
      have := hquad (B / A)
      have hmul : 0 ≤ A * (A * (B / A) ^ 2 - 2 * B * (B / A) + C) :=
        mul_nonneg hAp.le this
      have hsimp : A * (A * (B / A) ^ 2 - 2 * B * (B / A) + C) = C * A - B ^ 2 := by
        field_simp; ring
      linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_B 2).trans hBC

/-- Generalized dominated convergence (Pratt's lemma) via Fatou's lemma. -/
lemma tendsto_integral_of_dominated_seq {d : ℕ} {Fn Gn : ℕ → E d → ℝ} {F G : E d → ℝ}
    (hFn_int : ∀ m, Integrable (Fn m)) (hF_int : Integrable F)
    (hGn_int : ∀ m, Integrable (Gn m)) (hG_int : Integrable G)
    (hdom : ∀ m x, |Fn m x| ≤ Gn m x) (hdomF : ∀ x, |F x| ≤ G x)
    (hFn_ae : ∀ᵐ x : E d, Tendsto (fun m => Fn m x) atTop (𝓝 (F x)))
    (hGn_ae : ∀ᵐ x : E d, Tendsto (fun m => Gn m x) atTop (𝓝 (G x)))
    (hGn_eq : ∀ m, ∫ x, Gn m x = ∫ x, G x) :
    Tendsto (fun m => ∫ x, Fn m x) atTop (𝓝 (∫ x, F x)) := by
  set hm : ℕ → E d → ℝ := fun m x => Gn m x + G x - |Fn m x - F x|
  have hhm_nn : ∀ m x, 0 ≤ hm m x := fun m x => by
    have := (abs_sub (Fn m x) (F x)).trans (add_le_add (hdom m x) (hdomF x))
    dsimp only [hm]; linarith
  have hhm_int : ∀ m, Integrable (hm m) := fun m =>
    ((hGn_int m).add hG_int).sub ((hFn_int m).sub hF_int).abs
  have hG_nn : ∀ x, 0 ≤ G x := fun x => (abs_nonneg _).trans (hdomF x)
  have hfatou := lintegral_liminf_le' (f := fun m x => ENNReal.ofReal (hm m x))
    (u := atTop) fun m => (hhm_int m).aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ x : E d,
      ENNReal.ofReal (2 * G x) ≤ liminf (fun m => ENNReal.ofReal (hm m x)) atTop := by
    filter_upwards [hFn_ae, hGn_ae] with x hFx hGx
    have ht : Tendsto (fun m => ENNReal.ofReal (hm m x)) atTop
        (𝓝 (ENNReal.ofReal (2 * G x))) := by
      have h1 : Tendsto (fun m => hm m x) atTop (𝓝 (G x + G x - |F x - F x|)) :=
        (hGx.add tendsto_const_nhds).sub ((hFx.sub tendsto_const_nhds).abs)
      rw [sub_self, abs_zero, sub_zero, ← two_mul] at h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    rw [ht.liminf_eq]
  have hle1 : ENNReal.ofReal (2 * ∫ x, G x) ≤
      liminf (fun m => ENNReal.ofReal ((2 * ∫ x, G x) - (∫ x, |Fn m x - F x|))) atTop := by
    have hL : ENNReal.ofReal (2 * ∫ x, G x) = ∫⁻ x, ENNReal.ofReal (2 * G x) := by
      rw [← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal (hG_int.const_mul 2)
        (Eventually.of_forall fun x => mul_nonneg (by norm_num) (hG_nn x))
    have hR : ∀ m, (∫⁻ x, ENNReal.ofReal (hm m x)) =
        ENNReal.ofReal ((2 * ∫ x, G x) - (∫ x, |Fn m x - F x|)) := fun m => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hhm_int m)
        (Eventually.of_forall (hhm_nn m))]
      congr 1
      dsimp only [hm]
      have h1 : Integrable (fun x => Gn m x + G x) := (hGn_int m).add hG_int
      have h2 : Integrable (fun x => |Fn m x - F x|) := ((hFn_int m).sub hF_int).abs
      rw [integral_sub h1 h2, integral_add (hGn_int m) hG_int, hGn_eq m, two_mul]
    rw [hL]
    refine (lintegral_mono_ae hlim_ae).trans (hfatou.trans ?_)
    have hcongr : (fun m => ∫⁻ x, ENNReal.ofReal (hm m x)) =
        fun m => ENNReal.ofReal ((2 * ∫ x, G x) - (∫ x, |Fn m x - F x|)) := funext hR
    rw [hcongr]
  have herr_to0 : Tendsto (fun m => ∫ x, |Fn m x - F x|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    by_cases hG0 : ∫ x, G x = 0
    · refine Eventually.of_forall fun m => ?_
      have hle0 : ∫ x, |Fn m x - F x| ≤ 0 := by
        calc ∫ x, |Fn m x - F x|
            ≤ ∫ x, (Gn m x + G x) := integral_mono ((hFn_int m).sub hF_int).abs
              ((hGn_int m).add hG_int) fun x =>
                (abs_sub _ _).trans (add_le_add (hdom m x) (hdomF x))
          _ = (∫ x, Gn m x) + (∫ x, G x) := integral_add (hGn_int m) hG_int
          _ = 0 := by rw [hGn_eq m, hG0, add_zero]
      have heq0 : ∫ x, |Fn m x - F x| = 0 :=
        le_antisymm hle0 (integral_nonneg fun _ => abs_nonneg _)
      simpa [heq0] using hη
    have hGpos : 0 < 2 * ∫ x, G x :=
      mul_pos zero_lt_two (lt_of_le_of_ne (integral_nonneg hG_nn) (Ne.symm hG0))
    by_contra hnot
    rw [not_eventually] at hnot

    have hfreq : ∃ᶠ m in atTop,
        ENNReal.ofReal ((2 * ∫ x, G x) - (∫ x, |Fn m x - F x|)) ≤
          ENNReal.ofReal ((2 * ∫ x, G x) - η) := by
      refine hnot.mono fun m hm => ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ ∫ x, |Fn m x - F x| := integral_nonneg fun _ => abs_nonneg _
      have hge : η ≤ ∫ x, |Fn m x - F x| := by
        rw [not_lt, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm
        exact hm
      linarith
    have hli : liminf (fun m => ENNReal.ofReal ((2 * ∫ x, G x) - (∫ x, |Fn m x - F x|))) atTop ≤
        ENNReal.ofReal ((2 * ∫ x, G x) - η) :=
      liminf_le_of_frequently_le' hfreq
    have hcon := hle1.trans hli
    have hGint_nn : 0 ≤ 2 * ∫ x, G x :=
      mul_nonneg (by norm_num) (integral_nonneg hG_nn)
    by_cases hcase : 0 < (2 * ∫ x, G x) - η
    · have := (ENNReal.ofReal_le_ofReal_iff hcase.le).mp hcon
      linarith
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hcase), nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hcon
      have : 2 * ∫ x, G x ≤ 0 := hcon
      linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [(Metric.tendsto_nhds.mp herr_to0) η hη] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hm
  rw [Real.dist_eq, ← integral_sub (hFn_int m) hF_int]
  exact (abs_integral_le_integral_abs).trans_lt hm

/-- Smoothness and derivative of the mollification of a function with distributional gradient. -/
lemma molReal_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E d → ℝ} (hf : Integrable f) :
    ContDiff ℝ ∞ (molReal ε f) := by
  have heq : molReal ε f = (f ⋆[lsmul ℝ ℝ, (volume : Measure (E d))] molKernel d ε) := by
    ext x
    unfold molReal convolution
    congr 1; ext y
    simp [mul_comm, lsmul_apply]
  rw [heq]
  exact (molKernel_hasCompactSupport hε).contDiff_convolution_right (lsmul ℝ ℝ)
    hf.locallyIntegrable (molKernel_contDiff ε)

lemma molReal_hasFDerivAt_of_weakGrad {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : E d → ℝ} {G : E d → E d} (hf : Integrable f) (hG : Integrable G)
    (hweak : ∀ (φ : E d → ℝ), ContDiff ℝ ∞ φ → IsCompact (tsupport φ) →
      ∀ e : E d, (∫ y, f y * (fderiv ℝ φ y) e) = -(∫ y, φ y * inner ℝ (G y) e))
    (x₀ : E d) :
    HasFDerivAt (molReal ε f) (innerSL ℝ (molVec ε G x₀)) x₀ := by
  obtain ⟨M, hM_nn, hM⟩ := molKernel_fderiv_bdd hε
  set F' : E d → E d → (E d →L[ℝ] ℝ) :=
    fun x y => f y • fderiv ℝ (molKernel d ε) (x - y)
  have hdiff : HasFDerivAt (molReal ε f) (∫ y, F' x₀ y) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := ball x₀ 1) (bound := fun y => M * |f y|)
      (ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        (molReal_integrand_integrable hε hf x).aestronglyMeasurable
    · exact molReal_integrand_integrable hε hf x₀
    · have hc : Continuous (fun y : E d => fderiv ℝ (molKernel d ε) (x₀ - y)) :=
        ((molKernel_contDiff ε).continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id)
      exact hf.aestronglyMeasurable.smul hc.aestronglyMeasurable
    · refine Eventually.of_forall fun y x _ => ?_
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (x - y)) (abs_nonneg _)
    · exact hf.abs.const_mul M
    · refine Eventually.of_forall fun y x _ => ?_
      have hk : HasFDerivAt (fun x' : E d => molKernel d ε (x' - y))
          (fderiv ℝ (molKernel d ε) (x - y)) x := by
        have h1 := ((molKernel_contDiff ε).differentiable (by simp) (x - y)).hasFDerivAt
        have h2 : HasFDerivAt (fun x' : E d => x' - y) (ContinuousLinearMap.id ℝ (E d)) x :=
          (hasFDerivAt_id x).sub_const y
        have h3 := h1.comp x h2
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3
      have hmul : HasFDerivAt (fun x' : E d => molKernel d ε (x' - y) * f y)
          (f y • fderiv ℝ (molKernel d ε) (x - y)) x := by
        simpa [mul_comm] using hk.const_mul (f y)
      exact hmul
  suffices hfun : (∫ y, F' x₀ y) = innerSL ℝ (molVec ε G x₀) by
    rwa [hfun] at hdiff
  ext e
  have hF'_int : Integrable (F' x₀) := by
    have hc : Continuous (fun y : E d => fderiv ℝ (molKernel d ε) (x₀ - y)) :=
      ((molKernel_contDiff ε).continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)
    refine Integrable.mono' (hf.abs.const_mul M)
      (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    dsimp only [F']
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (x₀ - y)) (abs_nonneg _)
  have heval : (∫ y, F' x₀ y) e = ∫ y, f y * (fderiv ℝ (molKernel d ε) (x₀ - y)) e := by
    let evL : (E d →L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toFun := fun L => L e
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const e }
    exact (evL.integral_comp_comm hF'_int).symm
  rw [heval]
  set φ : E d → ℝ := fun y => molKernel d ε (x₀ - y)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (molKernel_contDiff ε).comp (contDiff_const.sub contDiff_id)
  have hφ_supp : IsCompact (tsupport φ) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall x₀ ε) (isClosed_tsupport φ) ?_
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    rw [Function.mem_support] at hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra hnot
    exact hy (molKernel_eq_zero_of_le hε (le_of_not_ge hnot))
  have hφ_fd : ∀ y, (fderiv ℝ φ y) e = -(fderiv ℝ (molKernel d ε) (x₀ - y)) e := fun y => by
    have h1 := ((molKernel_contDiff ε).differentiable (by simp) (x₀ - y)).hasFDerivAt
    have h2 : HasFDerivAt (fun y' : E d => x₀ - y') (-ContinuousLinearMap.id ℝ (E d)) y := by
      have h2' := (hasFDerivAt_const x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      rw [zero_sub] at h2'
      exact h2'
    have h3 : HasFDerivAt φ ((fderiv ℝ (molKernel d ε) (x₀ - y)).comp
        (-ContinuousLinearMap.id ℝ (E d))) y := h1.comp y h2
    rw [h3.fderiv]; simp
  have hrew : (∫ y, f y * (fderiv ℝ (molKernel d ε) (x₀ - y)) e) =
      -(∫ y, f y * (fderiv ℝ φ y) e) := by
    rw [← integral_neg]; congr 1; ext y; rw [hφ_fd y]; ring
  rw [hrew, hweak φ hφ_cd hφ_supp e, neg_neg]
  let hinnerL : E d →L[ℝ] ℝ := innerSL ℝ e
  have hcomm := hinnerL.integral_comp_comm (molVec_integrand_integrable hε hG x₀)
  calc (∫ y, φ y * inner ℝ (G y) e)
      = ∫ y, hinnerL (molKernel d ε (x₀ - y) • G y) := by
        congr 1; ext y
        simp [hinnerL, φ, real_inner_comm]
    _ = hinnerL (molVec ε G x₀) := hcomm
    _ = (innerSL ℝ (molVec ε G x₀)) e := by
        simp [hinnerL, real_inner_comm]

/-- Smooth convolution of any `C^∞` scalar function `ψ` with `molKernel d ε`, and its `fderiv`. -/
lemma smooth_conv_contDiff_and_fderiv {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ Ψ : E d → ℝ, ContDiff ℝ ∞ Ψ ∧
      ∀ y u : E d, (fderiv ℝ Ψ y) u = ∫ x : E d, molKernel d ε (x - y) * (fderiv ℝ ψ x) u := by
  set Ψ : E d → ℝ := fun y => ∫ z : E d, molKernel d ε z * ψ (y + z)
  have hΨ_eq : Ψ = (molKernel d ε ⋆[lsmul ℝ ℝ, (volume : Measure (E d))] ψ) := by
    ext y
    unfold Ψ convolution
    have h2 : ∫ z : E d, molKernel d ε z * ψ (y + z) =
        ∫ z : E d, molKernel d ε (-z) * ψ (y + -z) :=
      (integral_neg_eq_self (fun z : E d => molKernel d ε z * ψ (y + z)) volume).symm
    rw [h2]
    congr 1; ext z
    simp [molKernel_neg, lsmul_apply, sub_eq_add_neg]
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    rw [hΨ_eq]
    exact (molKernel_hasCompactSupport hε).contDiff_convolution_left (lsmul ℝ ℝ)
      (molKernel_contDiff ε) hψ.continuous.locallyIntegrable
  refine ⟨Ψ, hΨ_cd, fun y₀ u => ?_⟩
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall y₀ (ε + 2)).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  set K' : ℝ := max K 0
  have hdiff : HasFDerivAt Ψ
      (∫ z : E d, molKernel d ε z • fderiv ℝ ψ (y₀ + z)) y₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (μ := (volume : Measure (E d)))
      (F := fun y z => molKernel d ε z * ψ (y + z))
      (F' := fun y z => molKernel d ε z • fderiv ℝ ψ (y + z))
      (s := ball y₀ 1) (bound := fun z => K' * molKernel d ε z)
      (ball_mem_nhds y₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y =>
        ((molKernel_contDiff ε).continuous.mul
          (hψ.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · exact ((molKernel_contDiff ε).continuous.mul
        (hψ.continuous.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
          ((molKernel_hasCompactSupport hε).mul_right)
    · exact ((molKernel_contDiff ε).continuous.smul
        (hfd_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun z y hy => ?_
      rw [norm_smul, Real.norm_of_nonneg (molKernel_nonneg hε z), mul_comm]
      by_cases hz : ‖z‖ ≤ ε
      · refine mul_le_mul_of_nonneg_right ?_ (molKernel_nonneg hε z)
        have hmem : y + z ∈ closedBall y₀ (ε + 2) := by
          rw [mem_closedBall, dist_eq_norm]
          have hy1 : ‖y - y₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hy
          have : ‖y + z - y₀‖ ≤ ‖y - y₀‖ + ‖z‖ := by
            rw [show y + z - y₀ = (y - y₀) + z by abel]; exact norm_add_le _ _
          linarith
        exact (hK _ hmem).trans (le_max_left _ _)
      · rw [molKernel_eq_zero_of_le hε (le_of_not_ge hz), mul_zero, mul_zero]
    · exact (molKernel_integrable hε).const_mul K'
    · refine Eventually.of_forall fun z y _ => ?_
      have h2 : HasFDerivAt (fun y' : E d => y' + z) (ContinuousLinearMap.id ℝ (E d)) y :=
        (hasFDerivAt_id y).add_const z
      have h1 : HasFDerivAt (fun y' : E d => ψ (y' + z)) (fderiv ℝ ψ (y + z)) y := by
        have hc := (hψ.differentiable (by simp) (y + z)).hasFDerivAt.comp y h2
        rwa [ContinuousLinearMap.comp_id] at hc
      exact h1.const_mul (molKernel d ε z)
  rw [hdiff.fderiv]
  have hint : Integrable (fun z : E d => molKernel d ε z • fderiv ℝ ψ (y₀ + z)) :=
    ((molKernel_contDiff ε).continuous.smul
      (hfd_cont.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        ((molKernel_hasCompactSupport hε).smul_right)
  let evU : (E d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun L => L u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const u }
  have hevU : (∫ z : E d, molKernel d ε z • fderiv ℝ ψ (y₀ + z)) u =
      ∫ z : E d, molKernel d ε z * (fderiv ℝ ψ (y₀ + z)) u := by
    simpa [evU] using (evU.integral_comp_comm hint).symm
  rw [hevU]
  have hsh := integral_sub_right_eq_self
    (fun z : E d => molKernel d ε z * (fderiv ℝ ψ (y₀ + z)) u) y₀ (μ := (volume : Measure (E d)))
  rw [← hsh]
  congr 1; ext x
  simp

end Mollifier

/-! ## Section 2: Smooth boundary geometry, measure-zero frontier, and global reflection -/

section BoundaryReflection

open scoped Classical

/-- The frontier of a smooth bounded domain has Lebesgue measure zero. -/
lemma nontrivial_space {d : ℕ} (hd : 0 < d) : Nontrivial (E d) := by
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h => ?_⟩
  have := congr_arg (fun v : E d => v.ofLp ⟨0, hd⟩) h
  simp at this

/-- Smoothness of `ContinuousLinearMap.det` on `E d →L[ℝ] E d` via Leibniz expansion. -/
lemma contDiff_clm_entry (d : ℕ) (i j : Fin d) :
    ContDiff ℝ ∞ (fun L : E d →L[ℝ] E d =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap i j) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let projL : (E d →L[ℝ] E d) →ₗ[ℝ] ℝ :=
    { toFun := fun L => LinearMap.toMatrix b b L.toLinearMap i j
      map_add' := fun L1 L2 => by simp
      map_smul' := fun c L => by simp }
  exact projL.toContinuousLinearMap.contDiff

lemma contDiff_finset_prod {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → F → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : F => (1 : ℝ)))
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiff_clm_det (d : ℕ) :
    ContDiff ℝ ∞ (fun L : E d →L[ℝ] E d => L.det) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hdet : (fun L : E d →L[ℝ] E d => L.det) =
      fun L => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin d, LinearMap.toMatrix b b L.toLinearMap (σ i) i := by
    ext L
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_finset_prod Finset.univ _ fun i _ => contDiff_clm_entry d (σ i) i)

/-- Smoothness of `Ring.inverse` on `E d →L[ℝ] E d` at invertible maps via Cramer's adjugate. -/
lemma fin_double_sum_ite {d : ℕ} (M : Fin d → Fin d → ℝ) (p q : Fin d) :
    (∑ i : Fin d, ∑ j : Fin d, if i = p ∧ j = q then M i j else 0) = M p q := by
  rw [Finset.sum_eq_single p
    (fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.1)
    (fun hp => (hp (Finset.mem_univ p)).elim)]
  rw [Finset.sum_eq_single q
    (fun j _ hj => if_neg fun h => hj h.2)
    (fun hq => (hq (Finset.mem_univ q)).elim), if_pos ⟨rfl, rfl⟩]

lemma contDiffAt_clm_ringInverse {d : ℕ} {L₀ : E d →L[ℝ] E d} (hL₀ : IsUnit L₀) :
    ContDiffAt ℝ ∞ (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d)) L₀ := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let toM : (E d →L[ℝ] E d) → Matrix (Fin d) (Fin d) ℝ :=
    fun L => LinearMap.toMatrix b b L.toLinearMap
  let ofM : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (E d →L[ℝ] E d) :=
    (LinearMap.toContinuousLinearMap : (E d →ₗ[ℝ] E d) ≃ₗ[ℝ] (E d →L[ℝ] E d)).toLinearMap.comp
      (Matrix.toLin b b).toLinearMap
  let Eij : Fin d → Fin d → (E d →L[ℝ] E d) := fun i j => ofM (Matrix.single i j 1)
  let cramerInv : (E d →L[ℝ] E d) → (E d →L[ℝ] E d) :=
    fun L => (L.det)⁻¹ • ofM (toM L).adjugate
  have hdet_ne : L₀.det ≠ 0 := by
    rcases hL₀ with ⟨u, rfl⟩
    intro h0
    have h1 : LinearMap.det (u.val.toLinearMap.comp u.inv.toLinearMap) =
        LinearMap.det (LinearMap.id : E d →ₗ[ℝ] E d) :=
      congr_arg ContinuousLinearMap.det u.val_inv
    rw [LinearMap.det_comp, LinearMap.det_id,
      show LinearMap.det u.val.toLinearMap = 0 from h0, zero_mul] at h1
    exact zero_ne_one h1
  have hadj_entry : ∀ i j : Fin d,
      ContDiff ℝ ∞ (fun L : E d →L[ℝ] E d => (toM L).adjugate i j) := by
    intro i j
    have heq : (fun L : E d →L[ℝ] E d => (toM L).adjugate i j) =
        fun L => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin d, (toM L).updateRow j (Pi.single i 1) (σ k) k := by
      ext L
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_finset_prod Finset.univ _ fun k _ => ?_)
    by_cases hkj : σ k = j
    · simp only [Matrix.updateRow_apply, hkj, if_true]; exact contDiff_const
    · simp only [Matrix.updateRow_apply, hkj, if_false]; exact contDiff_clm_entry d (σ k) k
  have hadj_ofM_cd : ContDiff ℝ ∞ (fun L : E d →L[ℝ] E d => ofM (toM L).adjugate) := by
    have hexp : (fun L : E d →L[ℝ] E d => ofM (toM L).adjugate) =
        fun L => ∑ i : Fin d, ∑ j : Fin d, ((toM L).adjugate i j) • Eij i j := by
      funext L
      have hm : (toM L).adjugate =
          ∑ i : Fin d, ∑ j : Fin d, ((toM L).adjugate i j) • Matrix.single i j (1 : ℝ) := by
        refine Matrix.ext fun p q => ?_
        have hsum : (∑ i : Fin d, ∑ j : Fin d,
            ((toM L).adjugate i j) • Matrix.single i j (1 : ℝ)) p q =
            ∑ i : Fin d, ∑ j : Fin d,
              if i = p ∧ j = q then (toM L).adjugate i j else 0 := by
          rw [Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.single, smul_eq_mul]
        exact (hsum.trans (fin_double_sum_ite (fun i j => (toM L).adjugate i j) p q)).symm
      conv_lhs => rw [hm]
      simp only [map_sum, map_smul, Eij]
    rw [hexp]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (hadj_entry i j).smul contDiff_const
  have hcramer_ca : ContDiffAt ℝ ∞ cramerInv L₀ :=
    (ContDiffAt.inv (contDiff_clm_det d).contDiffAt hdet_ne).smul hadj_ofM_cd.contDiffAt
  have hev : (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d)) =ᶠ[𝓝 L₀] cramerInv := by
    filter_upwards [((contDiff_clm_det d).continuous.continuousAt).eventually
      (isOpen_ne.mem_nhds hdet_ne)] with L hL
    have hLdet : (toM L).det = L.det := LinearMap.det_toMatrix b L.toLinearMap
    have hmul_r : L.comp (cramerInv L) = ContinuousLinearMap.id ℝ (E d) := by
      apply ContinuousLinearMap.coe_injective
      apply (LinearMap.toMatrix b b).injective
      rw [show (LinearMap.toMatrix b b) (ContinuousLinearMap.id ℝ (E d)).toLinearMap = 1 from
        LinearMap.toMatrix_id b]
      change LinearMap.toMatrix b b (L.toLinearMap.comp (cramerInv L).toLinearMap) = 1
      rw [LinearMap.toMatrix_comp b b b]
      have hcm : LinearMap.toMatrix b b (cramerInv L).toLinearMap =
          (L.det)⁻¹ • (toM L).adjugate := by
        simp [cramerInv, ofM]
      rw [hcm, Matrix.mul_smul, Matrix.mul_adjugate, hLdet, smul_smul, inv_mul_cancel₀ hL,
        one_smul]
    have hmul_l : (cramerInv L).comp L = ContinuousLinearMap.id ℝ (E d) := by
      apply ContinuousLinearMap.coe_injective
      apply (LinearMap.toMatrix b b).injective
      rw [show (LinearMap.toMatrix b b) (ContinuousLinearMap.id ℝ (E d)).toLinearMap = 1 from
        LinearMap.toMatrix_id b]
      change LinearMap.toMatrix b b ((cramerInv L).toLinearMap.comp L.toLinearMap) = 1
      rw [LinearMap.toMatrix_comp b b b]
      have hcm : LinearMap.toMatrix b b (cramerInv L).toLinearMap =
          (L.det)⁻¹ • (toM L).adjugate := by
        simp [cramerInv, ofM]
      rw [hcm, Matrix.smul_mul, Matrix.adjugate_mul, hLdet, smul_smul, inv_mul_cancel₀ hL,
        one_smul]
    let uL : (E d →L[ℝ] E d)ˣ := ⟨L, cramerInv L, hmul_r, hmul_l⟩
    change Ring.inverse (uL : E d →L[ℝ] E d) = cramerInv L
    rw [Ring.inverse_unit]
    rfl
  exact hcramer_ca.congr_of_eventuallyEq hev

/-- Helper: `ContDiffAt` local inverse satisfies right inverse eventually and open image. -/
lemma contDiffAt_eventually_right_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : F → F} {f' : F ≃L[ℝ] F} {a : F}
    (hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f a) (hf' : HasFDerivAt f (f' : F →L[ℝ] F) a) :
    (∀ᶠ y in 𝓝 (f a), f (hf.localInverse hf' (by simp) y) = y) ∧
    (∀ s ∈ 𝓝 a, f '' s ∈ 𝓝 (f a)) := by
  have hne : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hf' hne
  have ha : a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' hne
  have hfa : f a ∈ e.target := e.map_source ha
  refine ⟨?_, fun s hs => ?_⟩
  · filter_upwards [e.open_target.mem_nhds hfa] with y hy
    exact e.right_inv hy
  · exact e.image_mem_nhds ha hs

lemma zero_eq_mem_frontier_of_grad_pos {d : ℕ} {Ω : Set (E d)} {r : E d → ℝ}
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0}) {y : E d}
    (hry : r y = 0) (hg_pos : 0 < ‖gradient r y‖) :
    y ∈ frontier Ω := by
  have hΩ_open : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  have hnotΩ : y ∉ Ω := by rw [hΩ]; change ¬ r y < 0; rw [hry]; exact lt_irrefl 0
  have hin_cl : y ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set g := gradient r y
    have hbound := (hr.differentiable (by simp) y).hasFDerivAt.isLittleO.bound (half_pos hg_pos)
    rw [Metric.eventually_nhds_iff] at hbound
    obtain ⟨η, hη, hηb⟩ := hbound
    set D : ℝ := 2 * (‖g‖ + 1)
    have hD_pos : 0 < D := by positivity
    set s : ℝ := min (η / D) (ε / D)
    have hs_pos : 0 < s := by positivity
    have hsg_le_η : s * ‖g‖ < η := by
      have h1 : s * ‖g‖ ≤ (η / D) * (‖g‖ + 1) :=
        mul_le_mul (min_le_left _ _) (by linarith) hg_pos.le (by positivity)
      have h2 : (η / D) * (‖g‖ + 1) = η / 2 := by
        dsimp only [D]; have : ‖g‖ + 1 ≠ 0 := by linarith
        field_simp
      linarith
    have hsg_le_ε : s * ‖g‖ < ε := by
      have h1 : s * ‖g‖ ≤ (ε / D) * (‖g‖ + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) hg_pos.le (by positivity)
      have h2 : (ε / D) * (‖g‖ + 1) = ε / 2 := by
        dsimp only [D]; have : ‖g‖ + 1 ≠ 0 := by linarith
        field_simp
      linarith
    have hdist_eq : dist (y - s • g) y = s * ‖g‖ := by
      rw [dist_eq_norm, show y - s • g - y = -(s • g) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hrs : r (y - s • g) < 0 := by
      have hb := hηb (show dist (y - s • g) y < η by rwa [hdist_eq])
      have hL : (fderiv ℝ r y) (y - s • g - y) = -(s * ‖g‖ ^ 2) := by
        rw [show y - s • g - y = -(s • g) by abel, map_neg, map_smul, smul_eq_mul,
          ← inner_gradient_left, show inner ℝ (gradient r y) g = ‖g‖ ^ 2 from
            real_inner_self_eq_norm_sq g]
      have hn : ‖y - s • g - y‖ = s * ‖g‖ := by rw [← dist_eq_norm, hdist_eq]
      rw [hry, sub_zero, hL, sub_neg_eq_add, hn, Real.norm_eq_abs] at hb
      have hb2 := (abs_le.mp hb).2
      have hpos2 : 0 < s * ‖g‖ := mul_pos hs_pos hg_pos
      nlinarith
    exact ⟨y - s • g, by rw [hΩ]; exact hrs, by rwa [dist_comm, hdist_eq]⟩
  rw [hΩ_open.frontier_eq]
  exact ⟨hin_cl, hnotΩ⟩

lemma volume_frontier_eq_zero {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0})
    (hfr : ∀ x ∈ frontier Ω, fderiv ℝ r x ≠ 0) :
    volume (frontier Ω) = 0 := by
  have := nontrivial_space hd
  have hden := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (E d)) (frontier Ω)
  have hΩ_open : IsOpen Ω := by
    rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  have hfr_disj : Disjoint Ω (frontier Ω) := by
    rw [hΩ_open.frontier_eq]
    exact disjoint_sdiff_self_right
  have hnot : ∀ x ∈ frontier Ω,
      ¬ Tendsto (fun ρ : ℝ => volume (frontier Ω ∩ closedBall x ρ) / volume (closedBall x ρ))
        (𝓝[>] 0) (𝓝 1) := by
    intro x hx htend
    have hrx : r x = 0 := by
      have h1 : r x ≤ 0 := by
        have hxcl : x ∈ closure Ω := hx.1
        have hcl : closure Ω ⊆ {z | r z ≤ 0} :=
          closure_minimal (fun z hz => by rw [hΩ] at hz; exact le_of_lt (show r z < 0 from hz))
            (isClosed_le hr.continuous continuous_const)
        exact hcl hxcl
      have h2 : 0 ≤ r x := by
        have hxni : x ∉ Ω := by rw [← hΩ_open.interior_eq]; exact hx.2
        rw [hΩ] at hxni; exact le_of_not_gt hxni
      exact le_antisymm h1 h2
    set L : E d →L[ℝ] ℝ := fderiv ℝ r x
    set g : E d := gradient r x
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hfr x hx
      ext v
      rw [← inner_gradient_left]
      change inner ℝ g v = 0
      rw [hg0, inner_zero_left]
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    set u : E d := -(‖g‖⁻¹) • g
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hg_pos.ne']
    have hdiff : HasFDerivAt r L x := (hr.differentiable (by simp) x).hasFDerivAt
    have hsmall : ∀ᶠ z in 𝓝 x, |r z - r x - L (z - x)| ≤ (‖g‖ / 8) * ‖z - x‖ := by
      have := hdiff.isLittleO.bound (show (0 : ℝ) < ‖g‖ / 8 by positivity)
      filter_upwards [this] with z hz
      simpa [Real.norm_eq_abs] using hz
    rw [Metric.eventually_nhds_iff] at hsmall
    obtain ⟨δ, hδ, hsmallδ⟩ := hsmall
    have hsub_ball : ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        ball (x + (ρ / 2) • u) (ρ / 4) ⊆ closedBall x ρ ∩ Ω := by
      intro ρ hρ hρδ z hz
      have hzw : ‖z - (x + (ρ / 2) • u)‖ < ρ / 4 := by rwa [mem_ball, dist_eq_norm] at hz
      set w : E d := z - (x + (ρ / 2) • u)
      have hzx_eq : z - x = (ρ / 2) • u + w := by dsimp only [w]; abel
      have hzx_norm : ‖z - x‖ < ρ := by
        rw [hzx_eq]
        calc ‖(ρ / 2) • u + w‖ ≤ ‖(ρ / 2) • u‖ + ‖w‖ := norm_add_le _ _
          _ = ρ / 2 + ‖w‖ := by
              rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
          _ < ρ / 2 + ρ / 4 := by linarith
          _ < ρ := by linarith
      refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hzx_norm.le, ?_⟩
      rw [hΩ]; change r z < 0
      have hrem := hsmallδ (show dist z x < δ by rw [dist_eq_norm]; exact hzx_norm.trans hρδ)
      have hLu : L u = -‖g‖ := by
        rw [← inner_gradient_left]
        change inner ℝ g (-(‖g‖⁻¹) • g) = -‖g‖
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      have hLw : |L w| ≤ ‖g‖ * (ρ / 4) := by
        rw [← inner_gradient_left]
        exact (abs_real_inner_le_norm g w).trans
          (mul_le_mul_of_nonneg_left hzw.le hg_pos.le)
      have hLzx : L (z - x) ≤ -(ρ / 4) * ‖g‖ := by
        rw [hzx_eq, map_add, map_smul, hLu, smul_eq_mul]
        have := (abs_le.mp hLw).2
        nlinarith
      have hrb := (abs_le.mp hrem).2
      rw [hrx, sub_zero] at hrb
      have h1 : (‖g‖ / 8) * ‖z - x‖ ≤ (‖g‖ / 8) * ρ :=
        mul_le_mul_of_nonneg_left hzx_norm.le (by positivity)
      nlinarith
    set q : ENNReal := ENNReal.ofReal (1 - (1 / 5 : ℝ) ^ d)
    have hq_lt : q < 1 := by
      have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ d := by positivity
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
    have hle_q : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        volume (frontier Ω ∩ closedBall x ρ) / volume (closedBall x ρ) ≤ q := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds hδ] with ρ hρδ hρ
      change 0 < ρ at hρ
      set B : Set (E d) := closedBall x ρ
      set S : Set (E d) := closedBall (x + (ρ / 2) • u) (ρ / 5)
      have hSsub : S ⊆ ball (x + (ρ / 2) • u) (ρ / 4) :=
        closedBall_subset_ball (by linarith)
      have hSB : S ⊆ B := fun z hz => (hsub_ball ρ hρ hρδ (hSsub hz)).1
      have hSdisj : Disjoint (frontier Ω ∩ B) S :=
        disjoint_left.mpr fun z hz1 hz2 =>
          disjoint_left.mp hfr_disj (hsub_ball ρ hρ hρδ (hSsub hz2)).2 hz1.1
      have hadd : volume (frontier Ω ∩ B) + volume S ≤ volume B := by
        rw [← measure_union hSdisj measurableSet_closedBall]
        exact measure_mono (union_subset inter_subset_right hSB)
      have hfinrank : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
      have hvB_pos : 0 < volume B :=
        (measure_ball_pos volume x hρ).trans_le (measure_mono ball_subset_closedBall)
      have hvB_lt : volume B < ⊤ := measure_closedBall_lt_top
      have hvS : volume S = ENNReal.ofReal ((1 / 5 : ℝ) ^ d) * volume B := by
        have hSc := Measure.addHaar_closedBall (volume : Measure (E d))
          (x + (ρ / 2) • u) (r := ρ / 5) (by positivity)
        have hB1 := Measure.addHaar_closedBall (volume : Measure (E d)) x (r := ρ) hρ.le
        rw [hfinrank] at hSc hB1
        change volume (closedBall (x + (ρ / 2) • u) (ρ / 5)) =
          ENNReal.ofReal ((1 / 5 : ℝ) ^ d) * volume (closedBall x ρ)
        rw [hSc, hB1, show ρ / 5 = (1 / 5 : ℝ) * ρ by ring, mul_pow,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
      have hfr_le : volume (frontier Ω ∩ B) ≤ q * volume B := by
        have h1 : (1 - (1 / 5 : ℝ) ^ d) + (1 / 5 : ℝ) ^ d = 1 := sub_add_cancel _ _
        have hnn : 0 ≤ 1 - (1 / 5 : ℝ) ^ d := by
          have : (1 / 5 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hsplit : volume B = q * volume B + volume S := by
          rw [hvS, ← add_mul, ← ENNReal.ofReal_add hnn (by positivity), h1,
            ENNReal.ofReal_one, one_mul]
        rw [hsplit] at hadd
        have hvS_ne : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hSB) hvB_lt).ne
        exact (ENNReal.add_le_add_iff_right hvS_ne).mp hadd
      exact ENNReal.div_le_of_le_mul hfr_le
    have h1_le_q : (1 : ENNReal) ≤ q := le_of_tendsto htend hle_q
    exact not_lt_of_ge h1_le_q hq_lt
  have hzero_restr : (volume.restrict (frontier Ω)) Set.univ = 0 := by
    have hfalse : ∀ᵐ _ ∂volume.restrict (frontier Ω), False := by
      filter_upwards [hden, ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2
      exact hnot x hx2 hx1
    simpa using ae_iff.mp hfalse
  simpa [Measure.restrict_apply_univ] using hzero_restr

/-- Structure bundling the global smooth boundary reflection diffeomorphism across `frontier Ω`. -/
structure CollarReflection (d : ℕ) (Ω : Set (E d)) (r : E d → ℝ) where
  U : Set (E d)
  Vminus : Set (E d)
  Vplus : Set (E d)
  τ : ℝ
  c₀ : ℝ
  ψ : E d → E d
  A : E d → (E d →L[ℝ] E d)
  hU_open : IsOpen U
  hU_bdd : Bornology.IsBounded U
  hfr_sub_U : frontier Ω ⊆ U
  hτ_pos : 0 < τ
  hc₀_pos : 0 < c₀
  hgrad_lb : ∀ y ∈ U, c₀ ≤ ‖gradient r y‖
  hfr_eq : ∀ y ∈ U, r y = 0 ↔ y ∈ frontier Ω
  hVm_def : Vminus = {y ∈ Ω | -τ < r y}
  hVm_open : IsOpen Vminus
  hclVm_sub_U : closure Vminus ⊆ U
  hVp_eq : Vplus = ψ '' Vminus
  hVp_open : IsOpen Vplus
  hVp_disj : Disjoint (closure Ω) Vplus
  hψ_cd : ContDiffOn ℝ ∞ ψ U
  hψ_inj : InjOn ψ U
  hψ_r : ∀ y ∈ U, r (ψ y) = -r y
  hψ_fr : ∀ p ∈ frontier Ω, ψ p = p
  hA_cd : ContDiffOn ℝ ∞ A U
  hA_left : ∀ y ∈ U, (A y).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (E d)
  hA_right : ∀ y ∈ U, (fderiv ℝ ψ y).comp (A y) = ContinuousLinearMap.id ℝ (E d)
  hdet_ne : ∀ y ∈ U, (fderiv ℝ ψ y).det ≠ 0
  hdet_fr : ∀ p ∈ frontier Ω, |(fderiv ℝ ψ p).det| = 1
  hA_normal_fr : ∀ p ∈ frontier Ω, ∀ e : E d,
    inner ℝ (A p e) (gradient r p) = -inner ℝ e (gradient r p)
  hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Vminus,
    ‖fderiv ℝ ψ y‖ ≤ M ∧ ‖A y‖ ≤ M ∧ |(fderiv ℝ ψ y).det| ≤ M ∧
      |(fderiv ℝ ψ y).det|⁻¹ ≤ M ∧ ‖gradient r (ψ y)‖ ≤ M

lemma exists_collarMap {d : ℕ} {K : Set (E d)} {r : E d → ℝ} {c₀ δ₀ : ℝ}
    (hr : ContDiff ℝ ∞ r) (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hr_zero_K : ∀ p ∈ K, r p = 0) (hgrad_cd : ContDiff ℝ ∞ (gradient r))
    (hgrad_pos_K : ∀ p ∈ K, 0 < ‖gradient r p‖) (hc₀_pos : 0 < c₀)
    (hth_cpt : ∀ R : ℝ, 0 < R → IsCompact {y : E d | infDist y K ≤ R})
    (hδ₀_pos : 0 < δ₀) (hgrad_δ₀ : ∀ y : E d, infDist y K ≤ δ₀ → c₀ ≤ ‖gradient r y‖) :
    ∃ (δ₁ : ℝ) (ψ : E d → E d),
      0 < δ₁ ∧ δ₁ ≤ δ₀ / 2 ∧
      ContDiffOn ℝ ∞ ψ {y : E d | infDist y K < δ₁} ∧
      (∀ y, infDist y K < δ₁ → r (ψ y) = -r y) ∧
      (∀ p ∈ K, ψ p = p) ∧
      (∀ p ∈ K, (fderiv ℝ ψ p).comp (fderiv ℝ ψ p) = ContinuousLinearMap.id ℝ (E d)) ∧
      (∀ p ∈ K, |(fderiv ℝ ψ p).det| = 1) ∧
      (∀ p ∈ K, ∀ u : E d,
        (fderiv ℝ ψ p) u =
          u - (2 * inner ℝ (gradient r p) u / ‖gradient r p‖ ^ 2) • gradient r p) := by
  -- Bound ‖gradient r‖ on {infDist ≤ δ₀} and choose η₀ for strict monotonicity in t
  obtain ⟨Mg, hMg⟩ := (hth_cpt δ₀ hδ₀_pos).exists_bound_of_continuousOn
    hgrad_cd.continuous.continuousOn
  set Mg' : ℝ := max Mg 1
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have huc_g := (hth_cpt δ₀ hδ₀_pos).uniformContinuousOn_of_continuous
    hgrad_cd.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_g
  obtain ⟨δg, hδg_pos, huc_gδ⟩ := huc_g (c₀ ^ 2 / (2 * Mg')) (by positivity)
  set η₀ : ℝ := min (δ₀ / (4 * Mg')) (δg / (2 * Mg'))
  have hη₀_pos : 0 < η₀ := by positivity
  -- Choose δ₁ ≤ δ₀ / 2 so |r y| ≤ c₀² η₀ / 8 on {infDist y K < δ₁}
  have huc_r := (hth_cpt δ₀ hδ₀_pos).uniformContinuousOn_of_continuous
    hr.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_r
  obtain ⟨δr, hδr_pos, huc_rδ⟩ := huc_r (c₀ ^ 2 * η₀ / 8) (by positivity)
  set δ₁ : ℝ := min (δ₀ / 2) δr
  have hδ₁_pos : 0 < δ₁ := by positivity
  set U₁ : Set (E d) := {y : E d | infDist y K < δ₁}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_infDist_pt K) continuous_const
  have hK_sub_U₁ : K ⊆ U₁ := fun p hp => by
    change infDist p K < δ₁; rw [infDist_zero_of_mem hp]; exact hδ₁_pos
  set F : E d → ℝ → ℝ := fun y t => r (y + t • gradient r y) + r y
  have hF_deriv : ∀ y t, HasDerivAt (F y)
      (inner ℝ (gradient r (y + t • gradient r y)) (gradient r y)) t := fun y t => by
    have h1 : HasDerivAt (fun s : ℝ => y + s • gradient r y) (gradient r y) t := by
      simpa using (hasDerivAt_id t).smul_const (gradient r y) |>.const_add y
    have h2 := (hr.differentiable (by simp) (y + t • gradient r y)).hasFDerivAt.comp_hasDerivAt
      t h1
    have h3 := h2.add_const (r y)
    rwa [← inner_gradient_left] at h3
  have hF_deriv_lb : ∀ y ∈ U₁, ∀ t ∈ Icc (-η₀) η₀,
      c₀ ^ 2 / 2 ≤ inner ℝ (gradient r (y + t • gradient r y)) (gradient r y) := by
    intro y hy t ht
    have hyδ₀ : infDist y K ≤ δ₀ :=
      le_of_lt (lt_of_lt_of_le hy ((min_le_left _ _).trans (half_le_self hδ₀_pos.le)))
    have hgy_le : ‖gradient r y‖ ≤ Mg' := (hMg y hyδ₀).trans (le_max_left _ _)
    have hgy_lb : c₀ ≤ ‖gradient r y‖ := hgrad_δ₀ y hyδ₀
    have ht_abs : |t| ≤ η₀ := abs_le.mpr ht
    have hstep : ‖t • gradient r y‖ ≤ η₀ * Mg' := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht_abs hgy_le (norm_nonneg _) hη₀_pos.le
    have hyt_δ₀ : infDist (y + t • gradient r y) K ≤ δ₀ := by
      have h1 : infDist (y + t • gradient r y) K ≤ infDist y K + dist (y + t • gradient r y) y :=
        infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left] at h1
      have h2 : infDist y K < δ₀ / 2 := lt_of_lt_of_le hy (min_le_left _ _)
      have h3 : η₀ * Mg' ≤ δ₀ / 4 := by
        have : η₀ ≤ δ₀ / (4 * Mg') := min_le_left _ _
        calc η₀ * Mg' ≤ (δ₀ / (4 * Mg')) * Mg' := mul_le_mul_of_nonneg_right this hMg'_pos.le
          _ = δ₀ / 4 := by field_simp
      linarith
    have hstep_δg : dist (y + t • gradient r y) y < δg := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have h3 : η₀ * Mg' ≤ δg / 2 := by
        have : η₀ ≤ δg / (2 * Mg') := min_le_right _ _
        calc η₀ * Mg' ≤ (δg / (2 * Mg')) * Mg' := mul_le_mul_of_nonneg_right this hMg'_pos.le
          _ = δg / 2 := by field_simp
      linarith
    have hdiff_g : ‖gradient r (y + t • gradient r y) - gradient r y‖ < c₀ ^ 2 / (2 * Mg') := by
      simpa [dist_eq_norm] using huc_gδ _ hyt_δ₀ y hyδ₀ hstep_δg
    have hdecomp : inner ℝ (gradient r (y + t • gradient r y)) (gradient r y) =
        ‖gradient r y‖ ^ 2 +
          inner ℝ (gradient r (y + t • gradient r y) - gradient r y) (gradient r y) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have herr : |inner ℝ (gradient r (y + t • gradient r y) - gradient r y) (gradient r y)| ≤
        c₀ ^ 2 / 2 := by
      calc |inner ℝ (gradient r (y + t • gradient r y) - gradient r y) (gradient r y)|
          ≤ ‖gradient r (y + t • gradient r y) - gradient r y‖ * ‖gradient r y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (c₀ ^ 2 / (2 * Mg')) * Mg' :=
            mul_le_mul hdiff_g.le hgy_le (norm_nonneg _) (by positivity)
        _ = c₀ ^ 2 / 2 := by field_simp
    have hc2 : c₀ ^ 2 ≤ ‖gradient r y‖ ^ 2 :=
      pow_le_pow_left₀ hc₀_pos.le hgy_lb 2
    have := (abs_le.mp herr).1
    linarith
  have hF_strict : ∀ y ∈ U₁, StrictMonoOn (F y) (Icc (-η₀) η₀) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun t ht => ?_
    · exact fun t _ => (hF_deriv y t).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      rw [(hF_deriv y t).deriv]
      exact lt_of_lt_of_le (by positivity) (hF_deriv_lb y hy t ⟨ht.1.le, ht.2.le⟩)
  have hF_root : ∀ y ∈ U₁, ∃ t ∈ Ioo (-η₀) η₀, F y t = 0 := by
    intro y hy
    obtain ⟨p, hp, hdist⟩ := hK_cpt.exists_infDist_eq_dist hK_ne y
    have hyδ₀ : infDist y K ≤ δ₀ :=
      le_of_lt (lt_of_lt_of_le hy ((min_le_left _ _).trans (half_le_self hδ₀_pos.le)))
    have hpδ₀ : infDist p K ≤ δ₀ := by rw [infDist_zero_of_mem hp]; exact hδ₀_pos.le
    have hdp : dist y p < δr := by
      rw [← hdist]; exact lt_of_lt_of_le hy (min_le_right _ _)
    have hry : |r y| < c₀ ^ 2 * η₀ / 8 := by
      have := huc_rδ y hyδ₀ p hpδ₀ hdp
      rwa [Real.dist_eq, hr_zero_K p hp, sub_zero] at this
    have hF0 : F y 0 = 2 * r y := by simp [F]; ring
    have hmvt_pos : (c₀ ^ 2 / 2) * η₀ ≤ F y η₀ - F y 0 := by
      have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) η₀)
        (fun t _ => (hF_deriv y t).continuousAt.continuousWithinAt)
        (fun t _ => (hF_deriv y t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hF_deriv y t).deriv]
          exact hF_deriv_lb y hy t ⟨by linarith [ht.1], ht.2.le⟩)
        0 (left_mem_Icc.mpr hη₀_pos.le) η₀ (right_mem_Icc.mpr hη₀_pos.le) hη₀_pos.le
      simpa using this
    have hmvt_neg : (c₀ ^ 2 / 2) * η₀ ≤ F y 0 - F y (-η₀) := by
      have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-η₀) (0 : ℝ))
        (fun t _ => (hF_deriv y t).continuousAt.continuousWithinAt)
        (fun t _ => (hF_deriv y t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hF_deriv y t).deriv]
          exact hF_deriv_lb y hy t ⟨ht.1.le, by linarith [ht.2]⟩)
        (-η₀) (left_mem_Icc.mpr (by linarith)) 0 (right_mem_Icc.mpr (by linarith)) (by linarith)
      simpa using this
    have hry_b := abs_lt.mp hry
    have hneg : F y (-η₀) < 0 := by linarith
    have hpos : 0 < F y η₀ := by linarith
    have hmem : (0 : ℝ) ∈ F y '' Icc (-η₀) η₀ :=
      intermediate_value_Icc (by linarith)
        (fun t _ => (hF_deriv y t).continuousAt.continuousWithinAt) ⟨hneg.le, hpos.le⟩
    obtain ⟨t, ht, hFt⟩ := hmem
    refine ⟨t, ⟨?_, ?_⟩, hFt⟩
    · refine lt_of_le_of_ne ht.1 fun heq => ?_; rw [← heq] at hFt; linarith
    · refine lt_of_le_of_ne ht.2 fun heq => ?_; rw [heq] at hFt; linarith
  -- Define tFn globally and prove uniqueness + ContDiffOn ℝ ∞ on U₁ via Inverse Function Theorem
  let tFn : E d → ℝ := fun y =>
    if hy : y ∈ U₁ then Classical.choose (hF_root y hy) else 0
  have htFn_mem : ∀ y ∈ U₁, tFn y ∈ Ioo (-η₀) η₀ := fun y hy => by
    simp only [tFn, dif_pos hy]; exact (Classical.choose_spec (hF_root y hy)).1
  have htFn_eq : ∀ y ∈ U₁, F y (tFn y) = 0 := fun y hy => by
    simp only [tFn, dif_pos hy]; exact (Classical.choose_spec (hF_root y hy)).2
  have htFn_uniq : ∀ y ∈ U₁, ∀ t ∈ Icc (-η₀) η₀, F y t = 0 → t = tFn y := by
    intro y hy t ht hFt
    have htm := htFn_mem y hy
    exact (hF_strict y hy).injOn ht ⟨htm.1.le, htm.2.le⟩ (hFt.trans (htFn_eq y hy).symm)
  -- Apply ContDiffAt.to_localInverse to P (y, t) = (y, F y t) on E d × ℝ
  set P : E d × ℝ → E d × ℝ := fun p => (p.1, F p.1 p.2)
  have hP_cd : ContDiff ℝ ∞ P := by
    refine contDiff_fst.prodMk ?_
    exact (hr.comp (contDiff_fst.add (contDiff_snd.smul (hgrad_cd.comp contDiff_fst)))).add
      (hr.comp contDiff_fst)
  have htFn_cd : ContDiffOn ℝ ∞ tFn U₁ := by
    intro y₀ hy₀
    set t₀ : ℝ := tFn y₀
    have ht₀ : t₀ ∈ Ioo (-η₀) η₀ := htFn_mem y₀ hy₀
    set a : ℝ := (fderiv ℝ (fun p : E d × ℝ => F p.1 p.2) (y₀, t₀)) (0, 1)
    have ha_eq : a = inner ℝ (gradient r (y₀ + t₀ • gradient r y₀)) (gradient r y₀) := by
      have hcomp : HasDerivAt (fun s : ℝ => F y₀ s) a t₀ := by
        have h0 : HasDerivAt (fun s : ℝ => (y₀, s)) ((0 : E d), (1 : ℝ)) t₀ :=
          (hasDerivAt_const t₀ y₀).prodMk (hasDerivAt_id t₀)
        exact ((hP_cd.snd.differentiable (by simp) (y₀, t₀)).hasFDerivAt).comp_hasDerivAt t₀ h0
      exact hcomp.unique (hF_deriv y₀ t₀)
    have ha_pos : 0 < a := by
      rw [ha_eq]
      exact lt_of_lt_of_le (by positivity) (hF_deriv_lb y₀ hy₀ t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
    set L₁ : E d →L[ℝ] ℝ :=
      (fderiv ℝ (fun p : E d × ℝ => F p.1 p.2) (y₀, t₀)).comp (ContinuousLinearMap.inl ℝ (E d) ℝ)
    set Lfwd : (E d × ℝ) →L[ℝ] (E d × ℝ) := fderiv ℝ P (y₀, t₀)
    set Linv : (E d × ℝ) →L[ℝ] (E d × ℝ) :=
      (ContinuousLinearMap.fst ℝ (E d) ℝ).prod
        (a⁻¹ • (ContinuousLinearMap.snd ℝ (E d) ℝ -
          L₁.comp (ContinuousLinearMap.fst ℝ (E d) ℝ)))
    have hLfwd_apply : ∀ q : E d × ℝ, Lfwd q = (q.1, L₁ q.1 + a * q.2) := fun q => by
      have hPfd : HasFDerivAt P
          ((ContinuousLinearMap.fst ℝ (E d) ℝ).prod
            (fderiv ℝ (fun p : E d × ℝ => F p.1 p.2) (y₀, t₀))) (y₀, t₀) :=
        (hasFDerivAt_fst).prodMk
          ((hP_cd.snd.differentiable (by simp) (y₀, t₀)).hasFDerivAt)
      change (fderiv ℝ P (y₀, t₀)) q = _
      rw [hPfd.fderiv]
      ext
      · rfl
      · change (fderiv ℝ (fun p : E d × ℝ => F p.1 p.2) (y₀, t₀)) (q.1, q.2) = _
        have hsplit : (q.1, q.2) = (q.1, (0 : ℝ)) + q.2 • ((0 : E d), (1 : ℝ)) := by
          ext <;> simp
        rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]
        rfl
    set eL : (E d × ℝ) ≃L[ℝ] (E d × ℝ) := ContinuousLinearEquiv.equivOfInverse Lfwd Linv
      (fun q => by
        have hq := hLfwd_apply q
        change Linv (Lfwd q) = q
        rw [hq]
        ext
        · rfl
        · change a⁻¹ * ((L₁ q.1 + a * q.2) - L₁ q.1) = q.2
          rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha_pos.ne'])
      (fun q => by
        rw [hLfwd_apply]
        ext
        · rfl
        · change L₁ q.1 + a * (a⁻¹ * (q.2 - L₁ q.1)) = q.2
          rw [mul_inv_cancel_left₀ ha_pos.ne', add_sub_cancel])
    have hP_fderiv : HasFDerivAt P (eL : (E d × ℝ) →L[ℝ] (E d × ℝ)) (y₀, t₀) :=
      (hP_cd.differentiable (by simp) (y₀, t₀)).hasFDerivAt
    have hP_ca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) P (y₀, t₀) := hP_cd.contDiffAt
    have hne0 : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
    have hinv_ca : ContDiffAt ℝ ∞ (hP_ca.localInverse hP_fderiv hne0) (P (y₀, t₀)) :=
      hP_ca.to_localInverse hP_fderiv hne0
    have hPy₀ : P (y₀, t₀) = (y₀, 0) := by
      simp [P, t₀, htFn_eq y₀ hy₀]
    rw [hPy₀] at hinv_ca
    set locH := hP_ca.toOpenPartialHomeomorph P hP_fderiv hne0
    have hright : ∀ᶠ q in 𝓝 (y₀, (0 : ℝ)), P (hP_ca.localInverse hP_fderiv hne0 q) = q := by
      have := (contDiffAt_eventually_right_inv hP_ca hP_fderiv).1
      rwa [hPy₀] at this
    have hval0 : hP_ca.localInverse hP_fderiv hne0 (y₀, 0) = (y₀, t₀) := by
      have := ContDiffAt.localInverse_apply_image hP_ca hP_fderiv hne0
      rwa [hPy₀] at this
    have hpair_ca : ContinuousAt (fun y : E d => (y, (0 : ℝ))) y₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hcont_inv : ContinuousAt (fun y : E d => hP_ca.localInverse hP_fderiv hne0 (y, 0)) y₀ :=
      ContinuousAt.comp (g := hP_ca.localInverse hP_fderiv hne0) hinv_ca.continuousAt hpair_ca
    have hin_Ioo : ∀ᶠ y in 𝓝 y₀,
        (hP_ca.localInverse hP_fderiv hne0 (y, 0)).2 ∈ Ioo (-η₀) η₀ := by
      have h1 : IsOpen (Ioo (-η₀) η₀) := isOpen_Ioo
      have hval2 : (hP_ca.localInverse hP_fderiv hne0 (y₀, 0)).2 ∈ Ioo (-η₀) η₀ := by
        rw [hval0]; exact ht₀
      have := (continuous_snd.continuousAt.comp hcont_inv).eventually (h1.mem_nhds hval2)
      exact this
    have hright_y : ∀ᶠ y in 𝓝 y₀,
        P (hP_ca.localInverse hP_fderiv hne0 (y, 0)) = (y, 0) :=
      hpair_ca.eventually hright
    have heq_ev : tFn =ᶠ[𝓝 y₀] (fun y => (hP_ca.localInverse hP_fderiv hne0 (y, 0)).2) := by
      filter_upwards [hU₁_open.mem_nhds hy₀, hin_Ioo, hright_y] with y hy hmem hPr
      set q := hP_ca.localInverse hP_fderiv hne0 (y, 0)
      have hq1 : q.1 = y := congr_arg Prod.fst hPr
      have hq2 : F q.1 q.2 = 0 := congr_arg Prod.snd hPr
      rw [hq1] at hq2
      exact (htFn_uniq y hy q.2 ⟨hmem.1.le, hmem.2.le⟩ hq2).symm
    have hca : ContDiffAt ℝ ∞ (fun y => (hP_ca.localInverse hP_fderiv hne0 (y, 0)).2) y₀ :=
      contDiffAt_snd.comp y₀ (hinv_ca.comp y₀ (contDiffAt_id.prodMk contDiffAt_const))
    exact (hca.congr_of_eventuallyEq heq_ev).contDiffWithinAt
  -- Define ψ y = y + tFn y • gradient r y
  set ψ : E d → E d := fun y => y + tFn y • gradient r y
  have hψ_cd : ContDiffOn ℝ ∞ ψ U₁ :=
    contDiffOn_id.add (htFn_cd.smul hgrad_cd.contDiffOn)
  have hK_sub_U₁ : K ⊆ U₁ := fun p hp => by
    change infDist p K < δ₁; rw [infDist_zero_of_mem hp]; exact hδ₁_pos
  have hψ_r : ∀ y ∈ U₁, r (ψ y) = -r y := fun y hy => by
    have := htFn_eq y hy; dsimp only [F, ψ] at this ⊢; linarith
  have htFn_K : ∀ p ∈ K, tFn p = 0 := fun p hp =>
    (htFn_uniq p (hK_sub_U₁ hp) 0 ⟨by linarith, by linarith⟩
      (by simp [F, hr_zero_K p hp])).symm
  have hψ_K : ∀ p ∈ K, ψ p = p := fun p hp => by simp [ψ, htFn_K p hp]
  -- Differential of ψ on K is the orthogonal Householder reflection
  have hψ_fderiv_K : ∀ p ∈ K, ∀ u : E d,
      (fderiv ℝ ψ p) u =
        u - (2 * inner ℝ (gradient r p) u / ‖gradient r p‖ ^ 2) • gradient r p := by
    intro p hp u
    have hpU : p ∈ U₁ := hK_sub_U₁ hp
    have ht_diff : DifferentiableAt ℝ tFn p :=
      (htFn_cd.contDiffAt (hU₁_open.mem_nhds hpU)).differentiableAt (by simp)
    have hg_diff : DifferentiableAt ℝ (gradient r) p := hgrad_cd.differentiable (by simp) p
    have hψ_hd : HasFDerivAt ψ
        (ContinuousLinearMap.id ℝ (E d) +
          (fderiv ℝ tFn p).smulRight (gradient r p)) p := by
      have hsm : HasFDerivAt (fun y => tFn y • gradient r y)
          (tFn p • fderiv ℝ (gradient r) p + (fderiv ℝ tFn p).smulRight (gradient r p)) p :=
        ht_diff.hasFDerivAt.smul hg_diff.hasFDerivAt
      have hsm' : HasFDerivAt (fun y => tFn y • gradient r y)
          ((fderiv ℝ tFn p).smulRight (gradient r p)) p := by
        have h0eq : tFn p • fderiv ℝ (gradient r) p +
            (fderiv ℝ tFn p).smulRight (gradient r p) =
            (fderiv ℝ tFn p).smulRight (gradient r p) := by
          ext v; simp [htFn_K p hp]
        rwa [h0eq] at hsm
      exact (hasFDerivAt_id p).add hsm'
    have hrψ_ev : (r ∘ ψ) =ᶠ[𝓝 p] (fun y => -r y) := by
      filter_upwards [hU₁_open.mem_nhds hpU] with y hy
      exact hψ_r y hy
    have hr_hd : HasFDerivAt r (fderiv ℝ r p) p := (hr.differentiable (by simp) p).hasFDerivAt
    have hcomp_hd : HasFDerivAt (r ∘ ψ) ((fderiv ℝ r p).comp (fderiv ℝ ψ p)) p := by
      have hr_at : HasFDerivAt r (fderiv ℝ r p) (ψ p) := by rw [hψ_K p hp]; exact hr_hd
      have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ p) p := by
        convert hψ_hd using 1; exact hψ_hd.fderiv
      exact hr_at.comp p hψ_at
    have hneg_hd : HasFDerivAt (r ∘ ψ) (-fderiv ℝ r p) p :=
      hr_hd.neg.congr_of_eventuallyEq hrψ_ev
    have hrel : (fderiv ℝ r p) ((fderiv ℝ ψ p) u) = -(fderiv ℝ r p) u := by
      have := congr_arg (fun L : E d →L[ℝ] ℝ => L u) (hcomp_hd.unique hneg_hd)
      simpa using this
    rw [hψ_hd.fderiv] at hrel ⊢
    simp only [add_apply, id_apply, smulRight_apply] at hrel ⊢
    rw [← inner_gradient_left, ← inner_gradient_left,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hrel
    have hgn : ‖gradient r p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hgrad_pos_K p hp).ne'
    have hrel0 : inner ℝ (gradient r p) u +
        (fderiv ℝ tFn p) u * ‖gradient r p‖ ^ 2 = -inner ℝ (gradient r p) u := by
      simpa [inner_gradient_left] using hrel
    have htu : (fderiv ℝ tFn p) u =
        -(2 * inner ℝ (gradient r p) u / ‖gradient r p‖ ^ 2) := by
      rw [eq_neg_iff_add_eq_zero, add_div' _ _ _ hgn, div_eq_zero_iff]
      left; linarith
    rw [htu, neg_smul, sub_eq_add_neg]
  have hψ_inv_K : ∀ p ∈ K, (fderiv ℝ ψ p).comp (fderiv ℝ ψ p) =
      ContinuousLinearMap.id ℝ (E d) := by
    intro p hp
    ext u
    simp only [comp_apply, id_apply, hψ_fderiv_K p hp]
    set g := gradient r p
    have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hgrad_pos_K p hp).ne'
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoef : 2 * (inner ℝ g u - 2 * inner ℝ g u / ‖g‖ ^ 2 * ‖g‖ ^ 2) / ‖g‖ ^ 2 =
        -(2 * inner ℝ g u / ‖g‖ ^ 2) := by
      rw [div_mul_cancel₀ _ hgn]; ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hdet_K : ∀ p ∈ K, |(fderiv ℝ ψ p).det| = 1 := by
    intro p hp
    have hsq : (fderiv ℝ ψ p).det * (fderiv ℝ ψ p).det = 1 := by
      have := congr_arg LinearMap.det
        (congr_arg ContinuousLinearMap.toLinearMap (hψ_inv_K p hp))
      simpa [LinearMap.det_comp] using this
    exact sq_eq_one_iff.mp (by rw [sq_abs, sq, hsq]) |> Or.resolve_right <|
      fun h => by linarith [abs_nonneg (fderiv ℝ ψ p).det]
  exact ⟨δ₁, ψ, hδ₁_pos, min_le_left _ _, hψ_cd, hψ_r, hψ_K, hψ_inv_K, hdet_K, hψ_fderiv_K⟩

lemma exists_collarReflection_aux {d : ℕ} {Ω : Set (E d)} {r : E d → ℝ} {c₀ δ₀ : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0}) (hΩ_open : IsOpen Ω)
    (hK_cpt : IsCompact (frontier Ω)) (hK_ne : (frontier Ω).Nonempty)
    (hr_zero_K : ∀ p ∈ frontier Ω, r p = 0) (hgrad_cd : ContDiff ℝ ∞ (gradient r))
    (hgrad_pos_K : ∀ p ∈ frontier Ω, 0 < ‖gradient r p‖) (hc₀_pos : 0 < c₀)
    (hth_bdd : ∀ R : ℝ, 0 < R → Bornology.IsBounded {y : E d | infDist y (frontier Ω) ≤ R})
    (hth_cpt : ∀ R : ℝ, 0 < R → IsCompact {y : E d | infDist y (frontier Ω) ≤ R})
    (hδ₀_pos : 0 < δ₀)
    (hgrad_δ₀ : ∀ y : E d, infDist y (frontier Ω) ≤ δ₀ → c₀ ≤ ‖gradient r y‖) :
    Nonempty (CollarReflection d Ω r) := by
  set K : Set (E d) := frontier Ω
  obtain ⟨δ₁, ψ, hδ₁_pos, hδ₁_le_half, hψ_cd, hψ_r, hψ_K, hψ_inv_K, hdet_K, hψ_fderiv_K⟩ :=
    exists_collarMap hr hK_cpt hK_ne hr_zero_K hgrad_cd hgrad_pos_K hc₀_pos
      hth_cpt hδ₀_pos hgrad_δ₀
  set U₁ : Set (E d) := {y : E d | infDist y K < δ₁}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_infDist_pt K) continuous_const
  have hK_sub_U₁ : K ⊆ U₁ := fun p hp => by
    change infDist p K < δ₁; rw [infDist_zero_of_mem hp]; exact hδ₁_pos
  -- Smoothly invert fderiv ℝ ψ on a neighborhood of K using Units in (E d →L[ℝ] E d)
  have hfdψ_cd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U₁ :=
    hψ_cd.fderiv_of_isOpen hU₁_open (by simp)
  have hisUnit_K : ∀ p ∈ K, IsUnit (fderiv ℝ ψ p) := fun p hp =>
    ⟨⟨fderiv ℝ ψ p, fderiv ℝ ψ p, hψ_inv_K p hp, hψ_inv_K p hp⟩, rfl⟩
  have hopen_unit : IsOpen {y ∈ U₁ | IsUnit (fderiv ℝ ψ y)} := by
    have hcont : ContinuousOn (fderiv ℝ ψ) U₁ := hfdψ_cd.continuousOn
    exact hcont.isOpen_inter_preimage hU₁_open Units.isOpen
  -- Find δ_u < δ₁ so {infDist y K ≤ δ_u} ⊆ {y ∈ U₁ | IsUnit (fderiv ℝ ψ y)}
  obtain ⟨δu, hδu_pos, hδu_lt, hunit_δu⟩ :
      ∃ δu : ℝ, 0 < δu ∧ δu < δ₁ ∧ ∀ y, infDist y K ≤ δu → IsUnit (fderiv ℝ ψ y) := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ y : E d, infDist y K ≤ min (δ₁ / 2) (1 / (n + 1 : ℝ)) ∧
        ¬ IsUnit (fderiv ℝ ψ y) := by
      intro n
      set rn := min (δ₁ / 2) (1 / (n + 1 : ℝ))
      by_contra hall
      refine hnot ⟨rn, by positivity,
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos), fun y hy => ?_⟩
      by_contra hnu; exact hall ⟨y, hy, hnu⟩
    choose yn hyn_d hyn_nu using hseq
    have hmem : ∀ n, yn n ∈ {z : E d | infDist z K ≤ δ₁ / 2} := fun n =>
      (hyn_d n).trans (min_le_left _ _)
    obtain ⟨y_lim, _, φn, hφn_mono, hφn_tend⟩ :=
      (hth_cpt (δ₁ / 2) (half_pos hδ₁_pos)).tendsto_subseq hmem
    have hylim_K : y_lim ∈ K := by
      have hd0 : infDist y_lim K = 0 := le_antisymm (le_of_tendsto_of_tendsto
        ((continuous_infDist_pt K).continuousAt.tendsto.comp hφn_tend)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφn_mono.tendsto_atTop)
        (Eventually.of_forall fun n => (hyn_d (φn n)).trans (min_le_right _ _)))
        infDist_nonneg
      exact (isClosed_frontier.mem_iff_infDist_zero hK_ne).mpr hd0
    have hev := hφn_tend.eventually
      (hopen_unit.mem_nhds ⟨hK_sub_U₁ hylim_K, hisUnit_K y_lim hylim_K⟩)
    obtain ⟨n, hn⟩ := hev.exists
    exact hyn_nu (φn n) hn.2
  -- Prove global injectivity of ψ on {infDist y K < δ₂} for small 0 < δ₂ ≤ δu / 2
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hψ_inj⟩ :
      ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δu / 2 ∧ InjOn ψ {y : E d | infDist y K < δ₂} := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ y z : E d,
        infDist y K < min (δu / 2) (1 / (n + 1 : ℝ)) ∧
        infDist z K < min (δu / 2) (1 / (n + 1 : ℝ)) ∧
        ψ y = ψ z ∧ y ≠ z := by
      intro n
      set r_n := min (δu / 2) (1 / (n + 1 : ℝ))
      have hni : ¬ InjOn ψ {y : E d | infDist y K < r_n} := fun hi =>
        hnot ⟨r_n, by positivity, min_le_left _ _, hi⟩
      by_contra hall
      refine hni fun y hy z hz heq => ?_
      by_contra hne
      exact hall ⟨y, z, hy, hz, heq, hne⟩
    choose yn zn hyn hzn heq hne using hseq
    have hcpt := hth_cpt (δu / 2) (half_pos hδu_pos)
    obtain ⟨p, _, φ1, hφ1_mono, hφ1_tend⟩ :=
      hcpt.tendsto_subseq (fun n => (hyn n).le.trans (min_le_left _ _))
    obtain ⟨q, _, φ2, hφ2_mono, hφ2_tend⟩ :=
      hcpt.tendsto_subseq (fun k => (hzn (φ1 k)).le.trans (min_le_left _ _))
    have hyn_tend : Tendsto (fun k => yn (φ1 (φ2 k))) atTop (𝓝 p) :=
      hφ1_tend.comp hφ2_mono.tendsto_atTop
    have hp_K : p ∈ K := by
      have hd0 : infDist p K = 0 := le_antisymm
        (le_of_tendsto_of_tendsto
          ((continuous_infDist_pt K).continuousAt.tendsto.comp hyn_tend)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (hφ1_mono.comp hφ2_mono).tendsto_atTop)
          (Eventually.of_forall fun k => (hyn _).le.trans (min_le_right _ _)))
        infDist_nonneg
      exact (isClosed_frontier.mem_iff_infDist_zero hK_ne).mpr hd0
    have hq_K : q ∈ K := by
      have hd0 : infDist q K = 0 := le_antisymm
        (le_of_tendsto_of_tendsto
          ((continuous_infDist_pt K).continuousAt.tendsto.comp hφ2_tend)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (hφ1_mono.comp hφ2_mono).tendsto_atTop)
          (Eventually.of_forall fun k => (hzn _).le.trans (min_le_right _ _)))
        infDist_nonneg
      exact (isClosed_frontier.mem_iff_infDist_zero hK_ne).mpr hd0
    have hψ_cont_p : ContinuousAt ψ p :=
      (hψ_cd.contDiffAt (hU₁_open.mem_nhds (hK_sub_U₁ hp_K))).continuousAt
    have hψ_cont_q : ContinuousAt ψ q :=
      (hψ_cd.contDiffAt (hU₁_open.mem_nhds (hK_sub_U₁ hq_K))).continuousAt
    have hpq : p = q := by
      have h1 : Tendsto (fun k => ψ (yn (φ1 (φ2 k)))) atTop (𝓝 (ψ p)) :=
        hψ_cont_p.tendsto.comp hyn_tend
      have h2 : Tendsto (fun k => ψ (yn (φ1 (φ2 k)))) atTop (𝓝 (ψ q)) := by
        simp_rw [heq]; exact hψ_cont_q.tendsto.comp hφ2_tend
      have := tendsto_nhds_unique h1 h2
      rwa [hψ_K p hp_K, hψ_K q hq_K] at this
    subst hpq
    set ep : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ ψ p) (fderiv ℝ ψ p)
      (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (hψ_inv_K p hp_K))
      (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (hψ_inv_K p hp_K))
    have hψ_ca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) ψ p :=
      hψ_cd.contDiffAt (hU₁_open.mem_nhds (hK_sub_U₁ hp_K))
    have hψ_fd : HasFDerivAt ψ (ep : E d →L[ℝ] E d) p :=
      (hψ_ca.differentiableAt (by simp)).hasFDerivAt
    set locΨ := hψ_ca.toOpenPartialHomeomorph ψ hψ_fd (by simp)
    have hsrc : locΨ.source ∈ 𝓝 p :=
      locΨ.open_source.mem_nhds (hψ_ca.mem_toOpenPartialHomeomorph_source hψ_fd (by simp))
    obtain ⟨k, hk1, hk2⟩ := ((hyn_tend.eventually hsrc).and (hφ2_tend.eventually hsrc)).exists
    exact hne (φ1 (φ2 k)) (locΨ.injOn hk1 hk2 (heq _))
  set U : Set (E d) := {y : E d | infDist y K < δ₂}
  have hU_open : IsOpen U := isOpen_lt (continuous_infDist_pt K) continuous_const
  have hclU_sub_δu : {y : E d | infDist y K ≤ δ₂} ⊆ {y : E d | infDist y K ≤ δu} :=
    fun y hy => hy.trans (hδ₂_le.trans (half_le_self hδu_pos.le))
  have hU_sub_U₁ : U ⊆ U₁ := fun y hy =>
    lt_of_lt_of_le hy ((hδ₂_le.trans (half_le_self hδu_pos.le)).trans hδu_lt.le)
  have hU_sub_δ₀ : ∀ y, infDist y K ≤ δ₂ → infDist y K ≤ δ₀ := fun y hy =>
    ((hy.trans (hδ₂_le.trans (half_le_self hδu_pos.le))).trans hδu_lt.le).trans
      (hδ₁_le_half.trans (half_le_self hδ₀_pos.le))
  -- Define A y = Ring.inverse (fderiv ℝ ψ y) and prove ContDiffOn ℝ ∞ A U
  set A : E d → (E d →L[ℝ] E d) := fun y => Ring.inverse (fderiv ℝ ψ y)
  have hA_left : ∀ y, infDist y K ≤ δ₂ →
      (A y).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (E d) := fun y hy =>
    Ring.inverse_mul_cancel _ (hunit_δu y (hclU_sub_δu hy))
  have hA_right : ∀ y, infDist y K ≤ δ₂ →
      (fderiv ℝ ψ y).comp (A y) = ContinuousLinearMap.id ℝ (E d) := fun y hy =>
    Ring.mul_inverse_cancel _ (hunit_δu y (hclU_sub_δu hy))
  have hA_cd : ContDiffOn ℝ ∞ A U := by
    intro y hy
    have hca : ContDiffAt ℝ ∞ (fderiv ℝ ψ) y :=
      hfdψ_cd.contDiffAt (hU₁_open.mem_nhds (hU_sub_U₁ hy))
    have hy2 : infDist y K ≤ δ₂ := le_of_lt hy
    have hu : IsUnit (fderiv ℝ ψ y) := hunit_δu y (hclU_sub_δu hy2)
    exact ((contDiffAt_clm_ringInverse hu).comp y hca).contDiffWithinAt
  have hdet_ne : ∀ y, infDist y K ≤ δ₂ → (fderiv ℝ ψ y).det ≠ 0 := fun y hy h0 => by
    have := congr_arg LinearMap.det
      (congr_arg ContinuousLinearMap.toLinearMap (hA_right y hy))
    simp [LinearMap.det_comp, h0] at this
  have hA_K : ∀ p ∈ K, A p = fderiv ℝ ψ p := fun p hp => by
    have hpδ : infDist p K ≤ δ₂ := by rw [infDist_zero_of_mem hp]; exact hδ₂_pos.le
    calc A p = (A p).comp ((fderiv ℝ ψ p).comp (fderiv ℝ ψ p)) := by
          rw [hψ_inv_K p hp]; rfl
      _ = ((A p).comp (fderiv ℝ ψ p)).comp (fderiv ℝ ψ p) := rfl
      _ = fderiv ℝ ψ p := by rw [hA_left p hpδ]; rfl
  have hA_normal_K : ∀ p ∈ K, ∀ e : E d,
      inner ℝ (A p e) (gradient r p) = -inner ℝ e (gradient r p) := by
    intro p hp e
    rw [hA_K p hp, hψ_fderiv_K p hp e, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial,
      real_inner_comm (gradient r p) e,
      div_mul_cancel₀ _ (pow_ne_zero 2 (hgrad_pos_K p hp).ne')]
    ring
  -- Characterize {y ∈ U | r y = 0} = K
  have hfr_eq : ∀ y ∈ U, r y = 0 ↔ y ∈ K := fun y hy =>
    ⟨fun hry => zero_eq_mem_frontier_of_grad_pos hr hΩ hry
      (lt_of_lt_of_le hc₀_pos (hgrad_δ₀ y (hU_sub_δ₀ y (le_of_lt hy)))), hr_zero_K y⟩
  -- Choose τ > 0 so Vminus = {y ∈ Ω | -τ < r y} has closure Vminus ⊆ {infDist y K ≤ δ₂ / 2} ⊆ U
  set Kint : Set (E d) := {y ∈ closure Ω | δ₂ / 2 ≤ infDist y K}
  have hKint_cpt : IsCompact Kint :=
    IsCompact.of_isClosed_subset hΩ_bdd.isCompact_closure
      (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt K)))
      inter_subset_left
  have hKint_neg : ∀ y ∈ Kint, r y < 0 := fun y hy => by
    have hnotK : y ∉ K := fun hyK => by
      have := hy.2; rw [infDist_zero_of_mem hyK] at this; linarith
    have hyΩ : y ∈ Ω := by
      by_contra hno
      have hKeq : K = closure Ω \ Ω := hΩ_open.frontier_eq
      exact hnotK (hKeq.symm ▸ ⟨hy.1, hno⟩)
    rwa [hΩ] at hyΩ
  obtain ⟨τ, hτ_pos, hVm_dist⟩ :
      ∃ τ : ℝ, 0 < τ ∧ ∀ y ∈ Ω, -τ < r y → infDist y K < δ₂ / 2 := by
    by_cases hne : Kint.Nonempty
    · obtain ⟨ym, hym, hym_max⟩ := hKint_cpt.exists_isMaxOn hne hr.continuous.continuousOn
      have hrm : r ym < 0 := hKint_neg ym hym
      refine ⟨(-r ym) / 2, by linarith, fun y hyΩ hry => ?_⟩
      by_contra hge
      have hmem : y ∈ Kint := ⟨subset_closure hyΩ, le_of_not_gt hge⟩
      have : r y ≤ r ym := hym_max hmem
      linarith
    · refine ⟨1, zero_lt_one, fun y hyΩ _ => ?_⟩
      by_contra hge
      exact hne ⟨y, subset_closure hyΩ, le_of_not_gt hge⟩
  set Vminus : Set (E d) := {y ∈ Ω | -τ < r y}
  have hVm_open : IsOpen Vminus :=
    hΩ_open.inter (isOpen_lt continuous_const hr.continuous)
  have hclVm_sub : closure Vminus ⊆ {y : E d | infDist y K ≤ δ₂ / 2} :=
    closure_minimal (fun y hy => (hVm_dist y hy.1 hy.2).le)
      (isClosed_le (continuous_infDist_pt K) continuous_const)
  have hclVm_sub_U : closure Vminus ⊆ U := fun y hy =>
    lt_of_le_of_lt (hclVm_sub hy) (half_lt_self hδ₂_pos)
  -- Vplus = ψ '' Vminus is open (by local inverse theorem) and disjoint from closure Ω
  set Vplus : Set (E d) := ψ '' Vminus
  have hVp_open : IsOpen Vplus := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hclVm_sub_U (subset_closure hy)
    set ey : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ ψ y) (A y)
      (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (hA_left y hyU.le))
      (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (hA_right y hyU.le))
    have hca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) ψ y :=
      hψ_cd.contDiffAt (hU₁_open.mem_nhds (hU_sub_U₁ hyU))
    have hfd : HasFDerivAt ψ (ey : E d →L[ℝ] E d) y :=
      (hca.differentiableAt (by simp)).hasFDerivAt
    exact (contDiffAt_eventually_right_inv hca hfd).2 _ (hVm_open.mem_nhds hy)
  have hVp_disj : Disjoint (closure Ω) Vplus := by
    refine disjoint_left.mpr ?_
    rintro x hxcl ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hclVm_sub_U (subset_closure hy)
    have hry : r y < 0 := by have := hy.1; rwa [hΩ] at this
    have hrψ : 0 < r (ψ y) := by rw [hψ_r y (hU_sub_U₁ hyU)]; linarith
    have hrcl : r (ψ y) ≤ 0 :=
      closure_minimal (fun z hz => by rw [hΩ] at hz; exact le_of_lt (show r z < 0 from hz))
        (isClosed_le hr.continuous continuous_const) hxcl
    linarith
  -- Uniform derivative & Jacobian bounds on compact closure Vminus ⊆ U
  have hclVm_cpt : IsCompact (closure Vminus) :=
    IsCompact.of_isClosed_subset (hth_cpt (δ₂ / 2) (half_pos hδ₂_pos))
      isClosed_closure hclVm_sub
  have hdet_cont : ContinuousOn (fun y => |(fderiv ℝ ψ y).det|) U :=
    continuous_abs.comp_continuousOn
      ((ContinuousLinearMap.continuous_det).comp_continuousOn
        (hfdψ_cd.continuousOn.mono hU_sub_U₁))
  have hdet_inv_cont : ContinuousOn (fun y => |(fderiv ℝ ψ y).det|⁻¹) U :=
    hdet_cont.inv₀ fun y hy => abs_ne_zero.mpr (hdet_ne y hy.le)
  have hgψ_cont : ContinuousOn (fun y => ‖gradient r (ψ y)‖) U :=
    (hgrad_cd.continuous.norm.comp_continuousOn (hψ_cd.continuousOn.mono hU_sub_U₁))
  let bigFn : E d → ℝ := fun y =>
    ‖fderiv ℝ ψ y‖ + ‖A y‖ + |(fderiv ℝ ψ y).det| +
      |(fderiv ℝ ψ y).det|⁻¹ + ‖gradient r (ψ y)‖
  have hbig_cont : ContinuousOn bigFn U :=
    (((((hfdψ_cd.continuousOn.mono hU_sub_U₁).norm).add hA_cd.continuousOn.norm).add
      hdet_cont).add hdet_inv_cont).add hgψ_cont
  have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Vminus,
      ‖fderiv ℝ ψ y‖ ≤ M ∧ ‖A y‖ ≤ M ∧ |(fderiv ℝ ψ y).det| ≤ M ∧
        |(fderiv ℝ ψ y).det|⁻¹ ≤ M ∧ ‖gradient r (ψ y)‖ ≤ M := by
    obtain ⟨M0, hM0⟩ := hclVm_cpt.exists_bound_of_continuousOn (hbig_cont.mono hclVm_sub_U)
    refine ⟨max M0 0, le_max_right _ _, fun y hy => ?_⟩
    have hb : bigFn y ≤ max M0 0 :=
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hM0 y (subset_closure hy))).trans
        (le_max_left _ _)
    have s4 : ‖fderiv ℝ ψ y‖ + ‖A y‖ + |(fderiv ℝ ψ y).det| + |(fderiv ℝ ψ y).det|⁻¹ ≤
        max M0 0 := (le_add_of_nonneg_right (norm_nonneg (gradient r (ψ y)))).trans hb
    have s3 : ‖fderiv ℝ ψ y‖ + ‖A y‖ + |(fderiv ℝ ψ y).det| ≤ max M0 0 :=
      (le_add_of_nonneg_right (inv_nonneg.mpr (abs_nonneg _))).trans s4
    have s2 : ‖fderiv ℝ ψ y‖ + ‖A y‖ ≤ max M0 0 :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans s3
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans s2,
      (le_add_of_nonneg_left (norm_nonneg _)).trans s2,
      (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans s3,
      (le_add_of_nonneg_left (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (abs_nonneg _))).trans s4,
      (le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _)
        (norm_nonneg _)) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _)))).trans hb⟩
  exact ⟨{
    U := U
    Vminus := Vminus
    Vplus := Vplus
    τ := τ
    c₀ := c₀
    ψ := ψ
    A := A
    hU_open := hU_open
    hU_bdd := (hth_bdd δ₂ hδ₂_pos).subset fun _ hy => le_of_lt (show infDist _ K < δ₂ from hy)
    hfr_sub_U := fun p hp => by
      change infDist p K < δ₂; rw [infDist_zero_of_mem hp]; exact hδ₂_pos
    hτ_pos := hτ_pos
    hc₀_pos := hc₀_pos
    hgrad_lb := fun y hy => hgrad_δ₀ y (hU_sub_δ₀ y (le_of_lt hy))
    hfr_eq := hfr_eq
    hVm_def := rfl
    hVm_open := hVm_open
    hclVm_sub_U := hclVm_sub_U
    hVp_eq := rfl
    hVp_open := hVp_open
    hVp_disj := hVp_disj
    hψ_cd := hψ_cd.mono hU_sub_U₁
    hψ_inj := hψ_inj
    hψ_r := fun y hy => hψ_r y (hU_sub_U₁ hy)
    hψ_fr := hψ_K
    hA_cd := hA_cd
    hA_left := fun y hy => hA_left y (le_of_lt hy)
    hA_right := fun y hy => hA_right y (le_of_lt hy)
    hdet_ne := fun y hy => hdet_ne y (le_of_lt hy)
    hdet_fr := hdet_K
    hA_normal_fr := hA_normal_K
    hψ_bdd := hψ_bdd
  }⟩

/-- Existence of a global smooth boundary reflection across `frontier Ω`. -/
lemma exists_collarReflection {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0})
    (hfr : ∀ x ∈ frontier Ω, fderiv ℝ r x ≠ 0) :
    Nonempty (CollarReflection d Ω r) := by
  have : Nontrivial (E d) := nontrivial_space hd
  have hΩ_open : IsOpen Ω := by
    rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  set K : Set (E d) := frontier Ω
  have hK_cpt : IsCompact K :=
    IsCompact.of_isClosed_subset hΩ_bdd.isCompact_closure isClosed_frontier frontier_subset_closure
  have hK_ne : K.Nonempty := by
    have hΩ_ne_univ : Ω ≠ Set.univ := by
      intro huniv
      rw [huniv] at hΩ_bdd
      exact NormedSpace.unbounded_univ ℝ (E d) hΩ_bdd
    exact nonempty_frontier_iff.mpr ⟨hΩ_ne, hΩ_ne_univ⟩
  have hr_zero_K : ∀ p ∈ K, r p = 0 := fun p hp => by
    have h1 : r p ≤ 0 :=
      closure_minimal (fun z hz => by rw [hΩ] at hz; exact le_of_lt (show r z < 0 from hz))
        (isClosed_le hr.continuous continuous_const) hp.1
    have h2 : 0 ≤ r p := by
      have : p ∉ Ω := by rw [← hΩ_open.interior_eq]; exact hp.2
      rw [hΩ] at this; exact le_of_not_gt this
    exact le_antisymm h1 h2
  have hgrad_cd : ContDiff ℝ ∞ (gradient r) := by
    change ContDiff ℝ ∞ ((InnerProductSpace.toDual ℝ (E d)).symm ∘ fderiv ℝ r)
    exact (InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp (hr.fderiv_right (by simp))
  have hgrad_pos_K : ∀ p ∈ K, 0 < ‖gradient r p‖ := fun p hp => by
    refine norm_pos_iff.mpr fun h0 => hfr p hp ?_
    ext v; rw [← inner_gradient_left, h0, inner_zero_left, zero_apply]
  obtain ⟨p_min, hp_min, hp_min_le⟩ :=
    hK_cpt.exists_isMinOn hK_ne hgrad_cd.continuous.norm.continuousOn
  set c₁ : ℝ := ‖gradient r p_min‖
  have hc₁_pos : 0 < c₁ := hgrad_pos_K p_min hp_min
  set c₀ : ℝ := c₁ / 2
  have hc₀_pos : 0 < c₀ := half_pos hc₁_pos
  -- Step 1: thicken K to a compact neighborhood where ‖gradient r‖ ≥ c₀
  have hth_bdd : ∀ R : ℝ, 0 < R → Bornology.IsBounded {y : E d | infDist y K ≤ R} := by
    intro R hR
    obtain ⟨B, hB⟩ := hK_cpt.isBounded.subset_closedBall (0 : E d)
    refine (isBounded_closedBall (x := (0 : E d)) (r := B + R + 1)).subset fun y hy => ?_
    obtain ⟨p, hp, hdist⟩ := hK_cpt.exists_infDist_eq_dist hK_ne y
    have hpB : ‖p‖ ≤ B := mem_closedBall_zero_iff.mp (hB hp)
    have hdy : ‖y - p‖ ≤ R := by rw [← dist_eq_norm, ← hdist]; exact hy
    rw [mem_closedBall_zero_iff]
    have : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := norm_le_insert' y p
    linarith
  have hth_cpt : ∀ R : ℝ, 0 < R → IsCompact {y : E d | infDist y K ≤ R} := fun R hR =>
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_infDist_pt K) continuous_const) (hth_bdd R hR)
  obtain ⟨δ₀, hδ₀_pos, hgrad_δ₀⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y : E d, infDist y K ≤ δ₀ → c₀ ≤ ‖gradient r y‖ := by
    have huc := (hth_cpt 1 zero_lt_one).uniformContinuousOn_of_continuous
      hgrad_cd.continuous.norm.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hucδ⟩ := huc c₀ hc₀_pos
    refine ⟨min (δ / 2) 1, by positivity, fun y hy => ?_⟩
    obtain ⟨p, hp, hdist⟩ := hK_cpt.exists_infDist_eq_dist hK_ne y
    have hy1 : y ∈ {z : E d | infDist z K ≤ 1} := le_trans hy (min_le_right _ _)
    have hp1 : p ∈ {z : E d | infDist z K ≤ 1} := by
      change infDist p K ≤ 1
      rw [(infDist_zero_of_mem hp)]; exact zero_le_one
    have hdp : dist y p < δ := by
      rw [← hdist]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have hclose := hucδ y hy1 p hp1 hdp
    have hpk : c₁ ≤ ‖gradient r p‖ := hp_min_le hp
    rw [Real.dist_eq] at hclose
    have := (abs_lt.mp hclose).1
    dsimp only [c₀] at this ⊢; linarith
  exact exists_collarReflection_aux hΩ_bdd hr hΩ hΩ_open hK_cpt hK_ne hr_zero_K hgrad_cd
    hgrad_pos_K hc₀_pos hth_bdd hth_cpt hδ₀_pos hgrad_δ₀
end BoundaryReflection

/-! ## Section 3: Piola identity and finite-Fisher-information extension across `frontier Ω` -/

section Extension

open scoped Classical

noncomputable def stdBasis (d : ℕ) (i : Fin d) : E d :=
  EuclideanSpace.single i 1

noncomputable def vecDiv {d : ℕ} (X : E d → E d) (y : E d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i)

lemma fderiv_eq_sum_stdBasis {d : ℕ} {f : E d → ℝ} {y u : E d}
    (hf : DifferentiableAt ℝ f y) :
    (fderiv ℝ f y) u =
      ∑ i : Fin d, inner ℝ u (stdBasis d i) * (fderiv ℝ f y) (stdBasis d i) := by
  let _ := hf
  have hu : u = ∑ i : Fin d, inner ℝ u (stdBasis d i) • stdBasis d i := by
    simpa [stdBasis, real_inner_comm] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' u).symm
  conv_lhs => rw [hu]
  rw [map_sum]
  congr 1; ext i
  rw [map_smul, smul_eq_mul]

lemma vecDiv_smul {d : ℕ} {a : E d → ℝ} {X : E d → E d} {y : E d}
    (ha : DifferentiableAt ℝ a y) (hX : DifferentiableAt ℝ X y) :
    vecDiv (fun z => a z • X z) y = (fderiv ℝ a y) (X y) + a y * vecDiv X y := by
  unfold vecDiv
  have hterm : ∀ i : Fin d,
      (fderiv ℝ (fun z => inner ℝ (a z • X z) (stdBasis d i)) y) (stdBasis d i) =
        inner ℝ (X y) (stdBasis d i) * (fderiv ℝ a y) (stdBasis d i) +
          a y * (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i) := by
    intro i
    simp_rw [inner_smul_left, conj_trivial]
    have hXi : DifferentiableAt ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y :=
      hX.inner ℝ (differentiableAt_const _)
    have hmul : HasFDerivAt (fun z => a z * inner ℝ (X z) (stdBasis d i))
        (a y • fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y +
          inner ℝ (X y) (stdBasis d i) • fderiv ℝ a y) y :=
      ha.hasFDerivAt.mul hXi.hasFDerivAt
    rw [hmul.fderiv]
    simp [add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← fderiv_eq_sum_stdBasis ha]

/-- Integral of any directional derivative of a compactly supported `C¹` function is `0`. -/
lemma integral_fderiv_compactSupport_eq_zero {d : ℕ} {β : E d → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hsupp : IsCompact (tsupport β)) (e : E d) :
    ∫ x : E d, (fderiv ℝ β x) e = 0 := by
  have hsupp_f : HasCompactSupport β := hsupp
  have hfd_int : Integrable (fun x : E d => (fderiv ℝ β x) e) :=
    (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (hβ.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport
        ((hsupp_f.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => L e) rfl)
  by_cases he : e = 0
  · simp [he]
  · set h : ℝ → ℝ := fun t => ∫ x : E d, β (x + t • e)
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E d)
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hβ.continuous_fderiv (by simp))).continuousOn)
    set M' : ℝ := max M 0
    have hhd : HasDerivAt h (∫ x : E d, (fderiv ℝ β x) e) 0 := by
      have := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := (volume : Measure (E d))) (F := fun t x => β (x + t • e))
        (F' := fun t x => (fderiv ℝ β (x + t • e)) e) (x₀ := (0 : ℝ))
        (s := ball (0 : ℝ) 1)
        (bound := (closedBall (0 : E d) (max R 0 + ‖e‖ + 1)).indicator fun _ => M')
        (ball_mem_nhds 0 zero_lt_one)
        (Eventually.of_forall fun t =>
          (hβ.continuous.comp (continuous_id.add
            (continuous_const (y := t • e)))).aestronglyMeasurable)
        (by simpa using hβ.continuous.integrable_of_hasCompactSupport hsupp_f)
        (by simpa using hfd_int.aestronglyMeasurable)
        (Eventually.of_forall fun x t ht => by
          have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
          by_cases hx : x ∈ closedBall (0 : E d) (max R 0 + ‖e‖ + 1)
          · rw [indicator_of_mem hx]
            by_cases hxt : x + t • e ∈ tsupport β
            · exact (hM _ hxt).trans (le_max_left _ _)
            · have hev0 : β =ᶠ[𝓝 (x + t • e)] 0 :=
                Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨(tsupport β)ᶜ, isClosed_tsupport β |>.isOpen_compl.mem_nhds hxt,
                    fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
              rw [hev0.fderiv_eq]; simp [M']
          · rw [indicator_of_notMem hx]
            rw [mem_closedBall_zero_iff, not_le] at hx
            have hxt : x + t • e ∉ tsupport β := fun hmem => by
              have h1 := mem_closedBall_zero_iff.mp (hR hmem)
              have h2 : ‖x‖ ≤ ‖x + t • e‖ + ‖t • e‖ := norm_le_add_norm_add x (t • e)
              have h3 : ‖t • e‖ ≤ ‖e‖ := by
                rw [norm_smul, Real.norm_eq_abs]
                simpa using mul_le_mul_of_nonneg_right ht1.le (norm_nonneg e)
              have : R ≤ max R 0 := le_max_left _ _
              linarith
            have hev0 : β =ᶠ[𝓝 (x + t • e)] 0 :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨(tsupport β)ᶜ, isClosed_tsupport β |>.isOpen_compl.mem_nhds hxt,
                  fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
            rw [hev0.fderiv_eq]; simp)
        ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
          measurableSet_closedBall)
        (Eventually.of_forall fun x t _ => by
          have h1 : HasDerivAt (fun s : ℝ => x + s • e) e t := by
            simpa using ((hasDerivAt_id t).smul_const e).const_add x
          exact (hβ.differentiable (by simp) (x + t • e)).hasFDerivAt.comp_hasDerivAt t h1)
      simpa using this.2
    have hh_const : h = fun _ => ∫ x : E d, β x := by
      ext t; exact integral_add_right_eq_self β (t • e)
    have hhd0 : HasDerivAt h 0 0 := by rw [hh_const]; exact hasDerivAt_const 0 _
    exact hhd.unique hhd0

/-- Piola identity: `div (|det Dψ| · (Dψ)⁻¹ e) = 0` on `U`. -/
lemma collar_piola {d : ℕ} {Ω : Set (E d)} {r : E d → ℝ}
    (C : CollarReflection d Ω r) (e : E d) :
    ∀ y ∈ C.U, vecDiv (fun z => |(fderiv ℝ C.ψ z).det| • C.A z e) y = 0 := by
  set Jψ : E d → ℝ := fun z => |(fderiv ℝ C.ψ z).det|
  set X : E d → E d := fun z => Jψ z • C.A z e
  have hdet_cd : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ C.ψ z).det) C.U := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ C.ψ) C.U :=
      C.hψ_cd.fderiv_of_isOpen C.hU_open (by simp)
    exact (contDiff_clm_det d).comp_contDiffOn hfd
  have hJ_cd : ContDiffOn ℝ ∞ Jψ C.U := by
    intro y hy
    have hne : (fderiv ℝ C.ψ y).det ≠ 0 := C.hdet_ne y hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : Jψ =ᶠ[𝓝 y] (fun z => -(fderiv ℝ C.ψ z).det) := by
        filter_upwards [(hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).continuousAt.eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)] with z hz
        exact abs_of_neg hz
      exact ((hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).neg.congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : Jψ =ᶠ[𝓝 y] (fun z => (fderiv ℝ C.ψ z).det) := by
        filter_upwards [(hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).continuousAt.eventually
          (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)] with z hz
        exact abs_of_pos hz
      exact ((hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  have hX_cd : ContDiffOn ℝ ∞ X C.U :=
    hJ_cd.smul ((ContinuousLinearMap.apply ℝ (E d) e).contDiff.comp_contDiffOn C.hA_cd)
  have hdiv_cont : ContinuousOn (vecDiv X) C.U := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hXi : ContDiffOn ℝ ∞ (fun z => inner ℝ (X z) (stdBasis d i)) C.U :=
      hX_cd.inner ℝ contDiffOn_const
    exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.comp_continuousOn
      (hXi.fderiv_of_isOpen C.hU_open (m := 0) (by simp)).continuousOn
  -- Show ∫ y, α y * vecDiv X y = 0 for all smooth α compactly supported in C.U
  have htest : ∀ (α : E d → ℝ), ContDiff ℝ ∞ α → IsCompact (tsupport α) →
      tsupport α ⊆ C.U → ∫ y : E d, α y * vecDiv X y = 0 := by
    intro α hα hα_cpt hα_sub
    have hibp : ∫ y : E d, α y * vecDiv X y = -(∫ y : E d, (fderiv ℝ α y) (X y)) := by
      have hsum : ∀ i : Fin d,
          ∫ y : E d, (α y * (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i) +
            inner ℝ (X y) (stdBasis d i) * (fderiv ℝ α y) (stdBasis d i)) = 0 := by
        intro i
        set γ : E d → ℝ := fun z => α z * inner ℝ (X z) (stdBasis d i)
        have hγ_cd : ContDiff ℝ ∞ γ := by
          refine contDiff_iff_contDiffAt.mpr fun z => ?_
          by_cases hz : z ∈ C.U
          · exact hα.contDiffAt.mul
              ((hX_cd.contDiffAt (C.hU_open.mem_nhds hz)).inner ℝ contDiffAt_const)
          · have hz' : z ∉ tsupport α := fun hm => hz (hα_sub hm)
            have hev : γ =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isClosed_tsupport α).isOpen_compl.mem_nhds hz'] with w hw
              simp [γ, image_eq_zero_of_notMem_tsupport hw]
            exact contDiffAt_const.congr_of_eventuallyEq hev
        have hγ_supp : tsupport γ ⊆ tsupport α :=
          closure_minimal (fun z hz => subset_tsupport α (left_ne_zero_of_mul hz))
            (isClosed_tsupport α)
        have hγ_cpt : IsCompact (tsupport γ) :=
          IsCompact.of_isClosed_subset hα_cpt (isClosed_tsupport γ) hγ_supp
        have h0 := integral_fderiv_compactSupport_eq_zero hγ_cd hγ_cpt (stdBasis d i)
        rw [← h0]; congr 1; ext y
        by_cases hy : y ∈ C.U
        · have hXi : DifferentiableAt ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y :=
            ((hX_cd.contDiffAt (C.hU_open.mem_nhds hy)).differentiableAt (by simp)).inner ℝ
              (differentiableAt_const _)
          have hαd : DifferentiableAt ℝ α y := hα.differentiable (by simp) y
          have hm : HasFDerivAt γ
              (α y • fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y +
                inner ℝ (X y) (stdBasis d i) • fderiv ℝ α y) y :=
            hαd.hasFDerivAt.mul hXi.hasFDerivAt
          rw [hm.fderiv]; simp
        · have hy' : y ∉ tsupport α := fun hm => hy (hα_sub hm)
          have hevα : α =ᶠ[𝓝 y] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport α)ᶜ, (isClosed_tsupport α).isOpen_compl.mem_nhds hy',
                fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
          have hevγ : γ =ᶠ[𝓝 y] 0 := hevα.mono fun w hw => by simp [γ, hw]
          rw [image_eq_zero_of_notMem_tsupport hy', hevα.fderiv_eq, hevγ.fderiv_eq]
          simp
      have hi1 : ∀ i : Fin d, Integrable (fun y : E d =>
          α y * (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i)) := by
        intro i
        have hc : Continuous (fun y : E d =>
            α y * (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i)) := by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ C.U
          · have hXi : ContDiffOn ℝ ∞ (fun z => inner ℝ (X z) (stdBasis d i)) C.U :=
              hX_cd.inner ℝ contDiffOn_const
            exact hα.continuous.continuousAt.mul
              ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.continuousAt.comp
                ((hXi.fderiv_of_isOpen C.hU_open (m := 0) (by simp)).continuousOn.continuousAt
                  (C.hU_open.mem_nhds hy)))
          · have hy' : y ∉ tsupport α := fun hm => hy (hα_sub hm)
            exact (continuousAt_const (y := (0 : ℝ))).congr (by
              filter_upwards [(isClosed_tsupport α).isOpen_compl.mem_nhds hy'] with w hw
              simp [image_eq_zero_of_notMem_tsupport hw])
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hα_cpt fun y hy => by
            rw [Function.mem_support] at hy; by_contra hnot
            exact hy (by rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]))
      have hi2 : ∀ i : Fin d, Integrable (fun y : E d =>
          inner ℝ (X y) (stdBasis d i) * (fderiv ℝ α y) (stdBasis d i)) := by
        intro i
        have hc : Continuous (fun y : E d =>
            inner ℝ (X y) (stdBasis d i) * (fderiv ℝ α y) (stdBasis d i)) := by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ C.U
          · exact ((hX_cd.continuousOn.continuousAt (C.hU_open.mem_nhds hy)).inner
              continuousAt_const).mul
              ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.continuousAt.comp
                ((hα.continuous_fderiv (by simp)).continuousAt))
          · have hy' : y ∉ tsupport α := fun hm => hy (hα_sub hm)
            exact (continuousAt_const (y := (0 : ℝ))).congr (by
              filter_upwards [(isClosed_tsupport α).isOpen_compl.mem_nhds hy'] with w hw
              have hev : α =ᶠ[𝓝 w] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨(tsupport α)ᶜ, (isClosed_tsupport α).isOpen_compl.mem_nhds hw,
                  fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
              rw [hev.fderiv_eq]; simp)
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hα_cpt fun y hy => by
            rw [Function.mem_support] at hy; by_contra hnot
            have hev : α =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport α)ᶜ, (isClosed_tsupport α).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
            exact hy (by rw [hev.fderiv_eq]; simp))
      have htot : (∑ i : Fin d, ∫ y, α y *
            (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i)) +
          (∑ i : Fin d, ∫ y, inner ℝ (X y) (stdBasis d i) *
            (fderiv ℝ α y) (stdBasis d i)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← integral_add (hi1 i) (hi2 i)]
        exact hsum i
      have hL : (∫ y, α y * vecDiv X y) = ∑ i : Fin d, ∫ y, α y *
          (fderiv ℝ (fun z => inner ℝ (X z) (stdBasis d i)) y) (stdBasis d i) := by
        unfold vecDiv
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => hi1 i
      have hR : (∫ y, (fderiv ℝ α y) (X y)) = ∑ i : Fin d, ∫ y,
          inner ℝ (X y) (stdBasis d i) * (fderiv ℝ α y) (stdBasis d i) := by
        rw [← integral_finsetSum _ fun i _ => hi2 i]
        congr 1; ext y
        exact fderiv_eq_sum_stdBasis (hα.differentiable (by simp) y)
      rw [hL, hR]; linarith
    -- Push α forward along ψ to β on ℝᵈ and use change of variables
    rw [hibp, neg_eq_zero]
    let β : E d → ℝ := fun x =>
      if hx : x ∈ C.ψ '' C.U then α (Classical.choose hx) else 0
    have hβ_apply : ∀ y ∈ C.U, β (C.ψ y) = α y := fun y hy => by
      have hx : C.ψ y ∈ C.ψ '' C.U := ⟨y, hy, rfl⟩
      simp only [β, dif_pos hx]
      have hspec := Classical.choose_spec hx
      rw [C.hψ_inj hspec.1 hy hspec.2]
    have hψU_open : IsOpen (C.ψ '' C.U) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      set ey : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse
        (fderiv ℝ C.ψ y) (C.A y)
        (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_left y hy))
        (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_right y hy))
      have hca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) C.ψ y :=
        C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hy)
      have hfd : HasFDerivAt C.ψ (ey : E d →L[ℝ] E d) y :=
        (hca.differentiableAt (by simp)).hasFDerivAt
      exact (contDiffAt_eventually_right_inv hca hfd).2 _ (C.hU_open.mem_nhds hy)
    have hKimg_cpt : IsCompact (C.ψ '' tsupport α) :=
      hα_cpt.image_of_continuousOn (C.hψ_cd.continuousOn.mono hα_sub)
    have hβ_zero_compl : ∀ x ∉ C.ψ '' tsupport α, β x = 0 := by
      intro x hx
      by_cases hxu : x ∈ C.ψ '' C.U
      · simp only [β, dif_pos hxu]
        have hspec := Classical.choose_spec hxu
        refine image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, hspec.2⟩
      · exact dif_neg hxu
    have hβ_supp : tsupport β ⊆ C.ψ '' tsupport α :=
      closure_minimal (fun x hx => by by_contra h; exact hx (hβ_zero_compl x h))
        hKimg_cpt.isClosed
    have hβ_cpt : IsCompact (tsupport β) :=
      IsCompact.of_isClosed_subset hKimg_cpt (isClosed_tsupport β) hβ_supp
    have hβ_cd : ContDiff ℝ ∞ β := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hxu : x ∈ C.ψ '' C.U
      · obtain ⟨y, hy, rfl⟩ := hxu
        set ey : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse
          (fderiv ℝ C.ψ y) (C.A y)
          (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_left y hy))
          (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_right y hy))
        have hca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) C.ψ y :=
          C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hy)
        have hfd : HasFDerivAt C.ψ (ey : E d →L[ℝ] E d) y :=
          (hca.differentiableAt (by simp)).hasFDerivAt
        have hne0 : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
        set locΨ := hca.toOpenPartialHomeomorph C.ψ hfd hne0
        have hy_src : y ∈ locΨ.source := hca.mem_toOpenPartialHomeomorph_source hfd hne0
        have hinv_ca : ContDiffAt ℝ ∞ (hca.localInverse hfd hne0) (C.ψ y) :=
          hca.to_localInverse hfd hne0
        have hcont_inv := hinv_ca.continuousAt
        have hval : hca.localInverse hfd hne0 (C.ψ y) = y :=
          ContDiffAt.localInverse_apply_image hca hfd hne0
        have hev : β =ᶠ[𝓝 (C.ψ y)] (α ∘ hca.localInverse hfd hne0) := by
          filter_upwards [(contDiffAt_eventually_right_inv hca hfd).1,
            hcont_inv.eventually (hval ▸ C.hU_open.mem_nhds hy)] with w hwr hwU
          simpa [hwr] using hβ_apply (hca.localInverse hfd hne0 w) hwU
        exact (hα.contDiffAt.comp (C.ψ y) hinv_ca).congr_of_eventuallyEq hev
      · have hx' : x ∉ C.ψ '' tsupport α := fun ⟨y, hy, heq⟩ => hxu ⟨y, hα_sub hy, heq⟩
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hKimg_cpt.isClosed.isOpen_compl.mem_nhds hx'] with w hw
        exact hβ_zero_compl w hw
    have hchain : ∀ y ∈ C.U, (fderiv ℝ α y) (X y) =
        Jψ y * (fderiv ℝ β (C.ψ y)) e := by
      intro y hy
      have hev : (β ∘ C.ψ) =ᶠ[𝓝 y] α := by
        filter_upwards [C.hU_open.mem_nhds hy] with z hz
        exact hβ_apply z hz
      have hψ_hd : HasFDerivAt C.ψ (fderiv ℝ C.ψ y) y :=
        ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have hβ_hd : HasFDerivAt β (fderiv ℝ β (C.ψ y)) (C.ψ y) :=
        (hβ_cd.differentiable (by simp) (C.ψ y)).hasFDerivAt
      have hα_fd : fderiv ℝ α y = (fderiv ℝ β (C.ψ y)).comp (fderiv ℝ C.ψ y) :=
        ((hβ_hd.comp y hψ_hd).congr_of_eventuallyEq hev.symm).fderiv
      have hAe : (fderiv ℝ C.ψ y) (C.A y e) = e := by
        simpa using congr_arg (fun L : E d →L[ℝ] E d => L e) (C.hA_right y hy)
      simp [X, hα_fd, hAe]
    have h1 : (∫ y : E d, (fderiv ℝ α y) (X y)) =
        ∫ y in C.U, |(fderiv ℝ C.ψ y).det| • (fderiv ℝ β (C.ψ y)) e := by
      have hrest : (∫ y : E d, (fderiv ℝ α y) (X y)) =
          ∫ y in C.U, (fderiv ℝ α y) (X y) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have hy' : y ∉ tsupport α := fun hm => hy (hα_sub hm)
        have hev : α =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport α)ᶜ, (isClosed_tsupport α).isOpen_compl.mem_nhds hy',
            fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        rw [hev.fderiv_eq]; simp
      rw [hrest]
      refine setIntegral_congr_fun C.hU_open.measurableSet fun y hy => ?_
      rw [hchain y hy, smul_eq_mul]
    rw [h1, ← integral_image_eq_integral_abs_det_fderiv_smul volume C.hU_open.measurableSet
      (fun y hy => ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) C.hψ_inj (fun x => (fderiv ℝ β x) e)]
    have h2 : (∫ x in C.ψ '' C.U, (fderiv ℝ β x) e) = ∫ x : E d, (fderiv ℝ β x) e := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx' : x ∉ tsupport β := fun hm =>
        hx (let ⟨y, hy, heq⟩ := hβ_supp hm; ⟨y, hα_sub hy, heq⟩)
      have hev : β =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport β)ᶜ, (isClosed_tsupport β).isOpen_compl.mem_nhds hx',
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      rw [hev.fderiv_eq]; simp
    rw [h2]
    exact integral_fderiv_compactSupport_eq_zero hβ_cd hβ_cpt e
  -- Conclude vecDiv X y = 0 pointwise on C.U from continuity + bump testing
  intro y₀ hy₀
  by_contra hne
  set s : ℝ := vecDiv X y₀
  have hs_pos : 0 < |s| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hball_U, hclose⟩ :
      ∃ δ : ℝ, 0 < δ ∧ closedBall y₀ δ ⊆ C.U ∧
        ∀ y ∈ closedBall y₀ δ, |vecDiv X y - s| ≤ |s| / 2 := by
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.mp C.hU_open y₀ hy₀
    have hc := Metric.continuousAt_iff.mp (hdiv_cont.continuousAt (C.hU_open.mem_nhds hy₀))
      (|s| / 2) (half_pos hs_pos)
    obtain ⟨δ2, hδ2, hb2⟩ := hc
    set δ := min (δ1 / 2) (δ2 / 2)
    refine ⟨δ, by positivity,
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1))).trans hb1,
      fun y hy => (hb2 (lt_of_le_of_lt (mem_closedBall.mp hy)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2)))).le⟩
  let b : ContDiffBump y₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  set α : E d → ℝ := b.normed volume
  have hα_cd : ContDiff ℝ ∞ α := b.contDiff_normed
  have hα_tsupp : tsupport α ⊆ closedBall y₀ δ := by
    refine closure_minimal ?_ isClosed_closedBall
    rw [ContDiffBump.support_normed_eq]
    exact ball_subset_closedBall
  have hα_cpt : IsCompact (tsupport α) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall y₀ δ) (isClosed_tsupport α) hα_tsupp
  have h0 := htest α hα_cd hα_cpt (hα_tsupp.trans hball_U)
  have hα_int : Integrable α := hα_cd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hα_cpt (subset_tsupport α))
  have hαdiv_int : Integrable (fun y => α y * vecDiv X y) := by
    have hc : Continuous (fun y => α y * vecDiv X y) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      by_cases hy : y ∈ C.U
      · exact hα_cd.continuous.continuousAt.mul
          (hdiv_cont.continuousAt (C.hU_open.mem_nhds hy))
      · have hy' : y ∉ tsupport α := fun hm => hy (hball_U (hα_tsupp hm))
        exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [(isClosed_tsupport α).isOpen_compl.mem_nhds hy'] with w hw
          simp [image_eq_zero_of_notMem_tsupport hw])
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hα_cpt fun y hy => by
            rw [Function.mem_support] at hy; by_contra hnot
            exact hy (by rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]))
  have hdiff_eq : ∫ y, α y * (vecDiv X y - s) = -s := by
    have : ∀ y, α y * (vecDiv X y - s) = α y * vecDiv X y - α y * s := fun y => by ring
    simp_rw [this]
    rw [integral_sub hαdiv_int (hα_int.mul_const s), h0, zero_sub, integral_mul_const,
      b.integral_normed, one_mul]
  have hbound : |∫ y, α y * (vecDiv X y - s)| ≤ |s| / 2 := by
    calc |∫ y, α y * (vecDiv X y - s)|
        ≤ ∫ y, |α y * (vecDiv X y - s)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, α y * (|s| / 2) := by
          have hsubi : Integrable (fun y => |α y * (vecDiv X y - s)|) :=
            (hαdiv_int.sub (hα_int.mul_const s)).abs.congr
              (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; congr 1; ring)
          refine integral_mono hsubi (hα_int.mul_const _) fun y => ?_
          rw [abs_mul, abs_of_nonneg (b.nonneg_normed y)]
          by_cases hy : y ∈ closedBall y₀ δ
          · exact mul_le_mul_of_nonneg_left (hclose y hy) (b.nonneg_normed y)
          · have hy' : y ∉ tsupport α := fun hm => hy (hα_tsupp hm)
            have h0α : α y = 0 := image_eq_zero_of_notMem_tsupport hy'
            change b.normed volume y * |vecDiv X y - s| ≤ b.normed volume y * (|s| / 2)
            change α y * |vecDiv X y - s| ≤ α y * (|s| / 2)
            rw [h0α, zero_mul, zero_mul]
      _ = |s| / 2 := by rw [integral_mul_const, b.integral_normed, one_mul]
  rw [hdiff_eq, abs_neg] at hbound
  linarith

/-- Global finite-Fisher-information extension of `(ρ₀, v₀)` from `Ω` to all of `ℝᵈ`. -/
lemma hadamard_tangent_bound {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0}) (hΩ_open : IsOpen Ω)
    (hgrad_cd : ContDiff ℝ ∞ (gradient r)) (C : CollarReflection d Ω r)
    {N : Set (E d)} (hN_open : IsOpen N) (hU_sub_N : C.U ⊆ N) (hclΩ_sub_N : closure Ω ⊆ N)
    {gN : E d → ℝ} (hgN_cd : ContDiffOn ℝ ∞ gN N)
    (hgN_fr : ∀ p ∈ frontier Ω, gN p = 0) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ y ∈ Ω, |gN y| ≤ Ch * (-r y) := by
  -- Pick compact tubular neighborhood of frontier Ω inside C.U
  have hK_cpt : IsCompact (frontier Ω) :=
    IsCompact.of_isClosed_subset hΩ_bdd.isCompact_closure isClosed_frontier
      frontier_subset_closure
  have hK_ne : (frontier Ω).Nonempty := by
    have : Nontrivial (E d) := nontrivial_space hd
    exact nonempty_frontier_iff.mpr
      ⟨hΩ_ne, fun h => NormedSpace.unbounded_univ ℝ (E d) (h ▸ hΩ_bdd)⟩
  obtain ⟨δh, hδh_pos, hth_U⟩ :
      ∃ δh : ℝ, 0 < δh ∧ ∀ z : E d, infDist z (frontier Ω) ≤ δh → z ∈ C.U := by
    obtain ⟨δ, hδ, hsub⟩ := hK_cpt.exists_thickening_subset_open C.hU_open C.hfr_sub_U
    refine ⟨δ / 2, half_pos hδ, fun z hz => hsub ?_⟩
    rw [Metric.mem_thickening_iff_infDist_lt hK_ne]
    exact lt_of_le_of_lt hz (half_lt_self hδ)
  set Th : Set (E d) := {z : E d | infDist z (frontier Ω) ≤ δh}
  have hTh_cpt : IsCompact Th :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_infDist_pt _) continuous_const) (C.hU_bdd.subset hth_U)
  obtain ⟨Lg, hLg⟩ := hTh_cpt.exists_bound_of_continuousOn
    ((hgN_cd.fderiv_of_isOpen hN_open (m := 0) (by simp)).continuousOn.mono
      (fun z hz => hU_sub_N (hth_U z hz)))
  set Lg' : ℝ := max Lg 0
  obtain ⟨Mr, hMr⟩ := hTh_cpt.exists_bound_of_continuousOn hgrad_cd.continuous.continuousOn
  set Mr' : ℝ := max Mr 1
  have hMr'_pos : 0 < Mr' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Near frontier Ω: for y ∈ Ω with infDist y (frontier Ω) ≤ δh/2 and -r y < τ₁,
  -- shoot along +gradient r y to hit frontier Ω within distance ≤ (-r y) / c₀
  set s_max : ℝ := δh / (2 * Mr')
  have hs_max_pos : 0 < s_max := by positivity
  have hc₀_pos : 0 < C.c₀ := C.hc₀_pos
  have hτ_pos : 0 < C.τ := C.hτ_pos
  set τ₁ : ℝ := min C.τ (C.c₀ ^ 2 * s_max / 2)
  have hτ₁_pos : 0 < τ₁ := by positivity
  -- Also shrink τ₂ ≤ τ₁ so {y ∈ Ω | -τ₂ < r y} ⊆ {infDist ≤ δh / 2}
  set Kin : Set (E d) := {y ∈ closure Ω | δh / 2 ≤ infDist y (frontier Ω)}
  have hKin_cpt : IsCompact Kin :=
    IsCompact.of_isClosed_subset hΩ_bdd.isCompact_closure
      (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt _)))
      inter_subset_left
  obtain ⟨τ₂, hτ₂_pos, hτ₂_le, hτ₂_dist⟩ :
      ∃ τ₂ : ℝ, 0 < τ₂ ∧ τ₂ ≤ τ₁ ∧
        ∀ y ∈ Ω, -τ₂ < r y → infDist y (frontier Ω) < δh / 2 := by
    by_cases hne : Kin.Nonempty
    · obtain ⟨ym, hym, hym_max⟩ := hKin_cpt.exists_isMaxOn hne hr.continuous.continuousOn
      have hrm : r ym < 0 := by
        have hyΩ : ym ∈ Ω := by
          by_contra hno
          have hymf : ym ∈ frontier Ω := by rw [hΩ_open.frontier_eq]; exact ⟨hym.1, hno⟩
          have hge0 := hym.2; rw [infDist_zero_of_mem hymf] at hge0; linarith
        rwa [hΩ] at hyΩ
      refine ⟨min τ₁ ((-r ym) / 2), lt_min hτ₁_pos (by linarith),
        min_le_left _ _, fun y hyΩ hry => ?_⟩
      have hry2 : -((-r ym) / 2) < r y :=
        lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hry
      by_contra hge
      have : r y ≤ r ym := hym_max ⟨subset_closure hyΩ, le_of_not_gt hge⟩
      linarith
    · exact ⟨τ₁, hτ₁_pos, le_rfl, fun y hyΩ _ => by
        by_contra hge; exact hne ⟨y, subset_closure hyΩ, le_of_not_gt hge⟩⟩
  -- Need uniform direction gradient: follow segment s ↦ y + s • gradient r y with u.c. gradient
  have huc := hTh_cpt.uniformContinuousOn_of_continuous hgrad_cd.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δc, hδc_pos, huc_c⟩ := huc (C.c₀ ^ 2 / (2 * Mr')) (by positivity)
  set s₁ : ℝ := min s_max (δc / (2 * Mr'))
  have hs₁_pos : 0 < s₁ := by positivity
  set τ₃ : ℝ := min τ₂ (C.c₀ ^ 2 * s₁ / 4)
  have hτ₃_pos : 0 < τ₃ := by positivity
  obtain ⟨MgN, hMgN⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    (hgN_cd.continuousOn.mono hclΩ_sub_N)
  set MgN' : ℝ := max MgN 0
  set Ch : ℝ := max (2 * Lg' * Mr' / C.c₀ ^ 2) (MgN' / τ₃)
  refine ⟨Ch, by have := C.hc₀_pos; positivity, fun y hyΩ => ?_⟩
  have hry_neg : r y < 0 := by rwa [hΩ] at hyΩ
  by_cases hnear : -τ₃ < r y
  · have hyd : infDist y (frontier Ω) < δh / 2 :=
      hτ₂_dist y hyΩ (lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans le_rfl)) hnear)
    have hyTh : y ∈ Th := le_of_lt (hyd.trans (half_lt_self hδh_pos))
    have hgy_le : ‖gradient r y‖ ≤ Mr' := (hMr y hyTh).trans (le_max_left _ _)
    have hgy_lb : C.c₀ ≤ ‖gradient r y‖ := C.hgrad_lb y (hth_U y hyTh)
    have hseg_Th : ∀ s ∈ Icc (0 : ℝ) s₁, y + s • gradient r y ∈ Th := by
      intro s hs
      change infDist _ _ ≤ δh
      have h1 : infDist (y + s • gradient r y) (frontier Ω) ≤
          infDist y (frontier Ω) + dist (y + s • gradient r y) y :=
        infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
      have h2 : s * ‖gradient r y‖ ≤ s_max * Mr' :=
        mul_le_mul (hs.2.trans (min_le_left _ _)) hgy_le (norm_nonneg _) hs_max_pos.le
      have h3 : s_max * Mr' = δh / 2 := by dsimp only [s_max]; field_simp
      linarith
    have hder_lb : ∀ s ∈ Icc (0 : ℝ) s₁,
        C.c₀ ^ 2 / 2 ≤ deriv (fun t => r (y + t • gradient r y)) s := by
      intro s hs
      have hhd : HasDerivAt (fun t => r (y + t • gradient r y))
          (inner ℝ (gradient r (y + s • gradient r y)) (gradient r y)) s := by
        have h1 : HasDerivAt (fun t => y + t • gradient r y) (gradient r y) s := by
          simpa using ((hasDerivAt_id s).smul_const (gradient r y)).const_add y
        have hc := (hr.differentiable (by simp)
          (y + s • gradient r y)).hasFDerivAt.comp_hasDerivAt s h1
        rwa [← inner_gradient_left] at hc
      rw [hhd.deriv]
      have hd_lt : dist (y + s • gradient r y) y < δc := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        have h2 : s * ‖gradient r y‖ ≤ (δc / (2 * Mr')) * Mr' :=
          mul_le_mul (hs.2.trans (min_le_right _ _)) hgy_le (norm_nonneg _) (by positivity)
        have h3 : (δc / (2 * Mr')) * Mr' = δc / 2 := by field_simp
        linarith
      have hcl : ‖gradient r (y + s • gradient r y) - gradient r y‖ <
          C.c₀ ^ 2 / (2 * Mr') := by
        simpa [dist_eq_norm] using huc_c _ (hseg_Th s hs) y hyTh hd_lt
      have herr : |inner ℝ (gradient r (y + s • gradient r y) - gradient r y)
          (gradient r y)| ≤ C.c₀ ^ 2 / 2 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hcl.le hgy_le (norm_nonneg _) (by positivity)).trans_eq
            (by field_simp))
      have hdec : inner ℝ (gradient r (y + s • gradient r y)) (gradient r y) =
          ‖gradient r y‖ ^ 2 + inner ℝ (gradient r (y + s • gradient r y) - gradient r y)
            (gradient r y) := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hc2 : C.c₀ ^ 2 ≤ ‖gradient r y‖ ^ 2 :=
        pow_le_pow_left₀ C.hc₀_pos.le hgy_lb 2
      linarith [(abs_le.mp herr).1]
    have hry_pos : 0 < -r y := by linarith
    set s_top : ℝ := 2 * (-r y) / C.c₀ ^ 2
    have hstop_pos : 0 < s_top := by positivity
    have hstop_le : s_top ≤ s₁ := by
      have : -r y < C.c₀ ^ 2 * s₁ / 4 := by
        have : τ₃ ≤ C.c₀ ^ 2 * s₁ / 4 := min_le_right _ _
        linarith
      dsimp only [s_top]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hinc : (C.c₀ ^ 2 / 2) * s_top ≤ r (y + s_top • gradient r y) - r y := by
      have hfn_cd : ContDiff ℝ ∞ (fun t : ℝ => r (y + t • gradient r y)) :=
        hr.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) s_top)
        hfn_cd.continuous.continuousOn
        (fun t _ => (hfn_cd.differentiable (by simp) t).differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact hder_lb t ⟨ht.1.le, ht.2.le.trans hstop_le⟩)
        0 (left_mem_Icc.mpr hstop_pos.le) s_top (right_mem_Icc.mpr hstop_pos.le) hstop_pos.le
      simpa using this
    have hrtop_nn : 0 ≤ r (y + s_top • gradient r y) := by
      have : (C.c₀ ^ 2 / 2) * s_top = -r y := by dsimp only [s_top]; field_simp
      linarith
    have hmem0 : (0 : ℝ) ∈ (fun t => r (y + t • gradient r y)) '' Icc 0 s_top :=
      intermediate_value_Icc hstop_pos.le
        (hr.continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousOn
        ⟨by simpa using hry_neg.le, hrtop_nn⟩
    obtain ⟨s₀, hs₀, hrs₀⟩ := hmem0
    set p := y + s₀ • gradient r y
    have hp_fr : p ∈ frontier Ω :=
      (C.hfr_eq p (hth_U p (hseg_Th s₀ ⟨hs₀.1, hs₀.2.trans hstop_le⟩))).mp hrs₀
    -- Mean value inequality along the segment from y to p inside Th
    have hseg_conv : ∀ t ∈ Icc (0 : ℝ) 1, y + (t * s₀) • gradient r y ∈ Th := fun t ht =>
      hseg_Th (t * s₀) ⟨mul_nonneg ht.1 hs₀.1,
        (mul_le_of_le_one_left hs₀.1 ht.2).trans (hs₀.2.trans hstop_le)⟩
    have hmvt : |gN p - gN y| ≤ Lg' * ‖p - y‖ := by

      -- Direct 1D MVT on t ↦ gN (y + (t * s₀) • gradient r y)
      set q : ℝ → ℝ := fun t => gN (y + (t * s₀) • gradient r y)
      have hq_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q
          ((fderiv ℝ gN (y + (t * s₀) • gradient r y)) (s₀ • gradient r y)) t := by
        intro t ht
        have hzN : y + (t * s₀) • gradient r y ∈ C.U ∪ {z | r z < -(2 * C.τ / 3)} :=
          Or.inl (hth_U _ (hseg_conv t ht))
        have h1 : HasDerivAt (fun u : ℝ => y + (u * s₀) • gradient r y)
            (s₀ • gradient r y) t := by
          have := ((hasDerivAt_id t).mul_const s₀).smul_const (gradient r y) |>.const_add y
          simpa using this
        exact ((hgN_cd.contDiffAt
          (hN_open.mem_nhds (hU_sub_N (hth_U _ (hseg_conv t ht))))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t h1
      have h1d := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := q) (C := Lg' * ‖s₀ • gradient r y‖) (s := Icc (0 : ℝ) 1)
        (fun t ht => (hq_hd t ht).differentiableAt)
        (fun t ht => by
          rw [(hq_hd t ht).deriv, Real.norm_eq_abs]
          exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            ((hLg _ (hseg_conv t ht)).trans (le_max_left _ _)) (norm_nonneg _)))
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hq0 : q 0 = gN y := by simp [q]
      have hq1 : q 1 = gN p := by simp [q, p]
      rw [hq1, hq0, Real.norm_eq_abs] at h1d
      simpa [p] using h1d
    rw [hgN_fr p hp_fr, zero_sub, abs_neg] at hmvt
    have hpy : ‖p - y‖ ≤ s_top * Mr' := by
      simp only [p, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀.1]
      exact mul_le_mul hs₀.2 hgy_le (norm_nonneg _) hstop_pos.le
    calc |gN y| ≤ Lg' * (s_top * Mr') :=
          hmvt.trans (mul_le_mul_of_nonneg_left hpy (le_max_right _ _))
      _ = (2 * Lg' * Mr' / C.c₀ ^ 2) * (-r y) := by dsimp only [s_top]; ring
      _ ≤ Ch * (-r y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have hge : τ₃ ≤ -r y := by linarith
    have hgb : |gN y| ≤ MgN' := (le_of_eq (Real.norm_eq_abs _).symm).trans
      ((hMgN y (subset_closure hyΩ)).trans (le_max_left MgN 0))
    calc |gN y| ≤ MgN' := hgb
      _ = (MgN' / τ₃) * τ₃ := by field_simp
      _ ≤ (MgN' / τ₃) * (-r y) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ Ch * (-r y) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

lemma ibp_tangent_vectorField {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0}) (hΩ_open : IsOpen Ω)
    (hgrad_cd : ContDiff ℝ ∞ (gradient r)) (C : CollarReflection d Ω r)
    {ρ₀ : E d → ℝ} {v₀ : E d → E d}
    (hρ_nn : ∀ x, 0 ≤ ρ₀ x) (hρ_int : Integrable ρ₀)
    (hρv_int : Integrable (fun x => ρ₀ x • v₀ x))
    (hlog : OMA.S_mo_503733.hasLogDerivative Ω ρ₀ v₀)
    {N : Set (E d)} (hN_open : IsOpen N) (hU_sub_N : C.U ⊆ N) (hclΩ_sub_N : closure Ω ⊆ N)
    {W : E d → E d} (hW_cd : ContDiffOn ℝ ∞ W N)
    (hgN_fr : ∀ p ∈ frontier Ω, inner ℝ (W p) (gradient r p) = 0) :
    (∫ y in Ω, ρ₀ y * vecDiv W y) + (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (W y)) = 0 := by
  set gN : E d → ℝ := fun y => inner ℝ (W y) (gradient r y)
  have hgN_cd : ContDiffOn ℝ ∞ gN N := hW_cd.inner ℝ hgrad_cd.contDiffOn
  obtain ⟨Ch, hCh_nn, hCh⟩ := hadamard_tangent_bound hd hΩ_ne hΩ_bdd hr hΩ hΩ_open hgrad_cd C
    hN_open hU_sub_N hclΩ_sub_N hgN_cd hgN_fr
  -- Approximate W inside Ω by θ_k * W where θ_k(y) = smoothTransition (-(k+1) * r y - 1) on Ω
  obtain ⟨Mst, hMst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff :
      ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)).continuousOn
  set Kst : ℝ := max Mst 0
  have hst'_le : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ Kst := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [← Real.norm_eq_abs]; exact (hMst s hs).trans (le_max_left Mst 0)
    · have h0 : deriv Real.smoothTransition s = 0 := by
        by_cases h1 : s < 0
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
            filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds h1] with u hu
            exact Real.smoothTransition.zero_of_nonpos hu.le
          rw [hev.deriv_eq, deriv_const]
        · have h2 : 1 < s := by
            by_contra hle; exact hs ⟨le_of_not_gt h1, le_of_not_gt hle⟩
          have hev : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
            filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds h2] with u hu
            exact Real.smoothTransition.one_of_one_le hu.le
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _
  have hst'_zero : ∀ s : ℝ, 2 < s → deriv Real.smoothTransition (s - 1) = 0 := fun s hs => by
    have hev : Real.smoothTransition =ᶠ[𝓝 (s - 1)] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds
        (show (1 : ℝ) < s - 1 by linarith)] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    rw [hev.deriv_eq, deriv_const]
  let θ : ℕ → E d → ℝ := fun k y =>
    if y ∈ Ω then Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) else 0
  have hθ_cd : ∀ k, ContDiff ℝ ∞ (θ k) := fun k => by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    by_cases hy : y ∈ Ω
    · have hev : θ k =ᶠ[𝓝 y]
          (fun z => Real.smoothTransition (-((k : ℝ) + 1) * r z - 1)) := by
        filter_upwards [hΩ_open.mem_nhds hy] with z hz; simp [θ, if_pos hz]
      exact ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hr).sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
    · have hry : 0 ≤ r y := by rw [hΩ] at hy; exact le_of_not_gt hy
      have hlt : -(1 / ((k : ℝ) + 1)) < r y := lt_of_lt_of_le (neg_neg_of_pos (by positivity)) hry
      have hev : θ k =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const hr.continuous).mem_nhds hlt] with z hz
        by_cases hzΩ : z ∈ Ω
        · simp only [θ, if_pos hzΩ]
          refine Real.smoothTransition.zero_of_nonpos ?_
          have := mul_lt_mul_of_pos_left hz hk_pos
          rw [mul_neg, mul_one_div_cancel hk_pos.ne'] at this
          linarith
        · simp [θ, if_neg hzΩ]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hθ_supp : ∀ k, IsCompact (tsupport (θ k)) ∧ tsupport (θ k) ⊆ Ω := fun k => by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set Sk : Set (E d) := {y ∈ closure Ω | r y ≤ -(1 / ((k : ℝ) + 1))}
    have hSk_closed : IsClosed Sk :=
      isClosed_closure.inter (isClosed_le hr.continuous continuous_const)
    have hSk_cpt : IsCompact Sk :=
      IsCompact.of_isClosed_subset hΩ_bdd.isCompact_closure hSk_closed inter_subset_left
    have hSk_Ω : Sk ⊆ Ω := fun y hy => by
      rw [hΩ]; exact lt_of_le_of_lt hy.2 (neg_neg_of_pos (by positivity))
    have hsub : tsupport (θ k) ⊆ Sk := by
      refine closure_minimal (fun y hy => ?_) hSk_closed
      rw [Function.mem_support] at hy
      by_cases hyΩ : y ∈ Ω
      · refine ⟨subset_closure hyΩ, ?_⟩
        by_contra hnot
        rw [not_le] at hnot
        apply hy
        simp only [θ, if_pos hyΩ]
        refine Real.smoothTransition.zero_of_nonpos ?_
        have := mul_lt_mul_of_pos_left hnot hk_pos
        rw [mul_neg, mul_one_div_cancel hk_pos.ne'] at this
        linarith
      · exact False.elim (hy (by simp [θ, if_neg hyΩ]))
    exact ⟨IsCompact.of_isClosed_subset hSk_cpt (isClosed_tsupport _) hsub, hsub.trans hSk_Ω⟩
  -- Apply hlog.2 to each φ_{k,i}(y) = θ k y * inner ℝ (W y) (stdBasis d i) and sum over i
  have hk_id : ∀ k : ℕ,
      (∫ y in Ω, ρ₀ y * (θ k y * vecDiv W y -
        ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y)) +
      (∫ y in Ω, ρ₀ y * (θ k y * inner ℝ (v₀ y) (W y))) = 0 := by
    intro k
    have hcoord : ∀ i : Fin d,
        (∫ y in Ω, ρ₀ y * (θ k y *
          (fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y) (stdBasis d i) +
          inner ℝ (W y) (stdBasis d i) * (fderiv ℝ (θ k) y) (stdBasis d i))) =
        -(∫ y in Ω, ρ₀ y * (θ k y * inner ℝ (W y) (stdBasis d i) *
          inner ℝ (v₀ y) (stdBasis d i))) := by
      intro i
      set φki : E d → ℝ := fun z => θ k z * inner ℝ (W z) (stdBasis d i)
      have hφki_cd : ContDiff ℝ ∞ φki := by
        refine contDiff_iff_contDiffAt.mpr fun z => ?_
        by_cases hz : z ∈ Ω
        · exact (hθ_cd k).contDiffAt.mul ((hW_cd.contDiffAt
            (hN_open.mem_nhds (hclΩ_sub_N (subset_closure hz)))).inner ℝ
            contDiffAt_const)
        · have hz' : z ∉ tsupport (θ k) := fun hm => hz ((hθ_supp k).2 hm)
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport (θ k)).isOpen_compl.mem_nhds hz'] with w hw
          simp [φki, image_eq_zero_of_notMem_tsupport hw]
      have hφki_sub : tsupport φki ⊆ tsupport (θ k) :=
        closure_minimal (fun z hz => subset_tsupport _ (left_ne_zero_of_mul hz))
          (isClosed_tsupport _)
      have hφki_cpt : IsCompact (tsupport φki) :=
        IsCompact.of_isClosed_subset (hθ_supp k).1 (isClosed_tsupport _) hφki_sub
      have hid := hlog.2 φki hφki_cd hφki_cpt (hφki_sub.trans (hθ_supp k).2) (stdBasis d i)
      have hL : (∫ y in Ω, ρ₀ y * (fderiv ℝ φki y) (stdBasis d i)) =
          ∫ y in Ω, ρ₀ y * (θ k y *
            (fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y) (stdBasis d i) +
            inner ℝ (W y) (stdBasis d i) * (fderiv ℝ (θ k) y) (stdBasis d i)) := by
        refine setIntegral_congr_fun hΩ_open.measurableSet fun y hy => ?_
        have hd1 := ((hθ_cd k).differentiable (by simp) y).hasFDerivAt
        have hd2 := (((hW_cd.contDiffAt (hN_open.mem_nhds
          (hclΩ_sub_N (subset_closure hy)))).differentiableAt (by simp)).inner ℝ
            (differentiableAt_const (stdBasis d i))).hasFDerivAt
        have hmul : HasFDerivAt φki
            (θ k y • fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y +
              inner ℝ (W y) (stdBasis d i) • fderiv ℝ (θ k) y) y := hd1.mul hd2
        rw [hmul.fderiv]; simp
      have hR : (∫ y in Ω, φki y * ρ₀ y * inner ℝ (v₀ y) (stdBasis d i)) =
          ∫ y in Ω, ρ₀ y * (θ k y * inner ℝ (W y) (stdBasis d i) *
            inner ℝ (v₀ y) (stdBasis d i)) :=
        setIntegral_congr_fun hΩ_open.measurableSet fun y _ => by dsimp only [φki]; ring
      rw [← hL, ← hR, hid]
    have hθ_fd : ∀ y ∈ Ω, (fderiv ℝ (θ k) y) (W y) =
        -((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y := by
      intro y hy
      have hev : θ k =ᶠ[𝓝 y]
          (fun z => Real.smoothTransition (-((k : ℝ) + 1) * r z - 1)) := by
        filter_upwards [hΩ_open.mem_nhds hy] with z hz; simp [θ, if_pos hz]
      have h1 := ((Real.smoothTransition.contDiff :
        ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)
        (-((k : ℝ) + 1) * r y - 1)).hasDerivAt
      have h2 : HasFDerivAt (fun z => -((k : ℝ) + 1) * r z - 1)
          ((-((k : ℝ) + 1)) • fderiv ℝ r y) y := by
        simpa using ((hr.differentiable (by simp) y).hasFDerivAt.const_mul
          (-((k : ℝ) + 1))).sub_const 1
      have hcomp := h1.comp_hasFDerivAt y h2
      change HasFDerivAt (fun z => Real.smoothTransition (-((k : ℝ) + 1) * r z - 1)) _ y at hcomp
      rw [hev.fderiv_eq, hcomp.fderiv]
      simp only [smul_apply, smul_eq_mul, ← inner_gradient_left, gN, real_inner_comm (W y)]
      ring
    have hiL : ∀ i : Fin d, IntegrableOn (fun y => ρ₀ y * (θ k y *
        (fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y) (stdBasis d i) +
        inner ℝ (W y) (stdBasis d i) * (fderiv ℝ (θ k) y) (stdBasis d i))) Ω := by
      intro i
      have hci : ContinuousOn (fun y => θ k y *
          (fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y) (stdBasis d i) +
          inner ℝ (W y) (stdBasis d i) * (fderiv ℝ (θ k) y) (stdBasis d i)) (closure Ω) := by
        have hWi : ContDiffOn ℝ ∞ (fun z => inner ℝ (W z) (stdBasis d i)) _ :=
          hW_cd.inner ℝ contDiffOn_const
        refine ((hθ_cd k).continuous.continuousOn.mul
          (((ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.comp_continuousOn
            (hWi.fderiv_of_isOpen hN_open (m := 0) (by simp)).continuousOn).mono
              hclΩ_sub_N)).add ?_
        exact (hWi.continuousOn.mono hclΩ_sub_N).mul
          (((ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.comp
            ((hθ_cd k).continuous_fderiv (by simp))).continuousOn)
      obtain ⟨M0, hM0⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hci
      refine Integrable.mono' (hρ_int.integrableOn.const_mul (max M0 0))
        (hρ_int.integrableOn.aestronglyMeasurable.mul
          ((hci.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)) ?_
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_of_eq (Real.norm_eq_abs _).symm).trans
          ((hM0 y (subset_closure hy)).trans (le_max_left M0 0)))
        (hρ_nn y)
    have hiR : ∀ i : Fin d, IntegrableOn (fun y => ρ₀ y * (θ k y *
        inner ℝ (W y) (stdBasis d i) * inner ℝ (v₀ y) (stdBasis d i))) Ω := by
      intro i
      have hci : ContinuousOn (fun y => θ k y * inner ℝ (W y) (stdBasis d i)) (closure Ω) :=
        (hθ_cd k).continuous.continuousOn.mul
          ((hW_cd.continuousOn.inner continuousOn_const).mono hclΩ_sub_N)
      obtain ⟨M0, hM0⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hci
      have heq : ∀ y, ρ₀ y * (θ k y * inner ℝ (W y) (stdBasis d i) *
          inner ℝ (v₀ y) (stdBasis d i)) =
          (θ k y * inner ℝ (W y) (stdBasis d i)) *
            inner ℝ (ρ₀ y • v₀ y) (stdBasis d i) := fun y => by
        rw [inner_smul_left, conj_trivial]; ring
      simp_rw [heq]
      refine Integrable.mono' (hρv_int.integrableOn.norm.const_mul (max M0 0))
        (((hci.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet).mul
          (hρv_int.integrableOn.aestronglyMeasurable.inner aestronglyMeasurable_const)) ?_
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      have hb : ‖stdBasis d i‖ = 1 := by simp [stdBasis]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        ((le_of_eq (Real.norm_eq_abs _).symm).trans
          ((hM0 y (subset_closure hy)).trans (le_max_left M0 0)))
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [hb, mul_one]))
        (abs_nonneg _) (le_max_right _ _)
    have hsumL : (∫ y in Ω, ρ₀ y * (θ k y * vecDiv W y -
        ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y)) =
        ∑ i : Fin d, ∫ y in Ω, ρ₀ y * (θ k y *
          (fderiv ℝ (fun z => inner ℝ (W z) (stdBasis d i)) y) (stdBasis d i) +
          inner ℝ (W y) (stdBasis d i) * (fderiv ℝ (θ k) y) (stdBasis d i)) := by
      rw [← integral_finsetSum _ fun i _ => hiL i]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun y hy => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← fderiv_eq_sum_stdBasis ((hθ_cd k).differentiable (by simp) y), hθ_fd y hy]
      unfold vecDiv; ring
    have hsumR : (∫ y in Ω, ρ₀ y * (θ k y * inner ℝ (v₀ y) (W y))) =
        ∑ i : Fin d, ∫ y in Ω, ρ₀ y * (θ k y *
          inner ℝ (W y) (stdBasis d i) * inner ℝ (v₀ y) (stdBasis d i)) := by
      rw [← integral_finsetSum _ fun i _ => hiR i]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ => ?_
      have hparseval : inner ℝ (v₀ y) (W y) =
          ∑ i : Fin d, inner ℝ (W y) (stdBasis d i) * inner ℝ (v₀ y) (stdBasis d i) := by
        have hWexp : W y = ∑ i : Fin d, inner ℝ (W y) (stdBasis d i) • stdBasis d i := by
          simpa [stdBasis, real_inner_comm] using
            ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (W y)).symm
        conv_lhs => rw [hWexp]
        rw [inner_sum]; congr 1; ext i; rw [inner_smul_right]
      rw [hparseval, Finset.mul_sum, Finset.mul_sum]
      congr 1; ext i; ring
    rw [hsumL, hsumR, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [hcoord i, neg_add_cancel]
  -- Pass to the limit k → ∞ by dominated convergence (boundary term ≤ 2 * Kst * Ch * ρ₀ and → 0!)
  have hdivW_cont : ContinuousOn (vecDiv W) (closure Ω) := by
    refine (continuousOn_finsetSum _ fun i _ => ?_).mono hclΩ_sub_N
    have hWi : ContDiffOn ℝ ∞ (fun z => inner ℝ (W z) (stdBasis d i)) _ :=
      hW_cd.inner ℝ contDiffOn_const
    exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.comp_continuousOn
      (hWi.fderiv_of_isOpen hN_open (m := 0) (by simp)).continuousOn
  obtain ⟨MdW, hMdW⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hdivW_cont
  obtain ⟨MW, hMW⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    (hW_cd.continuousOn.mono hclΩ_sub_N)
  set MdW' : ℝ := max MdW 0
  set MW' : ℝ := max MW 0
  have hθ_tend : ∀ y ∈ Ω, Tendsto (fun k : ℕ => θ k y) atTop (𝓝 1) := by
    intro y hy
    have hry : 0 < -r y := neg_pos.mpr (by rwa [hΩ] at hy)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (-r y))
    filter_upwards [eventually_ge_atTop N] with k hk
    simp only [θ, if_pos hy]
    symm
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 2 / (-r y) < (k : ℝ) + 1 :=
      hN.trans (lt_of_le_of_lt (Nat.cast_le.mpr hk) (lt_add_one _))
    have h2 := (div_lt_iff₀ hry).mp h1
    linarith
  have hbdy_tend : ∀ y ∈ Ω, Tendsto (fun k : ℕ =>
      ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y)
      atTop (𝓝 0) := by
    intro y hy
    have hry : 0 < -r y := neg_pos.mpr (by rwa [hΩ] at hy)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (-r y))
    filter_upwards [eventually_ge_atTop N] with k hk
    have h1 : 2 < ((k : ℝ) + 1) * (-r y) :=
      (div_lt_iff₀ hry).mp
        (hN.trans (lt_of_le_of_lt (Nat.cast_le.mpr hk) (lt_add_one _)))
    have h0 : deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) = 0 := by
      rw [show -((k : ℝ) + 1) * r y = ((k : ℝ) + 1) * (-r y) by ring]
      exact hst'_zero _ h1
    simp only [h0, mul_zero, zero_mul]
  have hbdy_bound : ∀ (k : ℕ), ∀ y ∈ Ω,
      |((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y| ≤
        2 * Kst * Ch := by
    intro k y hy
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    by_cases hle : ((k : ℝ) + 1) * (-r y) ≤ 2
    · rw [abs_mul, abs_mul, abs_of_pos hk_pos]
      calc ((k : ℝ) + 1) * |deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1)| * |gN y|
          ≤ ((k : ℝ) + 1) * Kst * (Ch * (-r y)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hst'_le _) hk_pos.le) (hCh y hy)
              (abs_nonneg _) (by positivity)
        _ = Kst * Ch * (((k : ℝ) + 1) * (-r y)) := by ring
        _ ≤ Kst * Ch * 2 := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * Kst * Ch := by ring
    · rw [not_le] at hle
      have h0 : deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) = 0 := by
        rw [show -((k : ℝ) + 1) * r y = ((k : ℝ) + 1) * (-r y) by ring]
        exact hst'_zero _ hle
      rw [h0, mul_zero, zero_mul, abs_zero]
      positivity
  have hlim1 : Tendsto (fun k : ℕ => ∫ y in Ω, ρ₀ y * (θ k y * vecDiv W y -
      ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y))
      atTop (𝓝 (∫ y in Ω, ρ₀ y * vecDiv W y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (MdW' + 2 * Kst * Ch) * ρ₀ y) ?_
      (hρ_int.integrableOn.const_mul _) ?_ ?_
    · intro k
      have hc : ContinuousOn (fun y => θ k y * vecDiv W y -
          ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r y - 1) * gN y) Ω :=
        ((hθ_cd k).continuous.continuousOn.mul (hdivW_cont.mono subset_closure)).sub
          ((continuous_const.mul
            (((Real.smoothTransition.contDiff :
              ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)).comp
              ((continuous_const.mul hr.continuous).sub continuous_const))).continuousOn.mul
                (hgN_cd.continuousOn.mono (subset_closure.trans hclΩ_sub_N)))
      exact hρ_int.integrableOn.aestronglyMeasurable.mul
        (hc.aestronglyMeasurable hΩ_open.measurableSet)
    · intro k
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y), mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ (hbdy_bound k y hy)))
        (hρ_nn y)
      rw [abs_mul]
      have hθ1 : |θ k y| ≤ 1 := by
        simp only [θ, if_pos hy]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hd1 : |vecDiv W y| ≤ MdW' :=
        (le_of_eq (Real.norm_eq_abs _).symm).trans
          ((hMdW y (subset_closure hy)).trans (le_max_left MdW 0))
      exact (mul_le_mul hθ1 hd1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      have ht := ((hθ_tend y hy).mul (tendsto_const_nhds (x := vecDiv W y))).sub (hbdy_tend y hy)
      rw [one_mul, sub_zero] at ht
      exact tendsto_const_nhds.mul ht
  have hlim2 : Tendsto (fun k : ℕ => ∫ y in Ω, ρ₀ y * (θ k y * inner ℝ (v₀ y) (W y)))
      atTop (𝓝 (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (W y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => MW' * ‖ρ₀ y • v₀ y‖) ?_
      (hρv_int.integrableOn.norm.const_mul _) ?_ ?_
    · intro k
      have heq : EqOn (fun y => ρ₀ y * (θ k y * inner ℝ (v₀ y) (W y)))
          (fun y => θ k y * inner ℝ (ρ₀ y • v₀ y) (W y)) Ω := fun y _ => by
        dsimp only; rw [inner_smul_left, conj_trivial]; ring
      exact (((hθ_cd k).continuous.continuousOn.aestronglyMeasurable hΩ_open.measurableSet).mul
        (hρv_int.integrableOn.aestronglyMeasurable.inner
          ((hW_cd.continuousOn.mono (subset_closure.trans hclΩ_sub_N)).aestronglyMeasurable
            hΩ_open.measurableSet))).congr
        (ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => (heq hy).symm)
    · intro k
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      have heq : ρ₀ y * (θ k y * inner ℝ (v₀ y) (W y)) =
          θ k y * inner ℝ (ρ₀ y • v₀ y) (W y) := by
        rw [inner_smul_left, conj_trivial]; ring
      rw [heq, Real.norm_eq_abs, abs_mul]
      have hθ1 : |θ k y| ≤ 1 := by
        simp only [θ, if_pos hy, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hW1 : ‖W y‖ ≤ MW' := (hMW y (subset_closure hy)).trans (le_max_left _ _)
      calc |θ k y| * |inner ℝ (ρ₀ y • v₀ y) (W y)|
          ≤ 1 * (‖ρ₀ y • v₀ y‖ * MW') :=
            mul_le_mul hθ1 ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hW1 (norm_nonneg _))) (abs_nonneg _) zero_le_one
        _ = MW' * ‖ρ₀ y • v₀ y‖ := by ring
    · refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      have ht := (hθ_tend y hy).mul (tendsto_const_nhds (x := inner ℝ (v₀ y) (W y)))
      rw [one_mul] at ht
      exact tendsto_const_nhds.mul ht
  have hlim_sum := hlim1.add hlim2
  simp_rw [hk_id] at hlim_sum
  exact tendsto_nhds_unique hlim_sum tendsto_const_nhds

lemma extension_weak_grad {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0}) (hΩ_open : IsOpen Ω)
    (hgrad_cd : ContDiff ℝ ∞ (gradient r)) (C : CollarReflection d Ω r)
    (hΩ_disj : Disjoint Ω C.Vplus) (hVp_eq : C.Vplus = C.ψ '' C.Vminus)
    (hVm_sub_U : C.Vminus ⊆ C.U)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_one : ∀ t : ℝ, t ≤ C.τ / 3 → χ t = 1)
    (hχ_zero : ∀ t : ℝ, 2 * C.τ / 3 ≤ t → χ t = 0)
    {σ : E d → E d} (hσ_ψ : ∀ y ∈ C.Vminus, σ (C.ψ y) = y)
    {ρ₀ : E d → ℝ} {v₀ : E d → E d}
    (hρ_nn : ∀ x, 0 ≤ ρ₀ x) (hρ_int : Integrable ρ₀)
    (hρv_int : Integrable (fun x => ρ₀ x • v₀ x))
    (hlog : OMA.S_mo_503733.hasLogDerivative Ω ρ₀ v₀)
    {ρt : E d → ℝ} {vt : E d → E d}
    (hρt_Ω : ∀ x ∈ Ω, ρt x = ρ₀ x ∧ vt x = v₀ x)
    (hρt_Vp : ∀ x ∈ C.Vplus, ρt x = χ (r x) ^ 2 * ρ₀ (σ x))
    (hvt_Vp : ∀ x ∈ C.Vplus, ρt x • vt x = ρ₀ (σ x) •
      (χ (r x) ^ 2 • (C.A (σ x)).adjoint (v₀ (σ x)) +
        (2 * χ (r x) * deriv χ (r x)) • gradient r x))
    (hρt_out : ∀ x, x ∉ Ω → x ∉ C.Vplus → ρt x = 0)
    (hρt_int : Integrable ρt) (hρtvt_int : Integrable (fun x => ρt x • vt x))
    (φ : E d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : IsCompact (tsupport φ)) (e : E d) :
    (∫ x, ρt x * (fderiv ℝ φ x) e) = -(∫ x, φ x * inner ℝ (ρt x • vt x) e) := by
  have hτ_pos : 0 < C.τ := C.hτ_pos
  set Jψ : E d → ℝ := fun y => |(fderiv ℝ C.ψ y).det|
  have hdet_cd : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ C.ψ z).det) C.U :=
    (contDiff_clm_det d).comp_contDiffOn
      (C.hψ_cd.fderiv_of_isOpen C.hU_open (by simp))
  have hJ_cd : ContDiffOn ℝ ∞ Jψ C.U := by
    intro y hy
    rcases lt_or_gt_of_ne (C.hdet_ne y hy) with hlt | hgt
    · have hev : Jψ =ᶠ[𝓝 y] (fun z => -(fderiv ℝ C.ψ z).det) := by
        filter_upwards [(hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).continuousAt.eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)] with z hz
        exact abs_of_neg hz
      exact ((hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).neg.congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : Jψ =ᶠ[𝓝 y] (fun z => (fderiv ℝ C.ψ z).det) := by
        filter_upwards [(hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).continuousAt.eventually
          (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)] with z hz
        exact abs_of_pos hz
      exact ((hdet_cd.contDiffAt (C.hU_open.mem_nhds hy)).congr_of_eventuallyEq
        hev).contDiffWithinAt
  -- Smooth reflected vector field W on an open neighborhood Ω ∪ C.U of closure Ω
  let Wref : E d → E d := fun y =>
    if y ∈ C.U then (χ (-r y) ^ 2 * φ (C.ψ y) * Jψ y) • C.A y e else 0
  let W : E d → E d := fun y => φ y • e + Wref y
  have hN_open : IsOpen (C.U ∪ {y : E d | r y < -(2 * C.τ / 3)}) :=
    C.hU_open.union (isOpen_lt hr.continuous continuous_const)
  have hclΩ_sub_N : closure Ω ⊆ C.U ∪ {y : E d | r y < -(2 * C.τ / 3)} := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · by_cases hr1 : -C.τ < r y
      · exact Or.inl (hVm_sub_U (by rw [C.hVm_def]; exact ⟨hyΩ, hr1⟩))
      · exact Or.inr (by change r y < _; linarith)
    · exact Or.inl (C.hfr_sub_U (by rw [hΩ_open.frontier_eq]; exact ⟨hy, hyΩ⟩))
  have hWref_zero : ∀ y : E d, r y < -(2 * C.τ / 3) → Wref y = 0 := fun y hy => by
    have hc0 : χ (-r y) = 0 := hχ_zero (-r y) (by linarith)
    by_cases hyU : y ∈ C.U <;> simp [Wref, hyU, hc0]
  have hWref_cd : ContDiffOn ℝ ∞ Wref (C.U ∪ {y : E d | r y < -(2 * C.τ / 3)}) := by
    intro y hy
    rcases hy with hyU | hyr
    · have hcdU : ContDiffOn ℝ ∞ (fun z => (χ (-r z) ^ 2 * φ (C.ψ z) * Jψ z) • C.A z e) C.U :=
        ((((hχ_cd.comp hr.neg).pow 2).contDiffOn.mul
          (hφ.comp_contDiffOn C.hψ_cd)).mul hJ_cd).smul
            ((ContinuousLinearMap.apply ℝ (E d) e).contDiff.comp_contDiffOn C.hA_cd)
      have hev : Wref =ᶠ[𝓝 y] (fun z => (χ (-r z) ^ 2 * φ (C.ψ z) * Jψ z) • C.A z e) := by
        filter_upwards [C.hU_open.mem_nhds hyU] with z hz
        simp [Wref, if_pos hz]
      exact ((hcdU.contDiffAt (C.hU_open.mem_nhds hyU)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · have hev : Wref =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt hr.continuous continuous_const).mem_nhds hyr] with z hz
        exact hWref_zero z hz
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hW_cd : ContDiffOn ℝ ∞ W (C.U ∪ {y : E d | r y < -(2 * C.τ / 3)}) :=
    (hφ.contDiffOn.smul contDiffOn_const).add hWref_cd
  -- Compute vecDiv W on Ω using Piola identity
  have hdiv_Wref : ∀ y ∈ C.U,
      vecDiv Wref y = Jψ y * (χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e +
        2 * χ (-r y) * deriv χ (-r y) * φ (C.ψ y) * (fderiv ℝ r (C.ψ y)) e) := by
    intro y hy
    set a : E d → ℝ := fun z => χ (-r z) ^ 2 * φ (C.ψ z)
    set X : E d → E d := fun z => Jψ z • C.A z e
    have hev : Wref =ᶠ[𝓝 y] (fun z => a z • X z) := by
      filter_upwards [C.hU_open.mem_nhds hy] with z hz
      simp [Wref, if_pos hz, a, X, smul_smul, mul_assoc]
    have hdiv_eq : vecDiv Wref y = vecDiv (fun z => a z • X z) y := by
      unfold vecDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      have hevi : (fun z => inner ℝ (Wref z) (stdBasis d i)) =ᶠ[𝓝 y]
          (fun z => inner ℝ (a z • X z) (stdBasis d i)) :=
        hev.mono fun z hz => by dsimp only; rw [hz]
      rw [hevi.fderiv_eq]
    rw [hdiv_eq]
    have hψ_hd : HasFDerivAt C.ψ (fderiv ℝ C.ψ y) y :=
      ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hχ2_hd : HasFDerivAt (fun z => χ (-r z) ^ 2)
        ((2 * χ (-r y) * deriv χ (-r y)) • (-fderiv ℝ r y)) y := by
      have h1 : HasDerivAt (fun s : ℝ => χ s ^ 2) (2 * χ (-r y) * deriv χ (-r y)) (-r y) := by
        have hp := ((hχ_cd.differentiable (by simp) (-r y)).hasDerivAt).pow 2
        have heq : ((2 : ℕ) : ℝ) * χ (-r y) ^ (2 - 1) * deriv χ (-r y) =
            2 * χ (-r y) * deriv χ (-r y) := by norm_num
        rwa [heq] at hp
      have h2 : HasFDerivAt (fun z => -r z) (-fderiv ℝ r y) y :=
        (hr.differentiable (by simp) y).hasFDerivAt.neg
      exact h1.comp_hasFDerivAt y h2
    have hφψ_hd : HasFDerivAt (fun z => φ (C.ψ z))
        ((fderiv ℝ φ (C.ψ y)).comp (fderiv ℝ C.ψ y)) y :=
      ((hφ.differentiable (by simp) (C.ψ y)).hasFDerivAt).comp y hψ_hd
    have ha_hd := hχ2_hd.mul hφψ_hd
    change HasFDerivAt a _ y at ha_hd
    have hX_diff : DifferentiableAt ℝ X y :=
      ((hJ_cd.smul ((ContinuousLinearMap.apply ℝ (E d) e).contDiff.comp_contDiffOn
        C.hA_cd)).contDiffAt (C.hU_open.mem_nhds hy)).differentiableAt (by simp)
    rw [vecDiv_smul ha_hd.differentiableAt hX_diff, collar_piola C e y hy, mul_zero, add_zero,
      ha_hd.fderiv]
    have hAe : (fderiv ℝ C.ψ y) (C.A y e) = e := by
      simpa using congr_arg (fun L : E d →L[ℝ] E d => L e) (C.hA_right y hy)
    have hrAe : -(fderiv ℝ r y) (C.A y e) = (fderiv ℝ r (C.ψ y)) e := by
      have hrev : (r ∘ C.ψ) =ᶠ[𝓝 y] (fun z => -r z) := by
        filter_upwards [C.hU_open.mem_nhds hy] with z hz
        exact C.hψ_r z hz
      have h1 : HasFDerivAt (r ∘ C.ψ) ((fderiv ℝ r (C.ψ y)).comp (fderiv ℝ C.ψ y)) y :=
        ((hr.differentiable (by simp) (C.ψ y)).hasFDerivAt).comp y hψ_hd
      have h2 : HasFDerivAt (r ∘ C.ψ) (-fderiv ℝ r y) y :=
        (hr.differentiable (by simp) y).hasFDerivAt.neg.congr_of_eventuallyEq hrev
      have h3 := congr_arg (fun L : E d →L[ℝ] ℝ => L (C.A y e)) (h1.unique h2)
      simp only [comp_apply, hAe, neg_apply] at h3
      exact h3.symm
    simp only [X, map_smul, add_apply, smul_apply, comp_apply, hAe, neg_apply, smul_eq_mul]
    rw [show 2 * χ (-r y) * deriv χ (-r y) * -(fderiv ℝ r y) (C.A y e) =
        2 * χ (-r y) * deriv χ (-r y) * (-(fderiv ℝ r y) (C.A y e)) by ring, hrAe]
    ring
  have hdiv_W : ∀ y ∈ Ω, vecDiv W y = (fderiv ℝ φ y) e + vecDiv Wref y := by
    intro y hy
    have hyN : y ∈ C.U ∪ {z : E d | r z < -(2 * C.τ / 3)} := hclΩ_sub_N (subset_closure hy)
    have h1 : vecDiv (fun z => φ z • e) y = (fderiv ℝ φ y) e := by
      have := vecDiv_smul (hφ.differentiable (by simp) y) (differentiableAt_const e)
      have h0 : vecDiv (fun _ : E d => e) y = 0 := by
        unfold vecDiv; simp
      rw [this, h0, mul_zero, add_zero]
    unfold vecDiv at h1 ⊢
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [W, inner_add_left]
    have hd1 : DifferentiableAt ℝ (fun z => inner ℝ (φ z • e) (stdBasis d i)) y :=
      ((hφ.differentiable (by simp) y).smul (differentiableAt_const e)).inner ℝ
        (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun z => inner ℝ (Wref z) (stdBasis d i)) y :=
      ((hWref_cd.contDiffAt (hN_open.mem_nhds hyN)).differentiableAt (by simp)).inner ℝ
        (differentiableAt_const _)
    have hadd : HasFDerivAt (fun z =>
        inner ℝ (φ z • e) (stdBasis d i) + inner ℝ (Wref z) (stdBasis d i))
        (fderiv ℝ (fun z => inner ℝ (φ z • e) (stdBasis d i)) y +
          fderiv ℝ (fun z => inner ℝ (Wref z) (stdBasis d i)) y) y :=
      hd1.hasFDerivAt.add hd2.hasFDerivAt
    rw [hadd.fderiv]; rfl
  -- Reduce the global identity to ∫_{Ω} ρ₀ * vecDiv W = - ∫_{Ω} ρ₀ * ⟨v₀, W⟩
  have hred : (∫ x, ρt x * (fderiv ℝ φ x) e) + (∫ x, φ x * inner ℝ (ρt x • vt x) e) =
      (∫ y in Ω, ρ₀ y * vecDiv W y) + (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (W y)) := by
    have hsplit_eq : ∀ g : E d → ℝ, Integrable g →
        (∀ x, x ∉ Ω → x ∉ C.Vplus → g x = 0) →
        ∫ x, g x = (∫ x in Ω, g x) + (∫ x in C.Vplus, g x) := by
      intro g hg hout
      rw [← setIntegral_union hΩ_disj C.hVp_open.measurableSet hg.integrableOn hg.integrableOn]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hout x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
    obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hφ_bdd : ∀ x, |φ x| ≤ max Mφ 0 := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [← Real.norm_eq_abs]; exact (hMφ x hx).trans (le_max_left Mφ 0)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨Mdφ, hMdφ⟩ := hφ_cpt.exists_bound_of_continuousOn
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hφ.continuous_fderiv (by simp))).continuousOn)
    have hdφ_bdd : ∀ x, |(fderiv ℝ φ x) e| ≤ max Mdφ 0 := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [← Real.norm_eq_abs]; exact (hMdφ x hx).trans (le_max_left Mdφ 0)
      · have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hx,
            fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        rw [hev.fderiv_eq]; simp
    have hg1_int : Integrable (fun x => ρt x * (fderiv ℝ φ x) e) := by
      refine Integrable.mono' (hρt_int.abs.const_mul (max Mdφ 0))
        (hρt_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
            (hφ.continuous_fderiv (by simp))).aestronglyMeasurable))
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdφ_bdd x) (abs_nonneg _)
    have hg2_int : Integrable (fun x => φ x * inner ℝ (ρt x • vt x) e) := by
      refine Integrable.mono' (hρtvt_int.norm.const_mul (max Mφ 0 * ‖e‖))
        (hφ.continuous.aestronglyMeasurable.mul
          (hρtvt_int.aestronglyMeasurable.inner aestronglyMeasurable_const))
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ x| * |inner ℝ (ρt x • vt x) e|
          ≤ max Mφ 0 * (‖ρt x • vt x‖ * ‖e‖) :=
            mul_le_mul (hφ_bdd x) (abs_real_inner_le_norm _ _) (abs_nonneg _) (le_max_right _ _)
        _ = max Mφ 0 * ‖e‖ * ‖ρt x • vt x‖ := by ring
    rw [hsplit_eq _ hg1_int (fun x h1 h2 => by simp [hρt_out x h1 h2]),
      hsplit_eq _ hg2_int (fun x h1 h2 => by simp [hρt_out x h1 h2])]
    -- Change variables on Vplus = ψ '' Vminus
    have hVp1 : (∫ x in C.Vplus, ρt x * (fderiv ℝ φ x) e) =
        ∫ y in C.Vminus, ρ₀ y * (Jψ y * χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e) := by
      rw [hVp_eq, integral_image_eq_integral_abs_det_fderiv_smul volume C.hVm_open.measurableSet
        (fun y hy => ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds (hVm_sub_U hy))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (C.hψ_inj.mono hVm_sub_U)]
      refine setIntegral_congr_fun C.hVm_open.measurableSet fun y hy => ?_
      rw [hρt_Vp (C.ψ y) (hVp_eq ▸ ⟨y, hy, rfl⟩), hσ_ψ y hy, C.hψ_r y (hVm_sub_U hy),
        smul_eq_mul]
      dsimp only [Jψ]; ring
    have hVp2 : (∫ x in C.Vplus, φ x * inner ℝ (ρt x • vt x) e) =
        ∫ y in C.Vminus, (ρ₀ y * inner ℝ (v₀ y) (Wref y) +
          ρ₀ y * (Jψ y * (2 * χ (-r y) * deriv χ (-r y) * φ (C.ψ y) *
            (fderiv ℝ r (C.ψ y)) e))) := by
      rw [hVp_eq, integral_image_eq_integral_abs_det_fderiv_smul volume C.hVm_open.measurableSet
        (fun y hy => ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds (hVm_sub_U hy))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (C.hψ_inj.mono hVm_sub_U)]
      refine setIntegral_congr_fun C.hVm_open.measurableSet fun y hy => ?_
      have hyU : y ∈ C.U := hVm_sub_U hy
      rw [hvt_Vp (C.ψ y) (hVp_eq ▸ ⟨y, hy, rfl⟩), hσ_ψ y hy, C.hψ_r y hyU, smul_eq_mul,
        inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
      simp only [conj_trivial, Wref, if_pos hyU, inner_smul_right, Jψ]
      ring
    -- Extend Vminus integrals to Ω (integrands vanish on Ω \ Vminus where -r y ≥ τ > 2τ/3)
    have hVm_sub_Ω : C.Vminus ⊆ Ω := fun y hy => by rw [C.hVm_def] at hy; exact hy.1
    have hzero_diff : ∀ y ∈ Ω, y ∉ C.Vminus → χ (-r y) = 0 ∧ Wref y = 0 ∧ vecDiv Wref y = 0 := by
      intro y hyΩ hnot
      have hrle : r y ≤ -C.τ := by
        by_contra hlt; exact hnot (by rw [C.hVm_def]; exact ⟨hyΩ, by linarith⟩)
      have hlt2 : r y < -(2 * C.τ / 3) := by linarith
      refine ⟨hχ_zero (-r y) (by linarith), hWref_zero y hlt2, ?_⟩
      have hev : Wref =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt hr.continuous continuous_const).mem_nhds hlt2] with z hz
        exact hWref_zero z hz
      unfold vecDiv
      refine Finset.sum_eq_zero fun i _ => ?_
      have hevi : (fun z => inner ℝ (Wref z) (stdBasis d i)) =ᶠ[𝓝 y] 0 :=
        hev.mono fun z hz => by simp [hz]
      rw [hevi.fderiv_eq]; simp
    -- Continuous bounds on compact closure Ω for W, Wref, vecDiv W, vecDiv Wref
    have hdivWref_cont : ContinuousOn (vecDiv Wref)
        (C.U ∪ {y : E d | r y < -(2 * C.τ / 3)}) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      have hci : ContDiffOn ℝ ∞ (fun z => inner ℝ (Wref z) (stdBasis d i)) _ :=
        hWref_cd.inner ℝ contDiffOn_const
      exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis d i)).continuous.comp_continuousOn
        (hci.fderiv_of_isOpen hN_open (m := 0) (by simp)).continuousOn
    have hint_clΩ : ∀ f : E d → ℝ, ContinuousOn f (closure Ω) →
        IntegrableOn (fun y => ρ₀ y * f y) Ω := by
      intro f hf
      obtain ⟨Mf, hMf⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hf
      refine Integrable.mono' (hρ_int.integrableOn.const_mul (max Mf 0))
        (hρ_int.integrableOn.aestronglyMeasurable.mul
          ((hf.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)) ?_
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_of_eq (Real.norm_eq_abs _).symm).trans
          ((hMf y (subset_closure hy)).trans (le_max_left Mf 0)))
        (hρ_nn y)
    have hint_v_clΩ : ∀ X : E d → E d, ContinuousOn X (closure Ω) →
        IntegrableOn (fun y => ρ₀ y * inner ℝ (v₀ y) (X y)) Ω := by
      intro X hX
      obtain ⟨MX, hMX⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hX
      have heq : ∀ y, ρ₀ y * inner ℝ (v₀ y) (X y) = inner ℝ (ρ₀ y • v₀ y) (X y) := fun y => by
        rw [inner_smul_left, conj_trivial]
      simp_rw [heq]
      refine Integrable.mono' (hρv_int.integrableOn.norm.const_mul (max MX 0))
        (hρv_int.integrableOn.aestronglyMeasurable.inner
          ((hX.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)) ?_
      refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun y hy => ?_
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hMX y (subset_closure hy)).trans (le_max_left _ _)) (norm_nonneg _))
    have hi_dref : IntegrableOn (fun y => ρ₀ y * vecDiv Wref y) Ω :=
      hint_clΩ _ (hdivWref_cont.mono hclΩ_sub_N)
    have hi_dφ : IntegrableOn (fun y => ρ₀ y * (fderiv ℝ φ y) e) Ω :=
      hint_clΩ _ (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hφ.continuous_fderiv (by simp))).continuousOn)
    have hi_vref : IntegrableOn (fun y => ρ₀ y * inner ℝ (v₀ y) (Wref y)) Ω :=
      hint_v_clΩ _ (hWref_cd.continuousOn.mono hclΩ_sub_N)
    have hi_vφ : IntegrableOn (fun y => ρ₀ y * inner ℝ (v₀ y) (φ y • e)) Ω :=
      hint_v_clΩ _ (hφ.continuous.smul continuous_const).continuousOn
    have hi_vp1 : IntegrableOn
        (fun y => ρ₀ y * (Jψ y * χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e)) C.Vminus := by
      have hc : ContinuousOn (fun y => Jψ y * χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e) C.U :=
        (hJ_cd.continuousOn.mul ((hχ_cd.continuous.comp hr.continuous.neg).pow 2).continuousOn).mul
          (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
            (hφ.continuous_fderiv (by simp))).comp_continuousOn C.hψ_cd.continuousOn)
      obtain ⟨M0, hM0⟩ := (C.hU_bdd.isCompact_closure.of_isClosed_subset isClosed_closure
        (closure_mono hVm_sub_U)).exists_bound_of_continuousOn (hc.mono C.hclVm_sub_U)
      refine Integrable.mono' (hρ_int.integrableOn.const_mul (max M0 0))
        (hρ_int.integrableOn.aestronglyMeasurable.mul
          ((hc.mono hVm_sub_U).aestronglyMeasurable C.hVm_open.measurableSet)) ?_
      refine ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_of_eq (Real.norm_eq_abs _).symm).trans
          ((hM0 y (subset_closure hy)).trans (le_max_left M0 0)))
        (hρ_nn y)
    have hi_vp2b : IntegrableOn (fun y => ρ₀ y *
        (Jψ y * (2 * χ (-r y) * deriv χ (-r y) * φ (C.ψ y) * (fderiv ℝ r (C.ψ y)) e)))
        C.Vminus := by
      have heq : EqOn (fun y => ρ₀ y *
          (Jψ y * (2 * χ (-r y) * deriv χ (-r y) * φ (C.ψ y) * (fderiv ℝ r (C.ψ y)) e)))
          (fun y => ρ₀ y * vecDiv Wref y -
            ρ₀ y * (Jψ y * χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e)) C.Vminus := by
        intro y hy
        dsimp only; rw [hdiv_Wref y (hVm_sub_U hy)]; ring
      exact ((hi_dref.mono_set hVm_sub_Ω).sub hi_vp1).congr_fun
        (fun y hy => (heq hy).symm) C.hVm_open.measurableSet
    have hsum_Vp : (∫ x in C.Vplus, ρt x * (fderiv ℝ φ x) e) +
        (∫ x in C.Vplus, φ x * inner ℝ (ρt x • vt x) e) =
        (∫ y in Ω, ρ₀ y * vecDiv Wref y) + (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (Wref y)) := by
      rw [hVp1, hVp2, integral_add (hi_vref.mono_set hVm_sub_Ω) hi_vp2b]
      have hcomb : (∫ y in C.Vminus, ρ₀ y * (Jψ y * χ (-r y) ^ 2 * (fderiv ℝ φ (C.ψ y)) e)) +
          (∫ y in C.Vminus, ρ₀ y * (Jψ y * (2 * χ (-r y) * deriv χ (-r y) * φ (C.ψ y) *
            (fderiv ℝ r (C.ψ y)) e))) = ∫ y in C.Vminus, ρ₀ y * vecDiv Wref y := by
        rw [← integral_add hi_vp1 hi_vp2b]
        refine setIntegral_congr_fun C.hVm_open.measurableSet fun y hy => ?_
        rw [hdiv_Wref y (hVm_sub_U hy)]; ring
      have hsplit_Vm : ∀ g : E d → ℝ, IntegrableOn g Ω →
          (∀ y ∈ Ω, y ∉ C.Vminus → g y = 0) → (∫ y in C.Vminus, g y) = ∫ y in Ω, g y := by
        intro g hgi hgz
        have hun : C.Vminus ∪ (Ω \ C.Vminus) = Ω :=
          subset_antisymm (union_subset hVm_sub_Ω Set.sdiff_subset) fun x hx =>
            if h : x ∈ C.Vminus then Or.inl h else Or.inr ⟨hx, h⟩
        have hdj : Disjoint C.Vminus (Ω \ C.Vminus) := disjoint_sdiff_self_right
        have h0 : (∫ y in Ω \ C.Vminus, g y) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy => hgz y hy.1 hy.2
        rw [← add_zero (∫ y in C.Vminus, g y), ← h0,
          ← setIntegral_union hdj (hΩ_open.measurableSet.diff C.hVm_open.measurableSet)
            (hgi.mono_set hVm_sub_Ω) (hgi.mono_set Set.sdiff_subset), hun]
      have hext1 : (∫ y in C.Vminus, ρ₀ y * vecDiv Wref y) = ∫ y in Ω, ρ₀ y * vecDiv Wref y :=
        hsplit_Vm _ hi_dref fun y hy1 hy2 => by simp [(hzero_diff y hy1 hy2).2.2]
      have hext2 : (∫ y in C.Vminus, ρ₀ y * inner ℝ (v₀ y) (Wref y)) =
          ∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (Wref y) :=
        hsplit_Vm _ hi_vref fun y hy1 hy2 => by simp [(hzero_diff y hy1 hy2).2.1]
      linarith
    have hΩ1 : (∫ x in Ω, ρt x * (fderiv ℝ φ x) e) = ∫ y in Ω, ρ₀ y * (fderiv ℝ φ y) e :=
      setIntegral_congr_fun hΩ_open.measurableSet fun y hy => by rw [(hρt_Ω y hy).1]
    have hΩ2 : (∫ x in Ω, φ x * inner ℝ (ρt x • vt x) e) =
        ∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (φ y • e) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun y hy => by
        rw [(hρt_Ω y hy).1, (hρt_Ω y hy).2, inner_smul_left, inner_smul_right, conj_trivial]; ring
    have hW1 : (∫ y in Ω, ρ₀ y * vecDiv W y) =
        (∫ y in Ω, ρ₀ y * (fderiv ℝ φ y) e) + (∫ y in Ω, ρ₀ y * vecDiv Wref y) := by
      rw [← integral_add hi_dφ hi_dref]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun y hy => ?_
      rw [hdiv_W y hy, mul_add]
    have hW2 : (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (W y)) =
        (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (φ y • e)) +
          (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (Wref y)) := by
      rw [← integral_add hi_vφ hi_vref]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun y hy => ?_
      simp only [W, inner_add_right, mul_add]
    linarith
  -- Show (∫_{Ω} ρ₀ * vecDiv W) + (∫_{Ω} ρ₀ * ⟨v₀, W⟩) = 0 via boundary tangency of W
  suffices hW_zero : (∫ y in Ω, ρ₀ y * vecDiv W y) +
      (∫ y in Ω, ρ₀ y * inner ℝ (v₀ y) (W y)) = 0 by linarith
  -- Tangency: inner ℝ (W p) (gradient r p) = 0 for all p ∈ frontier Ω
  set gN : E d → ℝ := fun y => inner ℝ (W y) (gradient r y)
  have hgN_fr : ∀ p ∈ frontier Ω, gN p = 0 := by
    intro p hp
    have hpU : p ∈ C.U := C.hfr_sub_U hp
    have hrp : r p = 0 := (C.hfr_eq p hpU).mpr hp
    have hχ0 : χ 0 = 1 := hχ_one 0 (by positivity)
    simp only [gN, W, Wref, if_pos hpU, hrp, neg_zero, hχ0, one_pow, one_mul,
      C.hψ_fr p hp, Jψ, C.hdet_fr p hp, mul_one, inner_add_left, inner_smul_left,
      conj_trivial, C.hA_normal_fr p hp e]
    ring
  exact ibp_tangent_vectorField hd hΩ_ne hΩ_bdd hr hΩ hΩ_open hgrad_cd C
    hρ_nn hρ_int hρv_int hlog hN_open subset_union_left hclΩ_sub_N hW_cd hgN_fr

lemma exists_global_fisher_extension {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0})
    (hfr : ∀ x ∈ frontier Ω, fderiv ℝ r x ≠ 0)
    {ρ₀ : E d → ℝ} {v₀ : E d → E d}
    (hρ_nn : ∀ x, 0 ≤ ρ₀ x) (hρ_out : ∀ x ∉ Ω, ρ₀ x = 0)
    (hρ_int : Integrable ρ₀)
    (hρv_int : Integrable (fun x => ρ₀ x • v₀ x))
    (hfish_int : Integrable (fun x => ρ₀ x * ‖v₀ x‖ ^ 2))
    (hlog : OMA.S_mo_503733.hasLogDerivative Ω ρ₀ v₀) :
    ∃ (ρt : E d → ℝ) (vt : E d → E d),
      (∀ x, ρ₀ x ≤ ρt x) ∧
      (∀ x ∈ Ω, ρt x = ρ₀ x ∧ vt x = v₀ x) ∧
      Integrable ρt ∧
      Integrable (fun x => ρt x • vt x) ∧
      Integrable (fun x => ρt x * ‖vt x‖ ^ 2) ∧
      ∀ (φ : E d → ℝ), ContDiff ℝ ∞ φ → IsCompact (tsupport φ) →
        ∀ e : E d, (∫ x, ρt x * (fderiv ℝ φ x) e) =
          -(∫ x, φ x * inner ℝ (ρt x • vt x) e) := by
  obtain ⟨C⟩ := exists_collarReflection hd hΩ_ne hΩ_bdd hr hΩ hfr
  have hΩ_open : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  have hΩ_disj : Disjoint Ω C.Vplus :=
    C.hVp_disj.mono_left subset_closure
  -- Smooth cutoff χ : ℝ → [0, 1] with χ(t) = 1 for t ≤ τ/3 and χ(t) = 0 for t ≥ 2τ/3
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((2 * C.τ / 3 - t) / (C.τ / 3))
  have hτ_pos := C.hτ_pos
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const (C.τ / 3))
  have hχ_nn : ∀ t, 0 ≤ χ t := fun _ => Real.smoothTransition.nonneg _
  have hχ_le1 : ∀ t, χ t ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hχ_one : ∀ t ≤ C.τ / 3, χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (by positivity)]; linarith)
  have hχ_zero : ∀ t, 2 * C.τ / 3 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  obtain ⟨Mχ', hMχ'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C.τ)).exists_bound_of_continuousOn
    ((hχ_cd.continuous_deriv (by simp)).continuousOn)
  set Kχ : ℝ := max Mχ' 0
  have hχ'_le : ∀ t, |deriv χ t| ≤ Kχ := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) C.τ
    · rw [← Real.norm_eq_abs]; exact (hMχ' t ht).trans (le_max_left Mχ' 0)
    · have h0 : deriv χ t = 0 := by
        by_cases h1 : t < 0
        · have hev : χ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
            filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds
              (show t < C.τ / 3 by linarith)] with s hs
            exact hχ_one s hs.le
          rw [hev.deriv_eq]; simp
        · have h2 : C.τ < t := by
            by_contra hle; exact ht ⟨le_of_not_gt h1, le_of_not_gt hle⟩
          have hev : χ =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds
              (show 2 * C.τ / 3 < t by linarith)] with s hs
            exact hχ_zero s hs.le
          rw [hev.deriv_eq]; simp
      rw [h0, abs_zero]; exact le_max_right _ _
  -- Inverse map σ : Vplus → Vminus
  have hVp_eq := C.hVp_eq
  let σ : E d → E d := fun x =>
    if hx : x ∈ C.Vplus then Classical.choose (hVp_eq ▸ hx : x ∈ C.ψ '' C.Vminus) else x
  have hσ_mem : ∀ x ∈ C.Vplus, σ x ∈ C.Vminus ∧ C.ψ (σ x) = x := fun x hx => by
    simp only [σ, dif_pos hx]
    exact Classical.choose_spec (hVp_eq ▸ hx : x ∈ C.ψ '' C.Vminus)
  have hσ_ψ : ∀ y ∈ C.Vminus, σ (C.ψ y) = y := fun y hy => by
    have hx : C.ψ y ∈ C.Vplus := hVp_eq ▸ ⟨y, hy, rfl⟩
    have hsp := hσ_mem (C.ψ y) hx
    exact C.hψ_inj (C.hclVm_sub_U (subset_closure hsp.1))
      (C.hclVm_sub_U (subset_closure hy)) hsp.2
  -- Define ρt and vt globally
  let ρt : E d → ℝ := fun x =>
    if x ∈ Ω then ρ₀ x
    else if x ∈ C.Vplus then χ (r x) ^ 2 * ρ₀ (σ x)
    else 0
  let vt : E d → E d := fun x =>
    if x ∈ Ω then v₀ x
    else if x ∈ C.Vplus then
      if χ (r x) = 0 then 0
      else (C.A (σ x)).adjoint (v₀ (σ x)) +
        (2 * deriv χ (r x) / χ (r x)) • gradient r x
    else 0
  have hρt_Ω : ∀ x ∈ Ω, ρt x = ρ₀ x ∧ vt x = v₀ x := fun x hx => by
    simp [ρt, vt, if_pos hx]
  have hρt_Vp : ∀ x ∈ C.Vplus, ρt x = χ (r x) ^ 2 * ρ₀ (σ x) := fun x hx => by
    have hno : x ∉ Ω := disjoint_right.mp hΩ_disj hx
    simp [ρt, if_neg hno, if_pos hx]
  have hvt_Vp : ∀ x ∈ C.Vplus, ρt x • vt x =
      ρ₀ (σ x) • (χ (r x) ^ 2 • (C.A (σ x)).adjoint (v₀ (σ x)) +
        (2 * χ (r x) * deriv χ (r x)) • gradient r x) := by
    intro x hx
    have hno : x ∉ Ω := disjoint_right.mp hΩ_disj hx
    rw [hρt_Vp x hx]
    simp only [vt, if_neg hno, if_pos hx]
    by_cases h0 : χ (r x) = 0
    · simp [h0]
    · rw [if_neg h0, mul_comm (χ (r x) ^ 2) (ρ₀ (σ x)), mul_smul, smul_add, smul_smul]
      congr 2
      have : χ (r x) ^ 2 * (2 * deriv χ (r x) / χ (r x)) = 2 * χ (r x) * deriv χ (r x) := by
        field_simp
      rw [this]
  have hρt_out : ∀ x, x ∉ Ω → x ∉ C.Vplus → ρt x = 0 := fun x h1 h2 => by
    simp [ρt, if_neg h1, if_neg h2]
  have hρt_ge : ∀ x, ρ₀ x ≤ ρt x := fun x => by
    by_cases hx : x ∈ Ω
    · rw [(hρt_Ω x hx).1]
    · rw [hρ_out x hx]
      by_cases hvp : x ∈ C.Vplus
      · rw [hρt_Vp x hvp]; exact mul_nonneg (sq_nonneg _) (hρ_nn _)
      · rw [hρt_out x hx hvp]
  -- Pullback integrability helper on Vplus = ψ '' Vminus via change of variables
  obtain ⟨Mb, hMb_nn, hMb⟩ := C.hψ_bdd
  have hchg_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E d → F),
      IntegrableOn (fun y => |(fderiv ℝ C.ψ y).det| • g (C.ψ y)) C.Vminus →
      IntegrableOn g C.Vplus := by
    intro F _ _ g hg
    have hσ_cont : ContinuousOn σ C.Vplus := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (hVp_eq ▸ hx : x ∈ C.ψ '' C.Vminus)
      have hyU : y ∈ C.U := C.hclVm_sub_U (subset_closure hy)
      set ey : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse
        (fderiv ℝ C.ψ y) (C.A y)
        (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_left y hyU))
        (fun u => by simpa using congr_arg (fun L : E d →L[ℝ] E d => L u) (C.hA_right y hyU))
      have hca : ContDiffAt ℝ (↑(⊤ : ℕ∞)) C.ψ y :=
        C.hψ_cd.contDiffAt (C.hU_open.mem_nhds hyU)
      have hfd : HasFDerivAt C.ψ (ey : E d →L[ℝ] E d) y :=
        (hca.differentiableAt (by simp)).hasFDerivAt
      have hne0 : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
      have hinv := (hca.to_localInverse hfd hne0).continuousAt
      set locΨ := hca.toOpenPartialHomeomorph C.ψ hfd hne0
      have hval : hca.localInverse hfd hne0 (C.ψ y) = y :=
        ContDiffAt.localInverse_apply_image hca hfd hne0
      have hev : σ =ᶠ[𝓝 (C.ψ y)] hca.localInverse hfd hne0 := by
        filter_upwards [(contDiffAt_eventually_right_inv hca hfd).1,
          hinv.eventually (hval ▸ C.hVm_open.mem_nhds hy)] with w hwr hwVm
        simpa [hwr] using hσ_ψ (hca.localInverse hfd hne0 w) hwVm
      exact (hinv.congr hev.symm).continuousWithinAt
    rw [hVp_eq]
    have hVm_sub_U : C.Vminus ⊆ C.U := fun y hy => C.hclVm_sub_U (subset_closure hy)
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      C.hVm_open.measurableSet
      (fun y hy => ((C.hψ_cd.contDiffAt (C.hU_open.mem_nhds (hVm_sub_U hy))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (C.hψ_inj.mono hVm_sub_U) g).mpr hg
  have hVm_sub_U : C.Vminus ⊆ C.U := fun y hy => C.hclVm_sub_U (subset_closure hy)
  have hdet_meas : AEStronglyMeasurable (fun y => |(fderiv ℝ C.ψ y).det|)
      (volume.restrict C.Vminus) :=
    (continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        ((C.hψ_cd.fderiv_of_isOpen C.hU_open (m := 0) (by simp)).continuousOn.mono
          hVm_sub_U))).aestronglyMeasurable C.hVm_open.measurableSet
  have hχ_meas : AEStronglyMeasurable (fun y => χ (-r y)) (volume.restrict C.Vminus) :=
    (hχ_cd.continuous.comp hr.continuous.neg).continuousOn.aestronglyMeasurable
      C.hVm_open.measurableSet
  have hχ'_meas : AEStronglyMeasurable (fun y => deriv χ (-r y)) (volume.restrict C.Vminus) :=
    ((hχ_cd.continuous_deriv (by simp)).comp hr.continuous.neg).continuousOn.aestronglyMeasurable
      C.hVm_open.measurableSet
  have hgrad_cd : ContDiff ℝ ∞ (gradient r) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp (hr.fderiv_right (by simp))
  have hgψ_meas : AEStronglyMeasurable (fun y => gradient r (C.ψ y))
      (volume.restrict C.Vminus) :=
    (hgrad_cd.continuous.comp_continuousOn
      (C.hψ_cd.continuousOn.mono hVm_sub_U)).aestronglyMeasurable C.hVm_open.measurableSet
  have hAadj_meas : AEStronglyMeasurable (fun y => (C.A y).adjoint)
      (volume.restrict C.Vminus) :=
    ((LinearIsometryEquiv.continuous (ContinuousLinearMap.adjoint :
      (E d →L[ℝ] E d) ≃ₗᵢ[ℝ] (E d →L[ℝ] E d))).comp_continuousOn
        (C.hA_cd.continuousOn.mono hVm_sub_U)).aestronglyMeasurable C.hVm_open.measurableSet
  -- 1. Integrable ρt
  have hρt_Vp_int : IntegrableOn ρt C.Vplus := by
    refine hchg_int ρt ?_
    have heq : EqOn (fun y => |(fderiv ℝ C.ψ y).det| • ρt (C.ψ y))
        (fun y => |(fderiv ℝ C.ψ y).det| * χ (-r y) ^ 2 * ρ₀ y) C.Vminus := by
      intro y hy
      dsimp only
      rw [hρt_Vp (C.ψ y) (hVp_eq ▸ ⟨y, hy, rfl⟩), hσ_ψ y hy,
        C.hψ_r y (hVm_sub_U hy), smul_eq_mul, mul_assoc]
    refine (Integrable.mono' (hρ_int.integrableOn.const_mul Mb)
      ((hdet_meas.mul (hχ_meas.pow 2)).mul hρ_int.integrableOn.aestronglyMeasurable) ?_).congr
        (ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => (heq hy).symm)
    refine ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => ?_
    change ‖|(fderiv ℝ C.ψ y).det| * χ (-r y) ^ 2 * ρ₀ y‖ ≤ Mb * ρ₀ y
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hρ_nn y))]
    have hχ2 : χ (-r y) ^ 2 ≤ 1 := by nlinarith [hχ_nn (-r y), hχ_le1 (-r y)]
    calc |(fderiv ℝ C.ψ y).det| * χ (-r y) ^ 2 * ρ₀ y
        ≤ (Mb * 1) * ρ₀ y := mul_le_mul_of_nonneg_right
          (mul_le_mul (hMb y hy).2.2.1 hχ2 (sq_nonneg _) hMb_nn) (hρ_nn y)
      _ = Mb * ρ₀ y := by ring
  have hsplit_int : ∀ {F : Type} [NormedAddCommGroup F] (g : E d → F),
      (∀ x, x ∉ Ω → x ∉ C.Vplus → g x = 0) →
      IntegrableOn g Ω → IntegrableOn g C.Vplus → Integrable g := by
    intro F _ g hout hg1 hg2
    have hunion : IntegrableOn g (Ω ∪ C.Vplus) := hg1.union hg2
    rw [← integrableOn_univ]
    have h1 := (integrable_indicator_iff (hΩ_open.union C.hVp_open).measurableSet).mpr hunion
    have heq : (Ω ∪ C.Vplus).indicator g = g := by
      ext x
      by_cases hx : x ∈ Ω ∪ C.Vplus
      · exact indicator_of_mem hx g
      · rw [indicator_of_notMem hx]
        exact (hout x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))).symm
    rw [heq] at h1
    exact h1.integrableOn
  have hρt_int : Integrable ρt :=
    hsplit_int ρt hρt_out
      (hρ_int.integrableOn.congr_fun (fun x hx => (hρt_Ω x hx).1.symm) hΩ_open.measurableSet)
      hρt_Vp_int
  -- 2. Integrable (ρt • vt)
  have hρtvt_Vp_int : IntegrableOn (fun x => ρt x • vt x) C.Vplus := by
    refine hchg_int (fun x => ρt x • vt x) ?_
    set gVm : E d → E d := fun y => |(fderiv ℝ C.ψ y).det| •
      (χ (-r y) ^ 2 • (C.A y).adjoint (ρ₀ y • v₀ y) +
        (2 * χ (-r y) * deriv χ (-r y) * ρ₀ y) • gradient r (C.ψ y))
    have heq : EqOn (fun y => |(fderiv ℝ C.ψ y).det| • (ρt (C.ψ y) • vt (C.ψ y)))
        gVm C.Vminus := by
      intro y hy
      dsimp only [gVm]
      rw [hvt_Vp (C.ψ y) (hVp_eq ▸ ⟨y, hy, rfl⟩), hσ_ψ y hy, C.hψ_r y (hVm_sub_U hy)]
      congr 1
      rw [smul_add, map_smul, smul_comm (ρ₀ y) (χ (-r y) ^ 2)]
      congr 1
      rw [smul_smul, mul_comm]
    have hgVm_meas : AEStronglyMeasurable gVm (volume.restrict C.Vminus) := by
      refine hdet_meas.smul ?_
      refine ((hχ_meas.pow 2).smul ((isBoundedBilinearMap_apply : IsBoundedBilinearMap ℝ
          (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2)).continuous.comp_aestronglyMeasurable
        (hAadj_meas.prodMk hρv_int.integrableOn.aestronglyMeasurable))).add ?_
      exact (((hχ_meas.const_mul 2).mul hχ'_meas).mul
        hρ_int.integrableOn.aestronglyMeasurable).smul hgψ_meas
    set bnd : E d → ℝ := fun y =>
      Mb * (Mb * ‖ρ₀ y • v₀ y‖ + 2 * Kχ * Mb * ρ₀ y)
    have hbnd_int : IntegrableOn bnd C.Vminus :=
      ((hρv_int.integrableOn.norm.const_mul Mb).add
        (hρ_int.integrableOn.const_mul (2 * Kχ * Mb))).const_mul Mb
    refine (Integrable.mono' hbnd_int hgVm_meas ?_).congr
      (ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => (heq hy).symm)
    refine ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => ?_
    simp only [gVm, bnd, norm_smul, Real.norm_eq_abs, abs_abs]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
    refine mul_le_mul (hMb y hy).2.2.1 (add_le_add ?_ ?_) (by positivity) hMb_nn
    · have hχ2 : χ (-r y) ^ 2 ≤ 1 := by nlinarith [hχ_nn (-r y), hχ_le1 (-r y)]
      have hadj : ‖(C.A y).adjoint (ρ₀ y • v₀ y)‖ ≤ Mb * ‖ρ₀ y • v₀ y‖ := by
        refine (le_opNorm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (hMb y hy).2.1 (norm_nonneg _)
      calc ‖χ (-r y) ^ 2 • (C.A y).adjoint (ρ₀ y • v₀ y)‖
          = χ (-r y) ^ 2 * ‖(C.A y).adjoint (ρ₀ y • v₀ y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ 1 * (Mb * ‖ρ₀ y • v₀ y‖) := mul_le_mul hχ2 hadj (norm_nonneg _) zero_le_one
        _ = Mb * (|ρ₀ y| * ‖v₀ y‖) := by rw [one_mul, norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg (hχ_nn _), abs_of_nonneg (hρ_nn y)]
      have h1 : 2 * χ (-r y) * |deriv χ (-r y)| ≤ 2 * Kχ :=
        mul_le_mul (by linarith [hχ_le1 (-r y)]) (hχ'_le _) (abs_nonneg _) zero_le_two
      have h2 : ρ₀ y * ‖gradient r (C.ψ y)‖ ≤ ρ₀ y * Mb :=
        mul_le_mul_of_nonneg_left (hMb y hy).2.2.2.2 (hρ_nn y)
      rw [mul_assoc (2 * χ (-r y) * |deriv χ (-r y)|)]
      exact (mul_le_mul h1 h2 (mul_nonneg (hρ_nn y) (norm_nonneg _))
        (mul_nonneg zero_le_two (le_max_right Mχ' 0))).trans_eq (by ring)
  have hρtvt_int : Integrable (fun x => ρt x • vt x) :=
    hsplit_int (fun x => ρt x • vt x) (fun x h1 h2 => by simp [hρt_out x h1 h2])
      (hρv_int.integrableOn.congr_fun
        (fun x hx => by simp [(hρt_Ω x hx).1, (hρt_Ω x hx).2]) hΩ_open.measurableSet)
      hρtvt_Vp_int
  -- 3. Integrable (ρt * ‖vt‖²) (using ρt * ‖vt‖² = ‖ρt • vt‖² / ρt, bounded cleanly on Vminus)
  have hfish_t_Vp_int : IntegrableOn (fun x => ρt x * ‖vt x‖ ^ 2) C.Vplus := by
    refine hchg_int (fun x => ρt x * ‖vt x‖ ^ 2) ?_
    -- Note for a function g(y) = |det Dψ| * ρt(ψ y) * ‖vt(ψ y)‖², recover v₀ on {ρ₀ > 0}
    set fVm : E d → ℝ := fun y =>
      |(fderiv ℝ C.ψ y).det| * (ρt (C.ψ y) * ‖vt (C.ψ y)‖ ^ 2)
    have hfVm_eq : ∀ y ∈ C.Vminus, fVm y =
        if χ (-r y) = 0 then 0
        else |(fderiv ℝ C.ψ y).det| * ρ₀ y *
          ‖χ (-r y) • (C.A y).adjoint (v₀ y) +
            (2 * deriv χ (-r y)) • gradient r (C.ψ y)‖ ^ 2 := by
      intro y hy
      have hx : C.ψ y ∈ C.Vplus := hVp_eq ▸ ⟨y, hy, rfl⟩
      have hno : C.ψ y ∉ Ω := disjoint_right.mp hΩ_disj hx
      dsimp only [fVm]
      rw [hρt_Vp (C.ψ y) hx]
      simp only [vt, if_neg hno, if_pos hx, hσ_ψ y hy, C.hψ_r y (hVm_sub_U hy)]
      by_cases h0 : χ (-r y) = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0]
        have hpull : χ (-r y) • ((C.A y).adjoint (v₀ y) +
            (2 * deriv χ (-r y) / χ (-r y)) • gradient r (C.ψ y)) =
            χ (-r y) • (C.A y).adjoint (v₀ y) +
              (2 * deriv χ (-r y)) • gradient r (C.ψ y) := by
          rw [smul_add, smul_smul]
          congr 2; field_simp
        rw [← hpull, norm_smul, Real.norm_of_nonneg (hχ_nn _), mul_pow]
        ring
    have hfVm_eq2 : ∀ y ∈ C.Vminus, fVm y =
        if χ (-r y) = 0 ∨ ρ₀ y = 0 then 0
        else |(fderiv ℝ C.ψ y).det| * (ρ₀ y)⁻¹ *
          ‖χ (-r y) • (C.A y).adjoint (ρ₀ y • v₀ y) +
            (2 * deriv χ (-r y) * ρ₀ y) • gradient r (C.ψ y)‖ ^ 2 := by
      intro y hy
      rw [hfVm_eq y hy]
      by_cases h0 : χ (-r y) = 0
      · simp [h0]
      · by_cases hr0 : ρ₀ y = 0
        · simp [h0, hr0]
        · simp only [h0, hr0, or_self, if_false]
          have hpos : 0 < ρ₀ y := lt_of_le_of_ne (hρ_nn y) (Ne.symm hr0)
          have hpull : ρ₀ y • (χ (-r y) • (C.A y).adjoint (v₀ y) +
              (2 * deriv χ (-r y)) • gradient r (C.ψ y)) =
              χ (-r y) • (C.A y).adjoint (ρ₀ y • v₀ y) +
                (2 * deriv χ (-r y) * ρ₀ y) • gradient r (C.ψ y) := by
            rw [smul_add, map_smul, smul_comm (ρ₀ y) (χ (-r y))]
            congr 1
            rw [smul_smul, mul_comm]
          rw [← hpull, norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
          field_simp
    have hfVm_meas : AEStronglyMeasurable fVm (volume.restrict C.Vminus) := by
      have hvec : AEStronglyMeasurable (fun y =>
          χ (-r y) • (C.A y).adjoint (ρ₀ y • v₀ y) +
            (2 * deriv χ (-r y) * ρ₀ y) • gradient r (C.ψ y))
          (volume.restrict C.Vminus) :=
        (hχ_meas.smul ((isBoundedBilinearMap_apply : IsBoundedBilinearMap ℝ
          (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2)).continuous.comp_aestronglyMeasurable
          (hAadj_meas.prodMk hρv_int.integrableOn.aestronglyMeasurable))).add
          ((((hχ'_meas.const_mul 2).mul hρ_int.integrableOn.aestronglyMeasurable)).smul hgψ_meas)
      -- Note `if P then 0 else g = g` when `P → g = 0`!
      have hsimp : EqOn fVm (fun y => |(fderiv ℝ C.ψ y).det| * (ρ₀ y)⁻¹ *
          ‖χ (-r y) • (C.A y).adjoint (ρ₀ y • v₀ y) +
            (2 * deriv χ (-r y) * ρ₀ y) • gradient r (C.ψ y)‖ ^ 2) C.Vminus := by
        intro y hy
        rw [hfVm_eq2 y hy]
        by_cases h : χ (-r y) = 0 ∨ ρ₀ y = 0
        · rw [if_pos h]
          rcases h with hc | hr0
          · by_cases hr0' : ρ₀ y = 0
            · simp [hr0']
            · have : deriv χ (-r y) = 0 := by
                -- χ ≥ 0 achieves global min 0 at -r y, so deriv χ (-r y) = 0
                have hmin : IsLocalMin χ (-r y) :=
                  Filter.Eventually.of_forall fun s => by rw [hc]; exact hχ_nn s
                exact hmin.deriv_eq_zero
              simp [hc, this]
          · simp [hr0]
        · rw [if_neg h]
      exact ((hdet_meas.mul hρ_int.integrableOn.aemeasurable.inv.aestronglyMeasurable).mul
        (hvec.norm.pow 2)).congr
          (ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => (hsimp hy).symm)
    set bnd2 : E d → ℝ := fun y =>
      Mb * (2 * Mb ^ 2 * (ρ₀ y * ‖v₀ y‖ ^ 2) + 8 * Kχ ^ 2 * Mb ^ 2 * ρ₀ y)
    have hbnd2_int : IntegrableOn bnd2 C.Vminus :=
      ((hfish_int.integrableOn.const_mul (2 * Mb ^ 2)).add
        (hρ_int.integrableOn.const_mul (8 * Kχ ^ 2 * Mb ^ 2))).const_mul Mb
    refine (Integrable.mono' hbnd2_int hfVm_meas ?_).congr
      (ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y _ => by simp [fVm, smul_eq_mul])
    refine ae_restrict_of_forall_mem C.hVm_open.measurableSet fun y hy => ?_
    have hnn : 0 ≤ fVm y := by
      dsimp only [fVm]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (le_trans (hρ_nn _) (hρt_ge _)) (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn, hfVm_eq y hy]
    by_cases h0 : χ (-r y) = 0
    · rw [if_pos h0]; dsimp only [bnd2]
      have : 0 ≤ ρ₀ y * ‖v₀ y‖ ^ 2 := mul_nonneg (hρ_nn y) (sq_nonneg _)
      have : 0 ≤ ρ₀ y := hρ_nn y
      positivity
    · rw [if_neg h0]
      set a1 := ‖χ (-r y) • (C.A y).adjoint (v₀ y)‖
      set a2 := ‖(2 * deriv χ (-r y)) • gradient r (C.ψ y)‖
      have hsq : ‖χ (-r y) • (C.A y).adjoint (v₀ y) +
          (2 * deriv χ (-r y)) • gradient r (C.ψ y)‖ ^ 2 ≤ 2 * a1 ^ 2 + 2 * a2 ^ 2 := by
        have h1 : ‖χ (-r y) • (C.A y).adjoint (v₀ y) +
            (2 * deriv χ (-r y)) • gradient r (C.ψ y)‖ ≤ a1 + a2 := norm_add_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (a1 - a2)]
      have ha1 : a1 ≤ Mb * ‖v₀ y‖ := by
        dsimp only [a1]
        rw [norm_smul, Real.norm_of_nonneg (hχ_nn _)]
        have hadj : ‖(C.A y).adjoint (v₀ y)‖ ≤ Mb * ‖v₀ y‖ := by
          refine (le_opNorm _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (hMb y hy).2.1 (norm_nonneg _)
        exact (mul_le_mul (hχ_le1 _) hadj (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have ha2 : a2 ≤ 2 * Kχ * Mb := by
        dsimp only [a2]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hχ'_le _) zero_le_two)
          (hMb y hy).2.2.2.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ha1s : a1 ^ 2 ≤ Mb ^ 2 * ‖v₀ y‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ha1 2).trans_eq (by ring)
      have ha2s : a2 ^ 2 ≤ 4 * Kχ ^ 2 * Mb ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ha2 2).trans_eq (by ring)
      have hdet_le := (hMb y hy).2.2.1
      have hρy := hρ_nn y
      calc |(fderiv ℝ C.ψ y).det| * ρ₀ y *
            ‖χ (-r y) • (C.A y).adjoint (v₀ y) +
              (2 * deriv χ (-r y)) • gradient r (C.ψ y)‖ ^ 2
          ≤ |(fderiv ℝ C.ψ y).det| * (ρ₀ y * (2 * (Mb ^ 2 * ‖v₀ y‖ ^ 2) +
              2 * (4 * Kχ ^ 2 * Mb ^ 2))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsq.trans (by linarith)) hρy) (abs_nonneg _)
        _ ≤ bnd2 y := by
            dsimp only [bnd2]
            have hinner : ρ₀ y * (2 * (Mb ^ 2 * ‖v₀ y‖ ^ 2) + 2 * (4 * Kχ ^ 2 * Mb ^ 2)) =
                2 * Mb ^ 2 * (ρ₀ y * ‖v₀ y‖ ^ 2) + 8 * Kχ ^ 2 * Mb ^ 2 * ρ₀ y := by ring
            rw [hinner]
            exact mul_le_mul_of_nonneg_right hdet_le (by positivity)
  have hfish_t_int : Integrable (fun x => ρt x * ‖vt x‖ ^ 2) :=
    hsplit_int (fun x => ρt x * ‖vt x‖ ^ 2) (fun x h1 h2 => by simp [hρt_out x h1 h2])
      (hfish_int.integrableOn.congr_fun
        (fun x hx => by simp [(hρt_Ω x hx).1, (hρt_Ω x hx).2]) hΩ_open.measurableSet)
      hfish_t_Vp_int
  exact ⟨ρt, vt, hρt_ge, hρt_Ω, hρt_int, hρtvt_int, hfish_t_int,
    fun φ hφ hφ_cpt e => extension_weak_grad hd hΩ_ne hΩ_bdd hr hΩ hΩ_open hgrad_cd C
      hΩ_disj hVp_eq hVm_sub_U hχ_cd hχ_one hχ_zero hσ_ψ hρ_nn hρ_int hρv_int hlog
      hρt_Ω hρt_Vp hvt_Vp hρt_out hρt_int hρtvt_int φ hφ hφ_cpt e⟩
end Extension

/-! ## Section 4: Mollified duality identity `∫_Ω ρ ⟨v, w⟩ = 0` -/

section Duality

open scoped Classical

lemma orthogonal_to_logDerivative {d : ℕ} (hd : 0 < d) {Ω : Set (E d)} {r : E d → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hr : ContDiff ℝ ∞ r) (hΩ : Ω = {x | r x < 0})
    (hfr : ∀ x ∈ frontier Ω, fderiv ℝ r x ≠ 0)
    {ρ₀ : E d → ℝ} {v₀ w₀ : E d → E d}
    (hρ_nn : ∀ x, 0 ≤ ρ₀ x) (hρ_out : ∀ x ∉ Ω, ρ₀ x = 0)
    (hρ_int : Integrable ρ₀)
    (hρv_int : Integrable (fun x => ρ₀ x • v₀ x))
    (hfish_int : Integrable (fun x => ρ₀ x * ‖v₀ x‖ ^ 2))
    (hlog : OMA.S_mo_503733.hasLogDerivative Ω ρ₀ v₀)
    (hρw_int : Integrable (fun x => ρ₀ x • w₀ x))
    (hw2_int : Integrable (fun x => ρ₀ x * ‖w₀ x‖ ^ 2))
    (hdiv0 : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ →
      ∫ x : E d, (fderiv ℝ φ x) (ρ₀ x • w₀ x) = 0) :
    ∫ x : E d, ρ₀ x * inner ℝ (v₀ x) (w₀ x) = 0 := by
  obtain ⟨ρt, vt, hρt_ge, hρt_Ω, hρt_int, hGt_int, hg1_int, hweak_t⟩ :=
    exists_global_fisher_extension hd hΩ_ne hΩ_bdd hr hΩ hfr
      hρ_nn hρ_out hρ_int hρv_int hfish_int hlog
  have hΩ_open : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  have hρt_nn : ∀ x, 0 ≤ ρt x := fun x => (hρ_nn x).trans (hρt_ge x)
  set Gt : E d → E d := fun x => ρt x • vt x
  set J : E d → E d := fun x => ρ₀ x • w₀ x
  set g1 : E d → ℝ := fun x => ρt x * ‖vt x‖ ^ 2
  set g2 : E d → ℝ := fun x => ρ₀ x * ‖w₀ x‖ ^ 2
  set G : E d → ℝ := fun x => (1 / 2 : ℝ) * (g1 x + g2 x)
  have hG_int : Integrable G := (hg1_int.add hw2_int).const_mul (1 / 2)
  have hG_nn : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hρt_nn x) (sq_nonneg _)) (mul_nonneg (hρ_nn x) (sq_nonneg _)))
  -- Pointwise domination: ‖molVec ε Gt x‖ * ‖molVec ε J x‖ ≤ molReal ε ρt x * molReal ε G x
  have hpt_dom : ∀ {ε : ℝ} (hε : 0 < ε) (x : E d),
      ‖molVec ε Gt x‖ * ‖molVec ε J x‖ ≤ molReal ε ρt x * molReal ε G x := by
    intro ε hε x
    have hcs1 := mol_cauchy_schwarz hε hρt_nn hρt_int hGt_int hg1_int x
    have hcs2 := (mol_cauchy_schwarz hε hρ_nn hρ_int hρw_int hw2_int x).trans
      (mul_le_mul_of_nonneg_right (molReal_mono hε hρ_int hρt_int hρt_ge x)
        (molReal_nonneg hε (fun y => mul_nonneg (hρ_nn y) (sq_nonneg _)) x))
    have hmul_sq : (‖molVec ε Gt x‖ * ‖molVec ε J x‖) ^ 2 ≤
        (molReal ε ρt x) ^ 2 * (molReal ε g1 x * molReal ε g2 x) := by
      calc (‖molVec ε Gt x‖ * ‖molVec ε J x‖) ^ 2
          = ‖molVec ε Gt x‖ ^ 2 * ‖molVec ε J x‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (molReal ε ρt x * molReal ε g1 x) * (molReal ε ρt x * molReal ε g2 x) :=
            mul_le_mul hcs1 hcs2 (sq_nonneg _)
              (mul_nonneg (molReal_nonneg hε hρt_nn x)
                (molReal_nonneg hε (fun y => mul_nonneg (hρt_nn y) (sq_nonneg _)) x))
        _ = (molReal ε ρt x) ^ 2 * (molReal ε g1 x * molReal ε g2 x) := by ring
    have ham : molReal ε g1 x * molReal ε g2 x ≤ (molReal ε G x) ^ 2 := by
      have hlin : molReal ε G x = (1 / 2 : ℝ) * (molReal ε g1 x + molReal ε g2 x) := by
        unfold molReal G
        have heq : (fun y => molKernel d ε (x - y) * ((1 / 2 : ℝ) * (g1 y + g2 y))) =
            fun y => (1 / 2 : ℝ) *
              (molKernel d ε (x - y) * g1 y + molKernel d ε (x - y) * g2 y) := by
          ext y; ring
        rw [heq, integral_const_mul, integral_add
          (molReal_integrand_integrable hε hg1_int x)
          (molReal_integrand_integrable hε hw2_int x)]
      rw [hlin]
      nlinarith [sq_nonneg (molReal ε g1 x - molReal ε g2 x)]
    have hfin_sq : (‖molVec ε Gt x‖ * ‖molVec ε J x‖) ^ 2 ≤
        (molReal ε ρt x * molReal ε G x) ^ 2 :=
      hmul_sq.trans ((mul_le_mul_of_nonneg_left ham (sq_nonneg _)).trans_eq (by ring))
    have hrhs_nn : 0 ≤ molReal ε ρt x * molReal ε G x :=
      mul_nonneg (molReal_nonneg hε hρt_nn x) (molReal_nonneg hε hG_nn x)
    nlinarith [mul_nonneg (norm_nonneg (molVec ε Gt x)) (norm_nonneg (molVec ε J x))]
  -- Regularized identity for every ε > 0 and δ > 0
  have hreg_zero : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∫ x : E d, inner ℝ (molVec ε Gt x) (molVec ε J x) / (molReal ε ρt x + δ) = 0 := by
    intro ε δ hε hδ
    set ψ : E d → ℝ := fun x => Real.log (molReal ε ρt x + δ)
    have hpos : ∀ x, 0 < molReal ε ρt x + δ := fun x =>
      add_pos_of_nonneg_of_pos (molReal_nonneg hε hρt_nn x) hδ
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      ((molReal_contDiff hε hρt_int).add contDiff_const).log fun x => (hpos x).ne'
    have hψ_fd : ∀ x u : E d,
        (fderiv ℝ ψ x) u = inner ℝ (molVec ε Gt x) u / (molReal ε ρt x + δ) := by
      intro x u
      have h1 := ((molReal_hasFDerivAt_of_weakGrad hε hρt_int hGt_int hweak_t x).add_const δ).log
        (hpos x).ne'
      change (fderiv ℝ ψ x) u = _
      rw [h1.fderiv]
      simp [div_eq_mul_inv, mul_comm]
    obtain ⟨Ψ, hΨ_cd, hΨ_fd⟩ := smooth_conv_contDiff_and_fderiv hε hψ_cd
    -- Bound ‖fderiv ℝ ψ x‖ uniformly in x (since ‖molVec ε Gt x‖ ≤ M_ε * ∫ ‖Gt‖)
    obtain ⟨Mε, hMε_nn, hMε⟩ := molKernel_bdd hε
    set Bψ : ℝ := Mε * (∫ z, ‖Gt z‖) / δ
    have hGt_bdd : ∀ x, ‖molVec ε Gt x‖ / (molReal ε ρt x + δ) ≤ Bψ := fun x => by
      have h1 : ‖molVec ε Gt x‖ ≤ Mε * ∫ z, ‖Gt z‖ := by
        calc ‖∫ z, molKernel d ε (x - z) • Gt z‖
            ≤ ∫ z, ‖molKernel d ε (x - z) • Gt z‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z, Mε * ‖Gt z‖ := by
              refine integral_mono (molVec_integrand_integrable hε hGt_int x).norm
                (hGt_int.norm.const_mul Mε) fun z => ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hMε _) (norm_nonneg _)
          _ = Mε * ∫ z, ‖Gt z‖ := integral_const_mul _ _
      calc ‖molVec ε Gt x‖ / (molReal ε ρt x + δ)
          ≤ (Mε * ∫ z, ‖Gt z‖) / (molReal ε ρt x + δ) :=
            div_le_div_of_nonneg_right h1 (hpos x).le
        _ ≤ Bψ := div_le_div_of_nonneg_left
            (mul_nonneg hMε_nn (integral_nonneg fun _ => norm_nonneg _)) hδ
            (le_add_of_nonneg_left (molReal_nonneg hε hρt_nn x))
    -- Apply Fubini to swap x and y
    have hprod : Integrable (Function.uncurry fun x y : E d =>
        molKernel d ε (x - y) * (fderiv ℝ ψ x) (J y))
        ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
      refine Integrable.mono' ((molVec_prod_integrable hε hρw_int).norm.const_mul Bψ) ?_ ?_
      · have hk : Continuous (fun p : E d × E d => molKernel d ε (p.1 - p.2)) :=
          (molKernel_contDiff ε).continuous.comp (continuous_fst.sub continuous_snd)
        have hfd : Continuous (fun p : E d × E d => fderiv ℝ ψ p.1) :=
          (hψ_cd.continuous_fderiv (by simp)).comp continuous_fst
        have happ : AEStronglyMeasurable (fun p : E d × E d => (fderiv ℝ ψ p.1) (J p.2))
            ((volume : Measure (E d)).prod (volume : Measure (E d))) := by
          have h1 : Continuous (fun q : (E d →L[ℝ] ℝ) × E d => q.1 q.2) :=
            isBoundedBilinearMap_apply.continuous
          exact h1.comp_aestronglyMeasurable
            (hfd.aestronglyMeasurable.prodMk (hρw_int.aestronglyMeasurable.comp_snd))
        exact hk.aestronglyMeasurable.mul happ
      · refine Eventually.of_forall fun ⟨x, y⟩ => ?_
        dsimp only [Function.uncurry]
        rw [hψ_fd x (J y), Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg hε _),
          abs_div, abs_of_pos (hpos x), norm_smul,
          Real.norm_of_nonneg (molKernel_nonneg hε _)]
        calc molKernel d ε (x - y) * (|inner ℝ (molVec ε Gt x) (J y)| / (molReal ε ρt x + δ))
            ≤ molKernel d ε (x - y) * ((‖molVec ε Gt x‖ * ‖J y‖) / (molReal ε ρt x + δ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (hpos x).le)
                (molKernel_nonneg hε _)
          _ = molKernel d ε (x - y) * (‖molVec ε Gt x‖ / (molReal ε ρt x + δ)) * ‖J y‖ := by
              ring
          _ ≤ molKernel d ε (x - y) * Bψ * ‖J y‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hGt_bdd x) (molKernel_nonneg hε _)) (norm_nonneg _)
          _ = Bψ * (molKernel d ε (x - y) * ‖J y‖) := by ring
    have hpull : ∀ x : E d,
        inner ℝ (molVec ε Gt x) (molVec ε J x) / (molReal ε ρt x + δ) =
          ∫ y : E d, molKernel d ε (x - y) * (fderiv ℝ ψ x) (J y) := by
      intro x
      rw [← hψ_fd x (molVec ε J x)]
      unfold molVec
      rw [← ContinuousLinearMap.integral_comp_comm (fderiv ℝ ψ x)
        (molVec_integrand_integrable hε hρw_int x)]
      congr 1; ext y
      rw [map_smul, smul_eq_mul]
    simp_rw [hpull]
    rw [integral_integral_swap hprod]
    simp_rw [← hΨ_fd]
    exact hdiv0 Ψ hΨ_cd
  -- Send δ → 0⁺ for fixed ε > 0
  let Fε : ℝ → E d → ℝ := fun ε x =>
    if molReal ε ρt x = 0 then 0
    else inner ℝ (molVec ε Gt x) (molVec ε J x) / molReal ε ρt x
  have hFε_dom : ∀ {ε : ℝ}, 0 < ε → ∀ x, |Fε ε x| ≤ molReal ε G x := by
    intro ε hε x
    dsimp only [Fε]
    by_cases h0 : molReal ε ρt x = 0
    · rw [if_pos h0, abs_zero]; exact molReal_nonneg hε hG_nn x
    · rw [if_neg h0, abs_div]
      have hpos : 0 < molReal ε ρt x :=
        lt_of_le_of_ne (molReal_nonneg hε hρt_nn x) (Ne.symm h0)
      rw [abs_of_pos hpos, div_le_iff₀ hpos, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (hpt_dom hε x)
  have hFε_meas : ∀ {ε : ℝ}, 0 < ε → AEStronglyMeasurable (Fε ε) volume := by
    intro ε hε
    have heq : Fε ε = fun x => inner ℝ (molVec ε Gt x) (molVec ε J x) / molReal ε ρt x := by
      ext x; dsimp only [Fε]
      by_cases h0 : molReal ε ρt x = 0 <;> simp [h0]
    rw [heq]
    exact (((molVec_integrable hε hGt_int).aestronglyMeasurable.inner
      (molVec_integrable hε hρw_int).aestronglyMeasurable).aemeasurable.div
      (molReal_integrable hε hρt_int).aemeasurable).aestronglyMeasurable
  have hFε_int : ∀ {ε : ℝ}, 0 < ε → Integrable (Fε ε) := fun hε =>
    Integrable.mono' (molReal_integrable hε hG_int) (hFε_meas hε)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFε_dom hε x)
  have hFε_zero : ∀ {ε : ℝ}, 0 < ε → ∫ x : E d, Fε ε x = 0 := by
    intro ε hε
    have htend : Tendsto (fun n : ℕ => ∫ x : E d,
        inner ℝ (molVec ε Gt x) (molVec ε J x) / (molReal ε ρt x + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (∫ x : E d, Fε ε x)) := by
      refine tendsto_integral_of_dominated_convergence (molReal ε G) ?_
        (molReal_integrable hε hG_int) ?_ ?_
      · intro n
        exact (((molVec_integrable hε hGt_int).aestronglyMeasurable.inner
          (molVec_integrable hε hρw_int).aestronglyMeasurable).aemeasurable.div
          ((molReal_integrable hε hρt_int).aemeasurable.add
            aemeasurable_const)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        have hpos : 0 < molReal ε ρt x + 1 / ((n : ℝ) + 1) :=
          add_pos_of_nonneg_of_pos (molReal_nonneg hε hρt_nn x) (by positivity)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |inner ℝ (molVec ε Gt x) (molVec ε J x)|
            ≤ ‖molVec ε Gt x‖ * ‖molVec ε J x‖ := abs_real_inner_le_norm _ _
          _ ≤ molReal ε ρt x * molReal ε G x := hpt_dom hε x
          _ ≤ (molReal ε ρt x + 1 / ((n : ℝ) + 1)) * molReal ε G x :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
                (molReal_nonneg hε hG_nn x)
          _ = molReal ε G x * (molReal ε ρt x + 1 / ((n : ℝ) + 1)) := mul_comm _ _
      · refine Eventually.of_forall fun x => ?_
        dsimp only [Fε]
        by_cases h0 : molReal ε ρt x = 0
        · rw [if_pos h0]
          have hnum0 : inner ℝ (molVec ε Gt x) (molVec ε J x) = 0 := by
            have := hpt_dom hε x
            rw [h0, zero_mul] at this
            exact le_antisymm ((abs_real_inner_le_norm _ _).trans this) (abs_nonneg _)
              |> abs_eq_zero.mp
          simp [hnum0]
        · rw [if_neg h0]
          have hden : Tendsto (fun n : ℕ => molReal ε ρt x + 1 / ((n : ℝ) + 1))
              atTop (𝓝 (molReal ε ρt x + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at hden
          exact tendsto_const_nhds.div hden h0
    have hseq0 : ∀ n : ℕ, (∫ x : E d,
        inner ℝ (molVec ε Gt x) (molVec ε J x) / (molReal ε ρt x + 1 / ((n : ℝ) + 1))) = 0 :=
      fun n => hreg_zero hε (by positivity)
    simp_rw [hseq0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Choose ε_m > 0 with ε_m < 2⁻ᵐ and all four L¹ errors ≤ 2⁻ᵐ, giving simultaneous a.e. limit
  have hex_ε : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < (1 / 2 : ℝ) ^ m ∧
      (∫ x, ‖molReal ε ρt x - ρt x‖) ≤ (1 / 2 : ℝ) ^ m ∧
      (∫ x, ‖molVec ε Gt x - Gt x‖) ≤ (1 / 2 : ℝ) ^ m ∧
      (∫ x, ‖molVec ε J x - J x‖) ≤ (1 / 2 : ℝ) ^ m ∧
      (∫ x, ‖molReal ε G x - G x‖) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    set η : ℝ := (1 / 2 : ℝ) ^ m
    have hη : 0 < η := by positivity
    have e0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < η :=
      eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_lt continuous_id continuous_const).mem_nhds hη)
    have mk_ev : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : E d → F), Integrable f →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ x, ‖molVec ε f x - f x‖) ≤ η := by
      intro F _ _ _ f hf
      filter_upwards [(Metric.tendsto_nhds.mp (molVec_L1_tendsto hf)) η hη] with ε hε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hε
      exact hε.le
    have eall := (eventually_mem_nhdsWithin.and e0).and
      (((mk_ev ρt hρt_int).and (mk_ev Gt hGt_int)).and
        ((mk_ev J hρw_int).and (mk_ev G hG_int)))
    obtain ⟨ε, ⟨hε_pos, hε_lt⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := eall.exists
    exact ⟨ε, hε_pos, hε_lt, h1, h2, h3, h4⟩
  choose εm hεm_pos hεm_lt h1m h2m h3m h4m using hex_ε
  have hεm_tend : Tendsto εm atTop (𝓝 0) :=
    squeeze_zero (fun m => (hεm_pos m).le) (fun m => (hεm_lt m).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hae_ρt : ∀ᵐ x : E d, Tendsto (fun m => molReal (εm m) ρt x) atTop (𝓝 (ρt x)) :=
    ae_tendsto_of_summable_L1_norm
      (fun m => (molReal_integrable (hεm_pos m) hρt_int).sub hρt_int) h1m
  have hae_Gt : ∀ᵐ x : E d, Tendsto (fun m => molVec (εm m) Gt x) atTop (𝓝 (Gt x)) :=
    ae_tendsto_of_summable_L1_norm
      (fun m => (molVec_integrable (hεm_pos m) hGt_int).sub hGt_int) h2m
  have hae_J : ∀ᵐ x : E d, Tendsto (fun m => molVec (εm m) J x) atTop (𝓝 (J x)) :=
    ae_tendsto_of_summable_L1_norm
      (fun m => (molVec_integrable (hεm_pos m) hρw_int).sub hρw_int) h3m
  have hae_G : ∀ᵐ x : E d, Tendsto (fun m => molReal (εm m) G x) atTop (𝓝 (G x)) :=
    ae_tendsto_of_summable_L1_norm
      (fun m => (molReal_integrable (hεm_pos m) hG_int).sub hG_int) h4m
  have hae_not_fr : ∀ᵐ x : E d, x ∉ frontier Ω := by
    rw [ae_iff]
    simpa using volume_frontier_eq_zero hd hr hΩ hfr
  set F : E d → ℝ := fun x => ρ₀ x * inner ℝ (v₀ x) (w₀ x)
  have hF_dom : ∀ x, |F x| ≤ G x := fun x => by
    dsimp only [F, G, g1, g2]
    rw [abs_mul, abs_of_nonneg (hρ_nn x)]
    have hcs : |inner ℝ (v₀ x) (w₀ x)| ≤ (1 / 2 : ℝ) * (‖v₀ x‖ ^ 2 + ‖w₀ x‖ ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖v₀ x‖ - ‖w₀ x‖)])
    calc ρ₀ x * |inner ℝ (v₀ x) (w₀ x)|
        ≤ ρ₀ x * ((1 / 2 : ℝ) * (‖v₀ x‖ ^ 2 + ‖w₀ x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (hρ_nn x)
      _ = (1 / 2 : ℝ) * (ρ₀ x * ‖v₀ x‖ ^ 2 + ρ₀ x * ‖w₀ x‖ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (ρt x * ‖vt x‖ ^ 2 + ρ₀ x * ‖w₀ x‖ ^ 2) := by
          by_cases hx : x ∈ Ω
          · rw [(hρt_Ω x hx).1, (hρt_Ω x hx).2]
          · rw [hρ_out x hx, zero_mul, zero_mul, add_zero, add_zero, mul_zero]
            exact mul_nonneg (by norm_num) (mul_nonneg (hρt_nn x) (sq_nonneg _))
  have hF_int : Integrable F := by
    have hmeas : AEStronglyMeasurable F volume := by
      have heq : F = fun x => if ρ₀ x = 0 then 0
          else (ρ₀ x)⁻¹ * inner ℝ (ρ₀ x • v₀ x) (ρ₀ x • w₀ x) := by
        ext x; dsimp only [F]
        by_cases h0 : ρ₀ x = 0
        · simp [h0]
        · rw [if_neg h0, inner_smul_left, inner_smul_right, conj_trivial]
          field_simp
      have heq2 : F = fun x => (ρ₀ x)⁻¹ * inner ℝ (ρ₀ x • v₀ x) (ρ₀ x • w₀ x) := by
        rw [heq]; ext x
        by_cases h0 : ρ₀ x = 0 <;> simp [h0]
      rw [heq2]
      exact hρ_int.aemeasurable.inv.aestronglyMeasurable.mul
        (hρv_int.aestronglyMeasurable.inner hρw_int.aestronglyMeasurable)
    exact Integrable.mono' hG_int hmeas
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hF_dom x)
  have hae_F : ∀ᵐ x : E d, Tendsto (fun m => Fε (εm m) x) atTop (𝓝 (F x)) := by
    filter_upwards [hae_ρt, hae_Gt, hae_J, hae_G, hae_not_fr] with x htρ htGt htJ htG hnfr
    by_cases hxΩ : x ∈ Ω
    · have hρeq := (hρt_Ω x hxΩ).1
      have hveq := (hρt_Ω x hxΩ).2
      by_cases hρ0 : ρ₀ x = 0
      · have hFx : F x = 0 := by simp [F, hρ0]
        have hGx : G x = 0 := by simp [G, g1, g2, hρeq, hρ0]
        rw [hFx]
        rw [hGx] at htG
        exact squeeze_zero_norm
          (fun m => by rw [Real.norm_eq_abs]; exact hFε_dom (hεm_pos m) x) htG
      · have hρtx : ρt x ≠ 0 := by rwa [hρeq]
        have hev_ne : ∀ᶠ m in atTop, molReal (εm m) ρt x ≠ 0 :=
          htρ.eventually (isOpen_ne.mem_nhds hρtx)
        have hlim : Tendsto (fun m =>
            inner ℝ (molVec (εm m) Gt x) (molVec (εm m) J x) / molReal (εm m) ρt x)
            atTop (𝓝 (inner ℝ (Gt x) (J x) / ρt x)) :=
          (htGt.inner htJ).div htρ hρtx
        have hval : inner ℝ (Gt x) (J x) / ρt x = F x := by
          dsimp only [Gt, J, F]
          rw [hρeq, hveq, inner_smul_left, inner_smul_right, conj_trivial]
          field_simp
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [hev_ne] with m hm
        simp [Fε, if_neg hm]
    · have hxcl : x ∉ closure Ω := fun hcl =>
        hnfr (by rw [hΩ_open.frontier_eq]; exact ⟨hcl, hxΩ⟩)
      obtain ⟨δx, hδx, hball_disj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxcl
      have hFx : F x = 0 := by simp [F, hρ_out x hxΩ]
      rw [hFx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hεm_tend.eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds hδx)] with m hm
      have hJ0 : molVec (εm m) J x = 0 := by
        unfold molVec
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hxy : ‖x - y‖ < εm m
        · have hy_not : y ∉ Ω := fun hyΩ =>
            hball_disj (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hxy.trans hm)
              (subset_closure hyΩ)
          simp [J, hρ_out y hy_not]
        · simp [molKernel_eq_zero_of_le (hεm_pos m) (le_of_not_gt hxy)]
      by_cases h0 : molReal (εm m) ρt x = 0 <;> simp [Fε, h0, hJ0]
  have hlim_int := tendsto_integral_of_dominated_seq
    (fun m => hFε_int (hεm_pos m)) hF_int
    (fun m => molReal_integrable (hεm_pos m) hG_int) hG_int
    (fun m x => hFε_dom (hεm_pos m) x) hF_dom hae_F hae_G
    (fun m => molReal_integral_eq (hεm_pos m) hG_int)
  have h0seq : ∀ m, ∫ x, Fε (εm m) x = 0 := fun m => hFε_zero (hεm_pos m)
  simp_rw [h0seq] at hlim_int
  exact tendsto_nhds_unique hlim_int tendsto_const_nhds

end Duality

/-! ## Section 5: Hilbert-space gradient closure in `L²(densityMeasure Ω ρ)` -/

section MainTheorem

open scoped Classical

lemma memLp_two_iff_integrable_weight {d : ℕ} {ρ₀ : E d → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ₀ x) (hρ_int : Integrable ρ₀)
    {u : E d → E d} (hu_meas : AEStronglyMeasurable u
      (volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)))
    (hu2 : MemLp u 2 (volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)))
    (hu_zero : ∀ x, ρ₀ x = 0 → u x = 0) :
    Integrable (fun x => ρ₀ x * ‖u x‖ ^ 2) ∧ Integrable (fun x => ρ₀ x • u x) := by
  set μ : Measure (E d) := volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)
  have hρ_aem : AEMeasurable (fun x => ENNReal.ofReal (ρ₀ x)) volume :=
    hρ_int.aemeasurable.ennreal_ofReal
  -- Obtain a Borel-measurable representative u' with u =ᵐ[μ] u'
  obtain ⟨u', hu'_sm, hu_ae⟩ := hu_meas

  -- Actually lintegral_eq_zero_iff on measurable superset
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hu_ae
  rw [withDensity_apply _ hN_meas] at hN_zero
  have hae_vol : ∀ᵐ x : E d, ρ₀ x = 0 ∨ u x = u' x := by
    have h0 : ∀ᵐ x ∂volume.restrict N, ENNReal.ofReal (ρ₀ x) = 0 :=
      (lintegral_eq_zero_iff' (hρ_aem.restrict)).mp hN_zero
    rw [ae_restrict_iff' hN_meas] at h0
    filter_upwards [h0] with x hx
    by_cases hxN : x ∈ N
    · left
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxN)) (hρ_nn x)
    · right
      by_contra hne; exact hxN (hN_sub hne)
  have hru_eq : (fun x => ρ₀ x • u x) =ᵐ[volume] (fun x => ρ₀ x • u' x) := by
    filter_upwards [hae_vol] with x hx
    rcases hx with h0 | heq
    · simp [h0]
    · simp [heq]
  have hru2_eq : (fun x => ρ₀ x * ‖u x‖ ^ 2) =ᵐ[volume] (fun x => ρ₀ x * ‖u' x‖ ^ 2) := by
    filter_upwards [hae_vol] with x hx
    rcases hx with h0 | heq
    · simp [h0]
    · simp [heq]
  have hu2_int_μ : Integrable (fun x => ‖u x‖ ^ 2) μ := hu2.integrable_norm_pow (by norm_num)
  have hu'2_int_μ : Integrable (fun x => ‖u' x‖ ^ 2) μ :=
    hu2_int_μ.congr (hu_ae.mono fun x hx => by dsimp only; rw [hx])
  have hlin_lt : (∫⁻ x, ENNReal.ofReal (ρ₀ x * ‖u' x‖ ^ 2)) < ⊤ := by
    have h1 : ∀ x, ENNReal.ofReal (ρ₀ x * ‖u' x‖ ^ 2) =
        ENNReal.ofReal (ρ₀ x) * ENNReal.ofReal (‖u' x‖ ^ 2) := fun x =>
      ENNReal.ofReal_mul (hρ_nn x)
    simp_rw [h1]
    have hmul := lintegral_withDensity_eq_lintegral_mul₀ hρ_aem
      ((hu'_sm.norm.aemeasurable.pow_const 2).ennreal_ofReal)
    dsimp only [Pi.mul_apply] at hmul
    rw [← hmul]
    simpa [HasFiniteIntegral, Real.norm_of_nonneg (sq_nonneg _)] using hu'2_int_μ.2
  have hru2_int' : Integrable (fun x => ρ₀ x * ‖u' x‖ ^ 2) := by
    refine ⟨hρ_int.aestronglyMeasurable.mul (hu'_sm.aestronglyMeasurable.norm.pow 2), ?_⟩
    unfold HasFiniteIntegral
    convert hlin_lt using 1
    congr 1; ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hρ_nn x) (sq_nonneg _))]
  have hru2_int : Integrable (fun x => ρ₀ x * ‖u x‖ ^ 2) := hru2_int'.congr hru2_eq.symm
  have hru_int : Integrable (fun x => ρ₀ x • u x) := by
    refine Integrable.mono' ((hρ_int.add hru2_int).const_mul (1 / 2))
      ((hρ_int.aestronglyMeasurable.smul hu'_sm.aestronglyMeasurable).congr hru_eq.symm)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ_nn x)]
    have : ‖u x‖ ≤ (1 / 2 : ℝ) * (1 + ‖u x‖ ^ 2) := by nlinarith [sq_nonneg (‖u x‖ - 1)]
    calc ρ₀ x * ‖u x‖ ≤ ρ₀ x * ((1 / 2 : ℝ) * (1 + ‖u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this (hρ_nn x)
      _ = (1 / 2 : ℝ) * (ρ₀ x + ρ₀ x * ‖u x‖ ^ 2) := by ring
  let _ := hu_zero
  exact ⟨hru2_int, hru_int⟩

lemma main_proof :
    ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (E d)), Ω.Nonempty →
      Bornology.IsBounded Ω → OMA.S_mo_503733.smoothDomain Ω →
      ∀ (ρ : E d → ℝ) (v : E d → E d),
        IntegrableOn ρ Ω → (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x) →
        (∫ x in Ω, ρ x) = 1 → OMA.S_mo_503733.hasLogDerivative Ω ρ v →
        MemLp v 2 (OMA.S_mo_503733.densityMeasure Ω ρ) →
        ∃ φ : ℕ → E d → ℝ,
          (∀ n, ContDiffOn ℝ 1 (φ n) (closure Ω)) ∧
          Tendsto (fun n =>
            ∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂(OMA.S_mo_503733.densityMeasure Ω ρ))
            atTop (𝓝 0) := by
  intro d hd Ω hΩ_ne hΩ_bdd ⟨r, hr, hΩ, hfr⟩ ρ v hρ_intOn hρ_ae _ hlog hv_lp
  have hΩ_open : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hr.continuous continuous_const
  set μ : Measure (E d) := OMA.S_mo_503733.densityMeasure Ω ρ
  -- Clean representative ρ₀ ≥ 0 everywhere, 0 off Ω, with μ = volume.withDensity (ofReal ρ₀)
  let ρ₀ : E d → ℝ := Ω.indicator fun x => max (ρ x) 0
  have hρ₀_nn : ∀ x, 0 ≤ ρ₀ x := fun x => by
    by_cases hx : x ∈ Ω
    · simp [ρ₀, indicator_of_mem hx]
    · simp [ρ₀, indicator_of_notMem hx]
  have hρ₀_out : ∀ x ∉ Ω, ρ₀ x = 0 := fun x hx => indicator_of_notMem hx _
  have hρ₀_ae_Ω : ρ₀ =ᵐ[volume.restrict Ω] ρ := by
    filter_upwards [hρ_ae, ae_restrict_mem hΩ_open.measurableSet] with x hx hmem
    simp [ρ₀, indicator_of_mem hmem, max_eq_left hx]
  have hρ₀_int : Integrable ρ₀ :=
    (integrable_indicator_iff hΩ_open.measurableSet).mpr
      (hρ_intOn.congr_fun_ae (hρ_ae.mono fun x hx => (max_eq_left hx).symm))
  have hμ_eq : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) := by
    change (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x)) = _
    have h1 : (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x)) =
        (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ₀ x)) :=
      withDensity_congr_ae (hρ₀_ae_Ω.symm.mono fun x hx => by dsimp only; rw [hx])
    rw [h1, ← withDensity_indicator hΩ_open.measurableSet (fun x => ENNReal.ofReal (ρ₀ x))]
    congr 1; ext x
    by_cases hx : x ∈ Ω <;> simp [ρ₀, hx]
  have : IsFiniteMeasure μ := by
    constructor
    rw [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 := hρ₀_int.2
    unfold HasFiniteIntegral at h1
    convert h1 using 1
    congr 1; ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (hρ₀_nn x)]
  -- Submodule of L²(μ; E d) consisting of gradients of C^∞(E d) functions
  have hgrad_lp : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → MemLp (gradient φ) 2 μ := by
    intro φ hφ
    have hgc : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hφ.continuous_fderiv (by simp))
    obtain ⟨Mφ, hMφ⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hgc.continuousOn
    refine MemLp.of_bound hgc.aestronglyMeasurable (max Mφ 0) ?_
    have hnull : μ (closure Ω)ᶜ = 0 := by
      rw [hμ_eq, withDensity_apply _ isClosed_closure.isOpen_compl.measurableSet]
      refine (lintegral_eq_zero_iff' (hρ₀_int.aemeasurable.ennreal_ofReal.restrict)).mpr ?_
      refine ae_restrict_of_forall_mem isClosed_closure.isOpen_compl.measurableSet fun x hx => ?_
      simp [hρ₀_out x (fun h => hx (subset_closure h))]
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    intro hxcl
    exact hx ((hMφ x hxcl).trans (le_max_left _ _))
  set S : Submodule ℝ (Lp (E d) 2 μ) :=
    { carrier := {g | ∃ (φ : E d → ℝ) (hφ : ContDiff ℝ ∞ φ),
        g = (hgrad_lp φ hφ).toLp (gradient φ)}
      add_mem' := by
        rintro _ _ ⟨φ1, h1, rfl⟩ ⟨φ2, h2, rfl⟩
        refine ⟨φ1 + φ2, h1.add h2, ?_⟩
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)

        apply ext_inner_right ℝ; intro u
        rw [Pi.add_apply, inner_add_left, inner_gradient_left, inner_gradient_left,
          inner_gradient_left]
        change _ = (fderiv ℝ (φ1 + φ2) x) u
        rw [((h1.differentiable (by simp) x).hasFDerivAt.add
          (h2.differentiable (by simp) x).hasFDerivAt).fderiv, add_apply]
      zero_mem' := by
        refine ⟨0, contDiff_const, ?_⟩
        have h0 : gradient (0 : E d → ℝ) = 0 := by
          ext x : 1; apply ext_inner_right ℝ; intro u
          rw [inner_gradient_left, Pi.zero_apply, inner_zero_left]
          change (fderiv ℝ (fun _ : E d => (0 : ℝ)) x) u = 0
          simp
        symm; simp [h0]
      smul_mem' := by
        rintro c _ ⟨φ, h1, rfl⟩
        refine ⟨c • φ, contDiff_const.smul h1, ?_⟩
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        apply ext_inner_right ℝ; intro u
        rw [Pi.smul_apply, inner_smul_left, conj_trivial, inner_gradient_left, inner_gradient_left]
        change _ = (fderiv ℝ (c • φ) x) u
        rw [((h1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv]
        simp }
  set K : Submodule ℝ (Lp (E d) 2 μ) := S.topologicalClosure
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  set vLp : Lp (E d) 2 μ := hv_lp.toLp v
  -- Prove vLp ∈ K by showing ∀ wLp ∈ Kᗮ, inner ℝ wLp vLp = 0
  have hv_in_K : vLp ∈ K := by
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro wLp hwLp
    -- Clean representatives v₀, w₀ vanishing where ρ₀ = 0
    let v₀ : E d → E d := fun x => if ρ₀ x = 0 then 0 else v x
    let w₀ : E d → E d := fun x => if ρ₀ x = 0 then 0 else (wLp : E d → E d) x

    -- Direct ae equality under μ: ∀ᵐ x ∂μ, ρ₀ x ≠ 0
    have hae_μ_pos : ∀ᵐ x ∂μ, ρ₀ x ≠ 0 := by
      obtain ⟨ρm, hρm_m, hρm_ae⟩ := hρ₀_int.aemeasurable
      have hset : {x | ρ₀ x = 0} ⊆ {x | ρ₀ x ≠ ρm x} ∪ {x | ρm x = 0} := fun x hx => by
        by_cases h : ρ₀ x = ρm x
        · exact Or.inr (h.symm.trans hx)
        · exact Or.inl h
      have hm1 : μ {x | ρ₀ x ≠ ρm x} = 0 := by
        rw [hμ_eq]
        exact withDensity_absolutelyContinuous volume _ hρm_ae
      have hm2 : μ {x | ρm x = 0} = 0 := by
        have hms : MeasurableSet {x | ρm x = 0} := hρm_m (measurableSet_singleton 0)
        rw [hμ_eq, withDensity_apply _ hms]
        refine (lintegral_eq_zero_iff' (hρ₀_int.aemeasurable.ennreal_ofReal.restrict)).mpr ?_
        filter_upwards [ae_restrict_of_ae hρm_ae, ae_restrict_mem hms] with x hx1 hx2
        simp [hx1, hx2]
      rw [ae_iff]
      exact measure_mono_null (fun x hx => hset (Classical.not_not.mp hx))
        (measure_union_null hm1 hm2)
    have hv₀_ae : v₀ =ᵐ[μ] v := hae_μ_pos.mono fun x hx => by simp [v₀, if_neg hx]
    have hw₀_ae : w₀ =ᵐ[μ] (wLp : E d → E d) :=
      hae_μ_pos.mono fun x hx => by simp [w₀, if_neg hx]
    have hv₀_lp : MemLp v₀ 2 (volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)) := by
      rw [← hμ_eq]; exact hv_lp.ae_eq hv₀_ae.symm
    have hw₀_lp : MemLp w₀ 2 (volume.withDensity fun x => ENNReal.ofReal (ρ₀ x)) := by
      rw [← hμ_eq]; exact (Lp.memLp wLp).ae_eq hw₀_ae.symm
    obtain ⟨hfish_int, hρv_int⟩ := memLp_two_iff_integrable_weight hρ₀_nn hρ₀_int
      hv₀_lp.1 hv₀_lp (fun x hx => by simp [v₀, hx])
    obtain ⟨hw2_int, hρw_int⟩ := memLp_two_iff_integrable_weight hρ₀_nn hρ₀_int
      hw₀_lp.1 hw₀_lp (fun x hx => by simp [w₀, hx])
    have hlog₀ : OMA.S_mo_503733.hasLogDerivative Ω ρ₀ v₀ := by
      refine ⟨hρv_int.integrableOn, fun φ hφ hcpt hsub e => ?_⟩
      have h1 : (∫ x in Ω, ρ₀ x * (fderiv ℝ φ x) e) = ∫ x in Ω, ρ x * (fderiv ℝ φ x) e :=
        integral_congr_ae (hρ₀_ae_Ω.mono fun x hx => by dsimp only; rw [hx])
      have h2 : (∫ x in Ω, φ x * ρ₀ x * inner ℝ (v₀ x) e) =
          ∫ x in Ω, φ x * ρ x * inner ℝ (v x) e :=
        integral_congr_ae (hρ₀_ae_Ω.mono fun x hx => by
          dsimp only [v₀]
          by_cases h0 : ρ₀ x = 0
          · rw [← hx, h0]; simp
          · rw [if_neg h0, hx])
      rw [h1, h2, hlog.2 φ hφ hcpt hsub e]
    -- Translate ∫ f dμ = ∫ ρ₀ * f dx for f(x) = inner ℝ (u x) (w₀ x)
    have hint_withDen : ∀ (u : E d → E d), MemLp u 2 μ →
        ∫ x, inner ℝ (u x) (w₀ x) ∂μ = ∫ x, ρ₀ x * inner ℝ (u x) (w₀ x) := by
      intro u hu
      obtain ⟨um, hum_sm, hum_ae⟩ := hu.1
      obtain ⟨wm, hwm_sm, hwm_ae⟩ := (Lp.memLp wLp).1
      have hw₀m_ae : w₀ =ᵐ[μ] wm := hw₀_ae.trans hwm_ae
      have h1 : ∫ x, inner ℝ (u x) (w₀ x) ∂μ = ∫ x, inner ℝ (um x) (wm x) ∂μ :=
        integral_congr_ae ((hum_ae.and hw₀m_ae).mono fun x ⟨h1, h2⟩ => by
          change inner ℝ (u x) (w₀ x) = inner ℝ (um x) (wm x)
          rw [h1, h2])
      have hwd := integral_withDensity_eq_integral_toReal_smul₀
        (μ := (volume : Measure (E d))) (f := fun x => ENNReal.ofReal (ρ₀ x))
        hρ₀_int.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
        (fun x => inner ℝ (um x) (wm x))
      rw [h1, hμ_eq, hwd]
      obtain ⟨Nu, hNu_sub, hNu_m, hNu_0⟩ :=
        exists_measurable_superset_of_null (hμ_eq ▸ hum_ae)
      obtain ⟨Nw, hNw_sub, hNw_m, hNw_0⟩ :=
        exists_measurable_superset_of_null (hμ_eq ▸ hw₀m_ae)
      rw [withDensity_apply _ hNu_m] at hNu_0
      rw [withDensity_apply _ hNw_m] at hNw_0
      have haeu : ∀ᵐ x ∂volume.restrict Nu, ENNReal.ofReal (ρ₀ x) = 0 :=
        (lintegral_eq_zero_iff' (hρ₀_int.aemeasurable.ennreal_ofReal.restrict)).mp hNu_0
      have haew : ∀ᵐ x ∂volume.restrict Nw, ENNReal.ofReal (ρ₀ x) = 0 :=
        (lintegral_eq_zero_iff' (hρ₀_int.aemeasurable.ennreal_ofReal.restrict)).mp hNw_0
      rw [ae_restrict_iff' hNu_m] at haeu
      rw [ae_restrict_iff' hNw_m] at haew
      refine integral_congr_ae ?_
      filter_upwards [haeu, haew] with x hxu hxw
      rw [ENNReal.toReal_ofReal (hρ₀_nn x), smul_eq_mul]
      by_cases h0 : ρ₀ x = 0
      · simp [h0]
      · have hnotu : x ∉ Nu := fun hm =>
          h0 (le_antisymm (ENNReal.ofReal_eq_zero.mp (hxu hm)) (hρ₀_nn x))
        have hnotw : x ∉ Nw := fun hm =>
          h0 (le_antisymm (ENNReal.ofReal_eq_zero.mp (hxw hm)) (hρ₀_nn x))
        have hequ : u x = um x := by by_contra h; exact hnotu (hNu_sub h)
        have heqw : w₀ x = wm x := by by_contra h; exact hnotw (hNw_sub h)
        rw [hequ, heqw]
    have hdiv0 : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ →
        ∫ x : E d, (fderiv ℝ φ x) (ρ₀ x • w₀ x) = 0 := by
      intro φ hφ
      have hg_in_K : (hgrad_lp φ hφ).toLp (gradient φ) ∈ K :=
        subset_closure ⟨φ, hφ, rfl⟩
      have horth : inner ℝ ((hgrad_lp φ hφ).toLp (gradient φ)) wLp = 0 :=
        (Submodule.mem_orthogonal K wLp).mp hwLp _ hg_in_K
      rw [L2.inner_def] at horth
      have hcongr : ∫ x, inner ℝ (gradient φ x) (w₀ x) ∂μ = 0 := by
        rw [← horth]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (hgrad_lp φ hφ), hw₀_ae] with x h1 h2
        rw [h1, h2]
      rw [hint_withDen (gradient φ) (hgrad_lp φ hφ)] at hcongr
      rw [← hcongr]
      congr 1; ext x
      rw [map_smul, smul_eq_mul, ← inner_gradient_left]
    have hmain0 := orthogonal_to_logDerivative hd hΩ_ne hΩ_bdd hr hΩ hfr
      hρ₀_nn hρ₀_out hρ₀_int hρv_int hfish_int hlog₀ hρw_int hw2_int hdiv0
    rw [real_inner_comm, L2.inner_def]
    have hcongr : ∫ x, inner ℝ ((vLp : E d → E d) x) ((wLp : E d → E d) x) ∂μ =
        ∫ x, inner ℝ (v₀ x) (w₀ x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hv_lp, hv₀_ae, hw₀_ae] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [hcongr, hint_withDen v₀ (hv_lp.ae_eq hv₀_ae.symm), hmain0]
  -- Extract sequence φ_n ∈ C^∞(E d) with ‖vLp - toLp(gradient (φ_n))‖ < 1 / (n + 1)
  have hex_seq : ∀ n : ℕ, ∃ (φ : E d → ℝ) (hφ : ContDiff ℝ ∞ φ),
      ‖vLp - (hgrad_lp φ hφ).toLp (gradient φ)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hcl : vLp ∈ closure (S : Set (Lp (E d) 2 μ)) := hv_in_K
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨g, ⟨φ, hφ, rfl⟩, hdist⟩ := hcl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, hφ, by rwa [dist_eq_norm] at hdist⟩
  choose φ hφ_cd hφ_lt using hex_seq
  refine ⟨φ, fun n => (hφ_cd n).contDiffOn.of_le (by simp), ?_⟩
  have hnorm_sq : ∀ n : ℕ,
      (∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂μ) =
        ‖vLp - (hgrad_lp (φ n) (hφ_cd n)).toLp (gradient (φ n))‖ ^ 2 := by
    intro n
    set diffLp := vLp - (hgrad_lp (φ n) (hφ_cd n)).toLp (gradient (φ n))
    have h1 : ‖diffLp‖ ^ 2 = inner ℝ diffLp diffLp := (real_inner_self_eq_norm_sq diffLp).symm
    rw [h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub vLp ((hgrad_lp (φ n) (hφ_cd n)).toLp (gradient (φ n))),
      MemLp.coeFn_toLp hv_lp,
      MemLp.coeFn_toLp (hgrad_lp (φ n) (hφ_cd n))] with x hs hv hg
    dsimp only [diffLp] at hs ⊢
    rw [hs, Pi.sub_apply, hv, hg, real_inner_self_eq_norm_sq]
  simp_rw [hnorm_sq]
  refine squeeze_zero (fun _ => sq_nonneg _)
    (fun n => (pow_le_pow_left₀ (norm_nonneg _) (hφ_lt n).le 2)) ?_
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.pow 2
  simpa only [zero_pow (by norm_num : 2 ≠ 0)] using ht

end MainTheorem

end Mo503733Proof

theorem OMA.solution : type_of% @OMA.S_mo_503733.main :=
  Mo503733Proof.main_proof
