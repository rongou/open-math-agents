/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Jacek Cyranka (upstream commit a018e5ad7a30996a47c3c401ade85e517d55d2ae).
Proof from @dzako (PR #162895, commit 2718424c122845402a4327cef5fbefde060f5a22).
Source: https://github.com/lefttosolve2/open-math-agents/blob/2718424c122845402a4327cef5fbefde060f5a22/proofs/mo-282934.lean
Changes: added source attribution and normalized line endings, and resolved Lean deprecation and linter warnings.
-/

import OMAStatements.S_mo_282934
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
Proof of `OMA.S_mo_282934.main`.

* For `d = 1`, `f'` is continuous and nonvanishing, hence has constant sign on `ℝ`.
  For every `η > 0`, the gradient descent iterates `x_n` are strictly monotone and must
  diverge to `±∞` (any finite limit would be a zero of `f'`), so `x_n / ‖x_n‖` is eventually
  constant equal to `±e_0`.
* For `d ≥ 2`, no such function `f` exists: bounded Hessian eigenvalue ratio forces a global
  minimizer! Specifically, restricting `f` to any 2-plane `x₀ + span(v, w)` through a point `x₀`
  where `∇² f(x₀) ≠ 0` gives a smooth convex function `g : ℝ² → ℝ` with `det ∇² g(0, 0) > 0`
  and `‖∇² g(p) u‖² ≤ K det(∇² g(p)) ‖u‖²`. If `∇ g(ℝ²)` were not dense in `ℝ²`, inverting
  around an omitted ball `B(p₀, δ)` gives a bounded smooth `K`-quasiregular map
  `H(p) = (∇ g(p) - p₀)⁻¹` that is injective on `{det ∇² g > 0}`. Its polar area functional
  `B(R) = ∫_0^R ∫_{-π}^π det(DH(r cos θ, r sin θ)) r dθ dr` satisfies simultaneously:
    - `B(R) ≤ (K / 2) R B'(R)` via Green's identity + Wirtinger's inequality, forcing
      `B(R) ≥ B(r₀) (R / r₀)^{2/K} → ∞`, and
    - `B(R) ≤ 4 / δ²` via the change-of-variables area formula,
  contradiction. Thus `∇ g(ℝ²)` is dense, so `f(x₀ + R_v v) > f(x₀) + 1` along every ray `v ∈ S^{d-1}`;
  compactness of `S^{d-1}` + convexity gives a global minimizer `x*` with `∇ f(x*) = 0`.
-/

namespace OMA.P_mo_282934

open OMA.S_mo_282934
open MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

-- ============================================================================
-- Section 1: The 1-dimensional case `d = 1`
-- ============================================================================

private lemma main_dim_one
    (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_grad_ne : ∀ x, gradient f x ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = 1 ∧
        Tendsto (fun n => (‖gdOrbit f η x₀ n‖)⁻¹ • gdOrbit f η x₀ n) atTop (𝓝 u) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hvec : ∀ x : EuclideanSpace ℝ (Fin 1), x = (x 0) • e₀ := by
    intro x
    ext i
    fin_cases i
    simp [e₀]
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := by
    intro x
    conv_lhs => rw [hvec x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  have hgrad_coord : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x 0 = inner ℝ (gradient f x) e₀ := by
    intro x
    dsimp [e₀]
    rw [EuclideanSpace.inner_single_right]
    simp
  let φ : ℝ → ℝ := fun t => f (t • e₀)
  let φ' : ℝ → ℝ := fun t => gradient f (t • e₀) 0
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hdiff : DifferentiableAt ℝ f (t • e₀) := (hf_smooth.differentiable (by decide)).differentiableAt
    have hgrad : HasGradientAt f (gradient f (t • e₀)) (t • e₀) := hdiff.hasGradientAt
    have hline : HasDerivAt (fun s : ℝ => s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt t hline
    have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (gradient f (t • e₀)) e₀ = φ' t := by
      simp [φ', hgrad_coord]
    rwa [hval] at hcomp
  have hφ'_cont : Continuous φ' := by
    have hgrad_cont : Continuous (gradient f) := by
      have hfd : Continuous (fderiv ℝ f) := hf_smooth.continuous_fderiv (by decide)
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp hfd
    have hev : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact hev.comp (hgrad_cont.comp (continuous_id.smul continuous_const))
  have hφ'_ne : ∀ t : ℝ, φ' t ≠ 0 := by
    intro t hzero
    apply hf_grad_ne (t • e₀)
    have h0 : gradient f (t • e₀) 0 = 0 := hzero
    rw [hvec (gradient f (t • e₀)), h0, zero_smul]
  have hsign : (∀ t : ℝ, 0 < φ' t) ∨ (∀ t : ℝ, φ' t < 0) := by
    rcases lt_or_gt_of_ne (hφ'_ne 0) with hneg | hpos
    · right
      intro t
      by_contra hge
      push Not at hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (φ' 0) (φ' t) := ⟨hneg.le, hge⟩
      rcases le_total 0 t with h0t | ht0
      · rcases intermediate_value_Icc h0t hφ'_cont.continuousOn h0_mem with ⟨c, _, hc⟩
        exact hφ'_ne c hc
      · rcases intermediate_value_Icc' ht0 hφ'_cont.continuousOn h0_mem with ⟨c, _, hc⟩
        exact hφ'_ne c hc
    · left
      intro t
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (φ' t) (φ' 0) := ⟨hle, hpos.le⟩
      rcases le_total 0 t with h0t | ht0
      · rcases intermediate_value_Icc' h0t hφ'_cont.continuousOn h0_mem with ⟨c, _, hc⟩
        exact hφ'_ne c hc
      · rcases intermediate_value_Icc ht0 hφ'_cont.continuousOn h0_mem with ⟨c, _, hc⟩
        exact hφ'_ne c hc
  refine ⟨1, zero_lt_one, fun η hη _ => ?_⟩
  let a : ℕ → ℝ := fun n => gdOrbit f η x₀ n 0
  have ha_step : ∀ n : ℕ, a (n + 1) = a n - η * φ' (a n) := by
    intro n
    dsimp [a, gdOrbit, φ']
    rw [← hvec (gdOrbit f η x₀ n)]
  rcases hsign with hpos | hneg
  · -- `φ' > 0`, so `a` is strictly decreasing and diverges to `-∞`, normalized iterates → `-e₀`.
    have hanti : Antitone a := antitone_nat_of_succ_le (fun n => by
      rw [ha_step]; linarith [mul_pos hη (hpos (a n))])
    have hunb : ∀ M : ℝ, ∃ N : ℕ, a N < M := by
      intro M
      by_contra hbdd
      push Not at hbdd
      have hbb : BddBelow (Set.range a) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
      have htend : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbb
      have htend1 : Tendsto (fun n => a (n + 1)) atTop (𝓝 (⨅ n, a n)) :=
        htend.comp (tendsto_add_atTop_nat 1)
      have hdiff_t : Tendsto (fun n => (a n - a (n + 1)) / η) atTop (𝓝 0) := by
        have h1 := (htend.sub htend1).div_const η
        simpa using h1
      have hφ_t : Tendsto (fun n => φ' (a n)) atTop (𝓝 (φ' (⨅ n, a n))) :=
        hφ'_cont.continuousAt.tendsto.comp htend
      have heq_fn : (fun n => (a n - a (n + 1)) / η) = fun n => φ' (a n) := by
        ext n; rw [ha_step]; field_simp [hη.ne']; ring
      rw [heq_fn] at hdiff_t
      have hzero : φ' (⨅ n, a n) = 0 := tendsto_nhds_unique hφ_t hdiff_t
      exact hφ'_ne _ hzero
    refine ⟨-e₀, by rw [norm_neg, he₀_norm], ?_⟩
    rcases hunb 0 with ⟨N, hN⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have han_neg : a n < 0 := lt_of_le_of_lt (hanti hn) hN
    have hgn : gdOrbit f η x₀ n = a n • e₀ := hvec _
    have hnorm : ‖gdOrbit f η x₀ n‖ = -a n := by
      rw [hnorm_eq, abs_of_neg han_neg]
    rw [hnorm, hgn, smul_smul]
    have hcoeff : (-a n)⁻¹ * a n = -1 := by field_simp [han_neg.ne]
    rw [hcoeff, neg_one_smul]
  · -- `φ' < 0`, so `a` is strictly increasing and diverges to `+∞`, normalized iterates → `e₀`.
    have hmono : Monotone a := monotone_nat_of_le_succ (fun n => by
      rw [ha_step]; linarith [mul_pos hη (neg_pos.mpr (hneg (a n)))])
    have hunb : ∀ M : ℝ, ∃ N : ℕ, M < a N := by
      intro M
      by_contra hbdd
      push Not at hbdd
      have hba : BddAbove (Set.range a) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
      have htend : Tendsto a atTop (𝓝 (⨆ n, a n)) := tendsto_atTop_ciSup hmono hba
      have htend1 : Tendsto (fun n => a (n + 1)) atTop (𝓝 (⨆ n, a n)) :=
        htend.comp (tendsto_add_atTop_nat 1)
      have hdiff_t : Tendsto (fun n => (a n - a (n + 1)) / η) atTop (𝓝 0) := by
        have h1 := (htend.sub htend1).div_const η
        simpa using h1
      have hφ_t : Tendsto (fun n => φ' (a n)) atTop (𝓝 (φ' (⨆ n, a n))) :=
        hφ'_cont.continuousAt.tendsto.comp htend
      have heq_fn : (fun n => (a n - a (n + 1)) / η) = fun n => φ' (a n) := by
        ext n; rw [ha_step]; field_simp [hη.ne']; ring
      rw [heq_fn] at hdiff_t
      have hzero : φ' (⨆ n, a n) = 0 := tendsto_nhds_unique hφ_t hdiff_t
      exact hφ'_ne _ hzero
    refine ⟨e₀, he₀_norm, ?_⟩
    rcases hunb 0 with ⟨N, hN⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have han_pos : 0 < a n := lt_of_lt_of_le hN (hmono hn)
    have hgn : gdOrbit f η x₀ n = a n • e₀ := hvec _
    have hnorm : ‖gdOrbit f η x₀ n‖ = a n := by
      rw [hnorm_eq, abs_of_pos han_pos]
    rw [hnorm, hgn, smul_smul, inv_mul_cancel₀ han_pos.ne', one_smul]

-- ============================================================================
-- Section 2: Wirtinger inequality on `[-π, π]` and 2D integral helpers
-- ============================================================================

private lemma fourier_neg_pi (n : ℤ) (x : ℝ) :
    fourier (T := Real.pi - (-Real.pi)) (-n) (x : AddCircle (Real.pi - (-Real.pi))) =
      Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have h2pi : ((Real.pi - (-Real.pi) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [h2pi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma wirtinger_interval {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ φ : ℝ, HasDerivAt g (g' φ) φ)
    (hper : g (-Real.pi) = g Real.pi)
    (hmean : ∫ φ in (-Real.pi)..Real.pi, g φ = 0) :
    ∫ φ in (-Real.pi)..Real.pi, (g φ) ^ 2 ≤ ∫ φ in (-Real.pi)..Real.pi, (g' φ) ^ 2 := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let gc : ℝ → ℂ := fun φ => (g φ : ℂ)
  let g'c : ℝ → ℂ := fun φ => (g' φ : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg
  have hg'c_cont : Continuous g'c := Complex.continuous_ofReal.comp hg'
  have hL2_g : MemLp gc 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hgc_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hgc_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hL2_g' : MemLp g'c 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg'c_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hg'c_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hpg := tsum_sq_fourierCoeffOn hpi hL2_g
  have hpg' := tsum_sq_fourierCoeffOn hpi hL2_g'
  have hc0 : fourierCoeffOn hpi gc 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp_rw [fourier_neg_pi, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
    have hint : ∫ φ in (-Real.pi)..Real.pi, gc φ = ((∫ φ in (-Real.pi)..Real.pi, g φ : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hint, hmean, Complex.ofReal_zero, smul_zero]
  have hcn : ∀ n : ℤ, fourierCoeffOn hpi g'c n = Complex.I * (n : ℂ) * fourierCoeffOn hpi gc n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp_rw [fourier_neg_pi, smul_eq_mul]
    have hderiv_prod : ∀ φ : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * gc x)
          (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ)) φ := by
      intro φ
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)))
          (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * (-Complex.I * (n : ℂ))) φ := by
        have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (n : ℂ) * (x : ℂ))
            (-Complex.I * (n : ℂ)) φ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (n : ℂ))
        exact hlin.cexp
      have h2 : HasDerivAt gc (g'c φ) φ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (hderiv φ))
      have hp := h1.mul h2
      have hv : Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * (-Complex.I * (n : ℂ)) * gc φ +
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ =
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ) := by ring
      rwa [hv] at hp
    have hc1 : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg'c_cont
    have hc2 : Continuous (fun φ : ℝ => Complex.I * (n : ℂ) *
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ)) :=
      continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hgc_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv_prod φ)
      ((hc1.sub hc2).intervalIntegrable (-Real.pi) Real.pi)
    have hbd_zero : Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) * gc Real.pi -
        Complex.exp (-Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) * gc (-Real.pi) = 0 := by
      have hexp_eq : Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        have harg : -Complex.I * (n : ℂ) * (Real.pi : ℂ) =
            -Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp_eq, show gc (-Real.pi) = gc Real.pi from congr_arg Complex.ofReal hper, sub_self]
    rw [hbd_zero, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    have hint_eq : ∫ φ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * g'c φ =
        Complex.I * (n : ℂ) * ∫ φ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * gc φ := by
      linear_combination hftc
    rw [hint_eq, Complex.real_smul, Complex.real_smul]
    ring
  have hterm_le : ∀ n : ℤ, ‖fourierCoeffOn hpi gc n‖ ^ 2 ≤ ‖fourierCoeffOn hpi g'c n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [hcn n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
      have h1 : (1 : ℝ) ≤ (|(n : ℝ)|) ^ 2 := by
        have hge : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have hge' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hge
        nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn hpi gc n‖]
  have hsum_le : ∑' n : ℤ, ‖fourierCoeffOn hpi gc n‖ ^ 2 ≤ ∑' n : ℤ, ‖fourierCoeffOn hpi g'c n‖ ^ 2 :=
    Summable.tsum_le_tsum hterm_le
      (hasSum_sq_fourierCoeffOn hpi hL2_g).summable
      (hasSum_sq_fourierCoeffOn hpi hL2_g').summable
  rw [hpg, hpg', smul_eq_mul, smul_eq_mul] at hsum_le
  have hnorm_g : ∀ φ : ℝ, ‖gc φ‖ ^ 2 = (g φ) ^ 2 := fun φ => by
    dsimp [gc]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g' : ∀ φ : ℝ, ‖g'c φ‖ ^ 2 = (g' φ) ^ 2 := fun φ => by
    dsimp [g'c]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_g, hnorm_g'] at hsum_le
  have hpos : 0 < (Real.pi - -Real.pi)⁻¹ := inv_pos.mpr (by linarith [Real.pi_pos])
  exact le_of_mul_le_mul_left hsum_le hpos

private lemma intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_intervalIntegral_of_continuous {f : ℝ → ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) :
    Continuous (fun r : ℝ => ∫ y in c..d, f r y) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => f q.1 q.2)
      (Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlen_pos : 0 < d - c + 1 := by linarith
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (d - c + 1)) (div_pos hε hlen_pos) with
    ⟨δ, hδ, hdist⟩
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun r hr => ?_⟩
  have hr_Icc : r ∈ Set.Icc (r₀ - 1) (r₀ + 1) := by
    rw [Real.dist_eq] at hr
    have hlt : |r - r₀| < 1 := lt_of_lt_of_le hr (min_le_left _ _)
    rcases abs_lt.mp hlt with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hr0_Icc : r₀ ∈ Set.Icc (r₀ - 1) (r₀ + 1) := ⟨by linarith, by linarith⟩
  have hcr : Continuous (fun y => f r y) := hf.comp (continuous_const.prodMk continuous_id)
  have hcr0 : Continuous (fun y => f r₀ y) := hf.comp (continuous_const.prodMk continuous_id)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcr.intervalIntegrable c d) (hcr0.intervalIntegrable c d)]
  have hbd : ∀ y ∈ Set.uIoc c d, ‖f r y - f r₀ y‖ ≤ ε / (d - c + 1) := by
    intro y hy
    rw [Set.uIoc_of_le hcd] at hy
    have hq1 : (r, y) ∈ Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d := ⟨hr_Icc, ⟨hy.1.le, hy.2⟩⟩
    have hq2 : (r₀, y) ∈ Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc c d := ⟨hr0_Icc, ⟨hy.1.le, hy.2⟩⟩
    have hd : dist (r, y) (r₀, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hr (min_le_right _ _)
    exact le_of_lt (by simpa [Real.dist_eq] using hdist (r, y) hq1 (r₀, y) hq2 hd)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
  calc |∫ y in c..d, (f r y - f r₀ y)| ≤ ε / (d - c + 1) * (d - c) := hnorm
    _ < ε / (d - c + 1) * (d - c + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
    _ = ε := div_mul_cancel₀ ε hlen_pos.ne'

-- ============================================================================
-- Section 3: 2D calculus, determinant of `ℝ × ℝ →L[ℝ] ℝ × ℝ`, and 2×2 algebra
-- ============================================================================

private noncomputable def dx2 (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => g (t, p.2)) p.1

private noncomputable def dy2 (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => g (p.1, t)) p.2

private lemma hasDerivAt_prod2 {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h1 : HasDerivAt f₁ d₁ x) (h2 : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t => (f₁ t, f₂ t)) (d₁, d₂) x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (d₁, d₂) =
      (ContinuousLinearMap.toSpanSingleton ℝ d₁).prod (ContinuousLinearMap.toSpanSingleton ℝ d₂) := by
    apply ContinuousLinearMap.ext_ring
    simp
  rw [heq]
  exact h1.hasFDerivAt.prodMk h2.hasFDerivAt

private lemma dx2_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    dx2 g p = fderiv ℝ g p (1, 0) := by
  have hd : DifferentiableAt ℝ g p := (hg.differentiable (by decide)).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_prod2 (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma dy2_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    dy2 g p = fderiv ℝ g p (0, 1) := by
  have hd : DifferentiableAt ℝ g p := (hg.differentiable (by decide)).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2
    (hasDerivAt_prod2 (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma fderiv_prod2_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p u : ℝ × ℝ) :
    fderiv ℝ g p u = dx2 g p * u.1 + dy2 g p * u.2 := by
  have hdecomp : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← dx2_eq_fderiv hg, ← dy2_eq_fderiv hg]
  ring

private lemma contDiff_dx2 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dx2 g) := by
  have heq : dx2 g = fun p => fderiv ℝ g p (1, 0) := funext (dx2_eq_fderiv hg)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd

private lemma contDiff_dy2 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dy2 g) := by
  have heq : dy2 g = fun p => fderiv ℝ g p (0, 1) := funext (dy2_eq_fderiv hg)
  rw [heq]
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd

private lemma dxy2_eq_dyx2 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    dy2 (dx2 g) p = dx2 (dy2 g) p := by
  have hsymm := (hg.contDiffAt (x := p)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  have h1 : dy2 (dx2 g) p = fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) := by
    rw [dy2_eq_fderiv (contDiff_dx2 hg)]
    have heq : dx2 g = fun q => fderiv ℝ g q (1, 0) := funext (dx2_eq_fderiv hg)
    rw [heq]
    have hfd_sm : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hfd : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hfd_sm.differentiable (by decide)).differentiableAt
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hfd.hasFDerivAt
    exact congr_arg (fun L => L (0, 1)) hcomp.fderiv
  have h2 : dx2 (dy2 g) p = fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) := by
    rw [dx2_eq_fderiv (contDiff_dy2 hg)]
    have heq : dy2 g = fun q => fderiv ℝ g q (0, 1) := funext (dy2_eq_fderiv hg)
    rw [heq]
    have hfd_sm : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hfd : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hfd_sm.differentiable (by decide)).differentiableAt
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hfd.hasFDerivAt
    exact congr_arg (fun L => L (1, 0)) hcomp.fderiv
  rw [h1, h2]
  exact hsymm.eq (0, 1) (1, 0)

private noncomputable def prodFin2Equiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

private lemma clm_det_prod (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun prodFin2Equiv
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    apply prodFin2Equiv.injective
    ext i; fin_cases i <;> simp [b, prodFin2Equiv]
  have hb1 : b 1 = (0, 1) := by
    apply prodFin2Equiv.injective
    ext i; fin_cases i <;> simp [b, prodFin2Equiv]
  simp [LinearMap.toMatrix_apply, b, prodFin2Equiv]

private lemma fderiv_prod2_vec {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (p u : ℝ × ℝ) :
    fderiv ℝ F p u =
      (dx2 (fun q => (F q).1) p * u.1 + dy2 (fun q => (F q).1) p * u.2,
       dx2 (fun q => (F q).2) p * u.1 + dy2 (fun q => (F q).2) p * u.2) := by
  have h1 : ContDiff ℝ ∞ (fun q => (F q).1) := contDiff_fst.comp hF
  have h2 : ContDiff ℝ ∞ (fun q => (F q).2) := contDiff_snd.comp hF
  have hd : DifferentiableAt ℝ F p := (hF.differentiable (by decide)).differentiableAt
  have hf1 : fderiv ℝ (fun q => (F q).1) p = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F p) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have hf2 : fderiv ℝ (fun q => (F q).2) p = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F p) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  ext
  · change ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F p)) u = _
    rw [← hf1, fderiv_prod2_apply h1]
  · change ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F p)) u = _
    rw [← hf2, fderiv_prod2_apply h2]

private lemma det_fderiv_prod2 {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ F p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      dx2 (fun q => (F q).1) p * dy2 (fun q => (F q).2) p -
      dy2 (fun q => (F q).1) p * dx2 (fun q => (F q).2) p := by
  rw [clm_det_prod]
  simp [fderiv_prod2_vec hF]

/-- Purely algebraic 2×2 symmetric PSD matrix inequality: if `λ_max ≤ K λ_min`,
then `0 ≤ ac - b²` and `‖H w‖² ≤ K (ac - b²) ‖w‖²` for every `w ∈ ℝ²`. -/
private lemma symm2_norm_sq_le_K_det {a b c K : ℝ} (hK : 1 ≤ K)
    (hpsd : ∀ u : ℝ × ℝ, 0 ≤ a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2)
    (hratio : ∀ u v : ℝ × ℝ,
      (v.1 ^ 2 + v.2 ^ 2) * (a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2) ≤
        K * (u.1 ^ 2 + u.2 ^ 2) * (a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2)) :
    0 ≤ a * c - b ^ 2 ∧
      ∀ w : ℝ × ℝ, (a * w.1 + b * w.2) ^ 2 + (b * w.1 + c * w.2) ^ 2 ≤
        K * (a * c - b ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by
  let r := Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  let lam2 := (a + c + r) / 2
  let lam1 := (a + c - r) / 2
  have hsum : lam1 + lam2 = a + c := by dsimp [lam1, lam2]; ring
  have hprod : lam1 * lam2 = a * c - b ^ 2 := by
    dsimp [lam1, lam2]
    linear_combination -hr2 / 4
  by_cases hr0 : r = 0
  · have hsum0 : (a - c) ^ 2 + 4 * b ^ 2 = 0 := by nlinarith [hr2, hr0]
    have ha_eq_c : a = c := by nlinarith [sq_nonneg (a - c), sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg b]
    subst ha_eq_c; subst hb0
    refine ⟨by nlinarith, fun w => ?_⟩
    nlinarith [sq_nonneg a, sq_nonneg w.1, sq_nonneg w.2]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    -- Construct explicit orthogonal eigenvectors `u_max, u_min` for `lam2, lam1`.
    have hlam_bound : 0 ≤ lam1 ∧ lam2 ≤ K * lam1 := by
      by_cases hac : c ≤ a
      · let d := r + (a - c)
        have hd_pos : 0 < d := by dsimp [d]; linarith
        let umax : ℝ × ℝ := (d, 2 * b)
        let umin : ℝ × ℝ := (-2 * b, d)
        have hnorm : d ^ 2 + (2 * b) ^ 2 = 2 * r * d := by
          dsimp [d]; linear_combination -hr2
        have hnorm_pos : 0 < d ^ 2 + (2 * b) ^ 2 := by nlinarith
        have hQmax : a * umax.1 ^ 2 + 2 * b * umax.1 * umax.2 + c * umax.2 ^ 2 =
            lam2 * (d ^ 2 + (2 * b) ^ 2) := by
          dsimp [umax, lam2, d]
          linear_combination -((r + a - c) / 2) * hr2
        have hQmin : a * umin.1 ^ 2 + 2 * b * umin.1 * umin.2 + c * umin.2 ^ 2 =
            lam1 * (d ^ 2 + (2 * b) ^ 2) := by
          dsimp [umin, lam1, d]
          linear_combination ((r + a - c) / 2) * hr2
        have hpsd_min := hpsd umin
        rw [hQmin] at hpsd_min
        have hlam1_nn : 0 ≤ lam1 := by nlinarith
        have hrat := hratio umax umin
        have hnu : umax.1 ^ 2 + umax.2 ^ 2 = d ^ 2 + (2 * b) ^ 2 := by dsimp [umax]
        have hnv : umin.1 ^ 2 + umin.2 ^ 2 = d ^ 2 + (2 * b) ^ 2 := by dsimp [umin]; ring
        rw [hnu, hnv, hQmax, hQmin] at hrat
        have hrat' : lam2 * (d ^ 2 + (2 * b) ^ 2) ^ 2 ≤ K * lam1 * (d ^ 2 + (2 * b) ^ 2) ^ 2 := by linarith
        exact ⟨hlam1_nn, le_of_mul_le_mul_right hrat' (by positivity)⟩
      · push Not at hac
        let d := r + (c - a)
        have hd_pos : 0 < d := by dsimp [d]; linarith
        let umax : ℝ × ℝ := (2 * b, d)
        let umin : ℝ × ℝ := (-d, 2 * b)
        have hnorm : (2 * b) ^ 2 + d ^ 2 = 2 * r * d := by
          dsimp [d]; linear_combination -hr2
        have hnorm_pos : 0 < (2 * b) ^ 2 + d ^ 2 := by nlinarith
        have hQmax : a * umax.1 ^ 2 + 2 * b * umax.1 * umax.2 + c * umax.2 ^ 2 =
            lam2 * ((2 * b) ^ 2 + d ^ 2) := by
          dsimp [umax, lam2, d]
          linear_combination -((r + c - a) / 2) * hr2
        have hQmin : a * umin.1 ^ 2 + 2 * b * umin.1 * umin.2 + c * umin.2 ^ 2 =
            lam1 * ((2 * b) ^ 2 + d ^ 2) := by
          dsimp [umin, lam1, d]
          linear_combination ((r + c - a) / 2) * hr2
        have hpsd_min := hpsd umin
        rw [hQmin] at hpsd_min
        have hlam1_nn : 0 ≤ lam1 := by nlinarith
        have hrat := hratio umax umin
        have hnu : umax.1 ^ 2 + umax.2 ^ 2 = (2 * b) ^ 2 + d ^ 2 := by dsimp [umax]
        have hnv : umin.1 ^ 2 + umin.2 ^ 2 = (2 * b) ^ 2 + d ^ 2 := by dsimp [umin]; ring
        rw [hnu, hnv, hQmax, hQmin] at hrat
        have hrat' : lam2 * ((2 * b) ^ 2 + d ^ 2) ^ 2 ≤ K * lam1 * ((2 * b) ^ 2 + d ^ 2) ^ 2 := by linarith
        exact ⟨hlam1_nn, le_of_mul_le_mul_right hrat' (by positivity)⟩
    rcases hlam_bound with ⟨hlam1_nn, hlam2_le⟩
    have hlam2_nn : 0 ≤ lam2 := by
      dsimp [lam1] at hlam1_nn
      dsimp [lam2]
      linarith [hlam1_nn, hr_nn]
    have hdet_nn : 0 ≤ a * c - b ^ 2 := by rw [← hprod]; positivity
    refine ⟨hdet_nn, fun w => ?_⟩
    -- Prove `Q(w) ≤ lam2 * (w.1^2 + w.2^2)` via completion of the square.
    have hQ_le : a * w.1 ^ 2 + 2 * b * w.1 * w.2 + c * w.2 ^ 2 ≤ lam2 * (w.1 ^ 2 + w.2 ^ 2) := by
      have hdiff : 2 * (lam2 * (w.1 ^ 2 + w.2 ^ 2) - (a * w.1 ^ 2 + 2 * b * w.1 * w.2 + c * w.2 ^ 2)) =
          (r - (a - c)) * w.1 ^ 2 - 4 * b * w.1 * w.2 + (r + (a - c)) * w.2 ^ 2 := by
        dsimp [lam2]; ring
      have hnonneg : 0 ≤ (r - (a - c)) * w.1 ^ 2 - 4 * b * w.1 * w.2 + (r + (a - c)) * w.2 ^ 2 := by
        by_cases h1 : 0 < r + (a - c)
        · have hsq : (r + (a - c)) * ((r - (a - c)) * w.1 ^ 2 - 4 * b * w.1 * w.2 + (r + (a - c)) * w.2 ^ 2) =
              ((r + (a - c)) * w.2 - 2 * b * w.1) ^ 2 := by
            linear_combination w.1 ^ 2 * hr2
          nlinarith [sq_nonneg ((r + (a - c)) * w.2 - 2 * b * w.1)]
        · have h2 : 0 < r - (a - c) := by linarith
          have hsq : (r - (a - c)) * ((r - (a - c)) * w.1 ^ 2 - 4 * b * w.1 * w.2 + (r + (a - c)) * w.2 ^ 2) =
              ((r - (a - c)) * w.1 - 2 * b * w.2) ^ 2 := by
            linear_combination w.2 ^ 2 * hr2
          nlinarith [sq_nonneg ((r - (a - c)) * w.1 - 2 * b * w.2)]
      linarith
    -- Cayley-Hamilton: `‖H w‖² = (lam1 + lam2) Q(w) - lam1 * lam2 * ‖w‖²`.
    have hCH : (a * w.1 + b * w.2) ^ 2 + (b * w.1 + c * w.2) ^ 2 =
        (lam1 + lam2) * (a * w.1 ^ 2 + 2 * b * w.1 * w.2 + c * w.2 ^ 2) -
          (lam1 * lam2) * (w.1 ^ 2 + w.2 ^ 2) := by
      rw [hsum, hprod]; ring
    have hstep1 : (a * w.1 + b * w.2) ^ 2 + (b * w.1 + c * w.2) ^ 2 ≤
        lam2 ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
      rw [hCH]
      nlinarith [hQ_le, hlam1_nn, hlam2_nn]
    have hstep2 : lam2 ^ 2 ≤ K * (lam1 * lam2) := by nlinarith
    rw [← hprod]
    calc (a * w.1 + b * w.2) ^ 2 + (b * w.1 + c * w.2) ^ 2
        ≤ lam2 ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := hstep1
      _ ≤ (K * (lam1 * lam2)) * (w.1 ^ 2 + w.2 ^ 2) :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = K * (lam1 * lam2) * (w.1 ^ 2 + w.2 ^ 2) := by ring

private lemma convex2d_line_hasDerivAt {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (p u : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (p.1 + s * u.1, p.2 + s * u.2))
      (dx2 g (p.1 + t * u.1, p.2 + t * u.2) * u.1 + dy2 g (p.1 + t * u.1, p.2 + t * u.2) * u.2) t := by
  have hd : DifferentiableAt ℝ g (p.1 + t * u.1, p.2 + t * u.2) :=
    (hg.differentiable (by decide)).differentiableAt
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s * u.1) u.1 t := by
    simpa using ((hasDerivAt_id t).mul_const u.1).const_add p.1
  have h2 : HasDerivAt (fun s : ℝ => p.2 + s * u.2) u.2 t := by
    simpa using ((hasDerivAt_id t).mul_const u.2).const_add p.2
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod2 h1 h2)
  rwa [fderiv_prod2_apply hg] at hcomp

private lemma convex2d_hessian_psd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hconv : ConvexOn ℝ Set.univ g) (p u : ℝ × ℝ) :
    0 ≤ dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2 := by
  let φ : ℝ → ℝ := fun s => g (p.1 + s * u.1, p.2 + s * u.2)
  let φ' : ℝ → ℝ := fun s =>
    dx2 g (p.1 + s * u.1, p.2 + s * u.2) * u.1 + dy2 g (p.1 + s * u.1, p.2 + s * u.2) * u.2
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have hpt : (p.1 + (a * s + b * t) * u.1, p.2 + (a * s + b * t) * u.2) =
        a • (p.1 + s * u.1, p.2 + s * u.2) + b • (p.1 + t * u.1, p.2 + t * u.2) := by
      ext
      · simp; linear_combination -p.1 * hab
      · simp; linear_combination -p.2 * hab
    show g (p.1 + (a * s + b * t) * u.1, p.2 + (a * s + b * t) * u.2) ≤
        a * g (p.1 + s * u.1, p.2 + s * u.2) + b * g (p.1 + t * u.1, p.2 + t * u.2)
    rw [hpt]
    exact hconv.2 trivial trivial ha hb hab
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := convex2d_line_hasDerivAt hg p u
  have hmono : Monotone φ' := by
    have hm := hφ_conv.monotoneOn_deriv (fun t _ => (hderiv1 t).differentiableAt)
    intro s t hst
    have h1 := hm (Set.mem_univ s) (Set.mem_univ t) hst
    rwa [(hderiv1 s).deriv, (hderiv1 t).deriv] at h1
  have hderiv2 : HasDerivAt φ'
      (dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2) 0 := by
    have hd1 := (convex2d_line_hasDerivAt (contDiff_dx2 hg) p u 0).mul_const u.1
    have hd2 := (convex2d_line_hasDerivAt (contDiff_dy2 hg) p u 0).mul_const u.2
    have hadd := hd1.add hd2
    have hsymm := dxy2_eq_dyx2 hg p
    have hv : (dx2 (dx2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.1 +
          dy2 (dx2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.2) * u.1 +
        (dx2 (dy2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.1 +
          dy2 (dy2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.2) * u.2 =
        dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2 := by
      simp only [zero_mul, add_zero, Prod.mk.eta]
      rw [← hsymm]; ring
    rwa [hv] at hadd
  have hnn : 0 ≤ deriv φ' 0 := hmono.deriv_nonneg
  rwa [hderiv2.deriv] at hnn

private lemma convex2d_grad_injOn_posDet
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hconv : ConvexOn ℝ Set.univ g)
    {K : ℝ} (_hK : 1 ≤ K)
    (hratio : ∀ p u v : ℝ × ℝ,
      (v.1 ^ 2 + v.2 ^ 2) * (dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2) ≤
        K * (u.1 ^ 2 + u.2 ^ 2) * (dx2 (dx2 g) p * v.1 ^ 2 + 2 * dy2 (dx2 g) p * v.1 * v.2 + dy2 (dy2 g) p * v.2 ^ 2))
    {p q : ℝ × ℝ}
    (hp : 0 < dx2 (dx2 g) p * dy2 (dy2 g) p - dy2 (dx2 g) p ^ 2)
    (heq : (dx2 g p, dy2 g p) = (dx2 g q, dy2 g q)) : p = q := by
  by_contra hne
  let u : ℝ × ℝ := (q.1 - p.1, q.2 - p.2)
  have hu_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    dsimp [u]
    by_contra hle
    push Not at hle
    have h1 : q.1 = p.1 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have h2 : q.2 = p.2 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    exact hne (Prod.ext h1.symm h2.symm)
  let φ : ℝ → ℝ := fun s => g (p.1 + s * u.1, p.2 + s * u.2)
  let φ' : ℝ → ℝ := fun s =>
    dx2 g (p.1 + s * u.1, p.2 + s * u.2) * u.1 + dy2 g (p.1 + s * u.1, p.2 + s * u.2) * u.2
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have hpt : (p.1 + (a * s + b * t) * u.1, p.2 + (a * s + b * t) * u.2) =
        a • (p.1 + s * u.1, p.2 + s * u.2) + b • (p.1 + t * u.1, p.2 + t * u.2) := by
      ext
      · simp; linear_combination -p.1 * hab
      · simp; linear_combination -p.2 * hab
    show g (p.1 + (a * s + b * t) * u.1, p.2 + (a * s + b * t) * u.2) ≤
        a * g (p.1 + s * u.1, p.2 + s * u.2) + b * g (p.1 + t * u.1, p.2 + t * u.2)
    rw [hpt]
    exact hconv.2 trivial trivial ha hb hab
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := convex2d_line_hasDerivAt hg p u
  have hmono : Monotone φ' := by
    have hm := hφ_conv.monotoneOn_deriv (fun t _ => (hderiv1 t).differentiableAt)
    intro s t hst
    have h1 := hm (Set.mem_univ s) (Set.mem_univ t) hst
    rwa [(hderiv1 s).deriv, (hderiv1 t).deriv] at h1
  have hφ'_01 : φ' 0 = φ' 1 := by
    dsimp [φ', u]
    have hpt1 : (p.1 + 1 * (q.1 - p.1), p.2 + 1 * (q.2 - p.2)) = q := by ext <;> ring
    have hpt0 : (p.1 + 0 * (q.1 - p.1), p.2 + 0 * (q.2 - p.2)) = p := by ext <;> ring
    rw [hpt0, hpt1]
    have hx : dx2 g p = dx2 g q := congr_arg Prod.fst heq
    have hy : dy2 g p = dy2 g q := congr_arg Prod.snd heq
    rw [hx, hy]
  have hφ'_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ' t = φ' 0 := by
    intro t ht
    have hle1 : φ' 0 ≤ φ' t := hmono ht.1
    have hle2 : φ' t ≤ φ' 1 := hmono ht.2
    linarith
  have hderiv2 : HasDerivAt φ'
      (dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2) 0 := by
    have hd1 := (convex2d_line_hasDerivAt (contDiff_dx2 hg) p u 0).mul_const u.1
    have hd2 := (convex2d_line_hasDerivAt (contDiff_dy2 hg) p u 0).mul_const u.2
    have hadd := hd1.add hd2
    have hsymm := dxy2_eq_dyx2 hg p
    have hv : (dx2 (dx2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.1 +
          dy2 (dx2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.2) * u.1 +
        (dx2 (dy2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.1 +
          dy2 (dy2 g) (p.1 + 0 * u.1, p.2 + 0 * u.2) * u.2) * u.2 =
        dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2 := by
      simp only [zero_mul, add_zero, Prod.mk.eta]
      rw [← hsymm]; ring
    rwa [hv] at hadd
  -- Compute right derivative of `φ'` at `0` using `φ' = φ' 0` on `[0, 1]`.
  have hderiv2_zero : dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2 = 0 := by
    have hwithin : HasDerivWithinAt φ'
        (dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2)
        (Set.Icc 0 1) 0 := hderiv2.hasDerivWithinAt
    have hconst_d : HasDerivWithinAt (fun _ : ℝ => φ' 0) 0 (Set.Icc 0 1) 0 :=
      hasDerivWithinAt_const 0 (Set.Icc 0 1) (φ' 0)
    have hwithin0 : HasDerivWithinAt φ' 0 (Set.Icc 0 1) 0 :=
      hconst_d.congr (fun t ht => hφ'_const t ht) rfl
    have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
    rw [← hwithin.derivWithin hud, hwithin0.derivWithin hud]
  have hQ_zero : ∀ w : ℝ × ℝ,
      dx2 (dx2 g) p * w.1 ^ 2 + 2 * dy2 (dx2 g) p * w.1 * w.2 + dy2 (dy2 g) p * w.2 ^ 2 = 0 := by
    intro w
    have hle := hratio p w u
    rw [hderiv2_zero, mul_zero] at hle
    have hnn := convex2d_hessian_psd hg hconv p w
    nlinarith
  have hdxx0 : dx2 (dx2 g) p = 0 := by simpa using hQ_zero (1, 0)
  have hdyy0 : dy2 (dy2 g) p = 0 := by simpa using hQ_zero (0, 1)
  have hdxy0 : dy2 (dx2 g) p = 0 := by
    have h := hQ_zero (1, 1)
    rw [hdxx0, hdyy0] at h
    linarith
  rw [hdxx0, hdyy0, hdxy0] at hp
  norm_num at hp

-- ============================================================================
-- Section 4: Core 2D theorem — `∇ g(ℝ²)` is dense in `ℝ²`
-- ============================================================================

private lemma polar_injOn (R : ℝ) :
    Set.InjOn (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  rintro ⟨r₁, θ₁⟩ ⟨⟨hr₁, _⟩, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨⟨hr₂, _⟩, hθ₂⟩ heq
  have hx : r₁ * Real.cos θ₁ = r₂ * Real.cos θ₂ := congr_arg Prod.fst heq
  have hy : r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂ := congr_arg Prod.snd heq
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    have hsq : (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 =
        (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 := by rw [hx, hy]
    linear_combination hsq - r₁ ^ 2 * h1 + r₂ ^ 2 * h2
  have hr : r₁ = r₂ := by nlinarith
  subst hr
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr₁.ne' hx
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr₁.ne' hy
  have hsub_sin : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
    have h1 : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      linarith [Real.sin_sq_add_cos_sq θ₂]
    have h2 : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      have hs := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      linarith
    have hsq0 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hθ_lt : |(θ₁ - θ₂) / 2| < Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hθ_zero : (θ₁ - θ₂) / 2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hgt : -Real.pi < (θ₁ - θ₂) / 2 := (abs_lt.mp hθ_lt).1
      have hpos' : 0 < Real.sin (-((θ₁ - θ₂) / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg, hsub_sin, neg_zero] at hpos'
      exact lt_irrefl 0 hpos'
    · have hlt : (θ₁ - θ₂) / 2 < Real.pi := (abs_lt.mp hθ_lt).2
      have hpos' : 0 < Real.sin ((θ₁ - θ₂) / 2) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      linarith
  exact Prod.ext rfl (by linarith)

private noncomputable def polarMap (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * Real.cos q.2, q.1 * Real.sin q.2)

private lemma contDiff_polarMap : ContDiff ℝ ∞ polarMap :=
  (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))

private noncomputable def det2 (H : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  dx2 (fun q => (H q).1) p * dy2 (fun q => (H q).2) p -
  dy2 (fun q => (H q).1) p * dx2 (fun q => (H q).2) p

private lemma continuous_det2 {H : ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ ∞ H) : Continuous (det2 H) := by
  have h1 : ContDiff ℝ ∞ (fun q => (H q).1) := contDiff_fst.comp hH
  have h2 : ContDiff ℝ ∞ (fun q => (H q).2) := contDiff_snd.comp hH
  unfold det2
  exact (((contDiff_dx2 h1).continuous).mul ((contDiff_dy2 h2).continuous)).sub
    (((contDiff_dy2 h1).continuous).mul ((contDiff_dx2 h2).continuous))

private lemma det_fderiv_comp_polar {H : ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ ∞ H) (q : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ (fun z => H (polarMap z)) q : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = det2 H (polarMap q) * q.1 := by
  have hH_d : DifferentiableAt ℝ H (polarMap q) := (hH.differentiable (by decide)).differentiableAt
  have hΦ_d : DifferentiableAt ℝ polarMap q := (contDiff_polarMap.differentiable (by decide)).differentiableAt
  have hcomp := (hH_d.hasFDerivAt.comp q hΦ_d.hasFDerivAt).fderiv
  change LinearMap.det ((fderiv ℝ (H ∘ polarMap) q) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
  rw [hcomp]
  change LinearMap.det ((fderiv ℝ H (polarMap q) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).comp
    (fderiv ℝ polarMap q : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) = _
  rw [LinearMap.det_comp, det_fderiv_prod2 hH, det_fderiv_prod2 contDiff_polarMap]
  have h1 : dx2 (fun z => (polarMap z).1) q = Real.cos q.2 := by
    simp [dx2, polarMap]
  have h2 : dy2 (fun z => (polarMap z).1) q = -q.1 * Real.sin q.2 := by
    unfold dy2 polarMap; rw [deriv_const_mul_field, Real.deriv_cos, mul_neg, neg_mul]
  have h3 : dx2 (fun z => (polarMap z).2) q = Real.sin q.2 := by
    simp [dx2, polarMap]
  have h4 : dy2 (fun z => (polarMap z).2) q = q.1 * Real.cos q.2 := by
    simp [dy2, polarMap]
  rw [h1, h2, h3, h4]
  have hsc := Real.sin_sq_add_cos_sq q.2
  have hΦ_det : Real.cos q.2 * (q.1 * Real.cos q.2) - -q.1 * Real.sin q.2 * Real.sin q.2 = q.1 := by
    linear_combination q.1 * hsc
  rw [hΦ_det]
  rfl

private lemma polar_green_identity {H : ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ ∞ H) (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (r, θ)) * r) =
      (1 / 2) * ∫ θ in (-Real.pi)..Real.pi,
        ((H (polarMap (R, θ))).1 * dy2 (fun q => (H (polarMap q)).2) (R, θ) -
         (H (polarMap (R, θ))).2 * dy2 (fun q => (H (polarMap q)).1) (R, θ)) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ × ℝ → ℝ × ℝ := fun q => H (polarMap q)
  have hF_sm : ContDiff ℝ ∞ F := hH.comp contDiff_polarMap
  let P : ℝ × ℝ → ℝ := fun q => (F q).1
  let Q : ℝ × ℝ → ℝ := fun q => (F q).2
  have hP_sm : ContDiff ℝ ∞ P := contDiff_fst.comp hF_sm
  have hQ_sm : ContDiff ℝ ∞ Q := contDiff_snd.comp hF_sm
  have hP_Q_det : ∀ q : ℝ × ℝ, dx2 P q * dy2 Q q - dy2 P q * dx2 Q q = det2 H (polarMap q) * q.1 := fun q => by
    rw [← det_fderiv_prod2 hF_sm q, det_fderiv_comp_polar hH q]
  let A₁ : ℝ × ℝ → ℝ := fun q => P q * dy2 Q q - Q q * dy2 P q
  let A₂ : ℝ × ℝ → ℝ := fun q => P q * dx2 Q q - Q q * dx2 P q
  have hA₁_sm : ContDiff ℝ ∞ A₁ := (hP_sm.mul (contDiff_dy2 hQ_sm)).sub (hQ_sm.mul (contDiff_dy2 hP_sm))
  have hA₂_sm : ContDiff ℝ ∞ A₂ := (hP_sm.mul (contDiff_dx2 hQ_sm)).sub (hQ_sm.mul (contDiff_dx2 hP_sm))
  have hpt_id : ∀ q : ℝ × ℝ, dx2 A₁ q - dy2 A₂ q = 2 * (det2 H (polarMap q) * q.1) := by
    intro q
    have hd1 : HasDerivAt (fun r => A₁ (r, q.2))
        (dx2 P q * dy2 Q q + P q * dx2 (dy2 Q) q - (dx2 Q q * dy2 P q + Q q * dx2 (dy2 P) q)) q.1 := by
      have h1 : HasDerivAt (fun r => P (r, q.2)) (dx2 P q) q.1 :=
        ((hP_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
          (hasDerivAt_prod2 (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).congr_deriv
          (by rw [← dx2_eq_fderiv hP_sm])
      have h2 : HasDerivAt (fun r => dy2 Q (r, q.2)) (dx2 (dy2 Q) q) q.1 :=
        (((contDiff_dy2 hQ_sm).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
          (hasDerivAt_prod2 (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).congr_deriv
          (by rw [← dx2_eq_fderiv (contDiff_dy2 hQ_sm)])
      have h3 : HasDerivAt (fun r => Q (r, q.2)) (dx2 Q q) q.1 :=
        ((hQ_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
          (hasDerivAt_prod2 (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).congr_deriv
          (by rw [← dx2_eq_fderiv hQ_sm])
      have h4 : HasDerivAt (fun r => dy2 P (r, q.2)) (dx2 (dy2 P) q) q.1 :=
        (((contDiff_dy2 hP_sm).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
          (hasDerivAt_prod2 (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))).congr_deriv
          (by rw [← dx2_eq_fderiv (contDiff_dy2 hP_sm)])
      exact (h1.mul h2).sub (h3.mul h4)
    have hd2 : HasDerivAt (fun θ => A₂ (q.1, θ))
        (dy2 P q * dx2 Q q + P q * dy2 (dx2 Q) q - (dy2 Q q * dx2 P q + Q q * dy2 (dx2 P) q)) q.2 := by
      have h1 : HasDerivAt (fun θ => P (q.1, θ)) (dy2 P q) q.2 :=
        ((hP_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
          (hasDerivAt_prod2 (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).congr_deriv
          (by rw [← dy2_eq_fderiv hP_sm])
      have h2 : HasDerivAt (fun θ => dx2 Q (q.1, θ)) (dy2 (dx2 Q) q) q.2 :=
        (((contDiff_dx2 hQ_sm).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
          (hasDerivAt_prod2 (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).congr_deriv
          (by rw [← dy2_eq_fderiv (contDiff_dx2 hQ_sm)])
      have h3 : HasDerivAt (fun θ => Q (q.1, θ)) (dy2 Q q) q.2 :=
        ((hQ_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
          (hasDerivAt_prod2 (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).congr_deriv
          (by rw [← dy2_eq_fderiv hQ_sm])
      have h4 : HasDerivAt (fun θ => dx2 P (q.1, θ)) (dy2 (dx2 P) q) q.2 :=
        (((contDiff_dx2 hP_sm).differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
          (hasDerivAt_prod2 (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).congr_deriv
          (by rw [← dy2_eq_fderiv (contDiff_dx2 hP_sm)])
      exact (h1.mul h2).sub (h3.mul h4)
    have he1 := hd1.deriv
    have he2 := hd2.deriv
    change dx2 A₁ q - dy2 A₂ q = _
    rw [show dx2 A₁ q = _ from he1, show dy2 A₂ q = _ from he2,
      dxy2_eq_dyx2 hQ_sm q, dxy2_eq_dyx2 hP_sm q]
    linarith [hP_Q_det q]
  have hA₁_zero : ∀ θ : ℝ, A₁ (0, θ) = 0 := fun θ => by
    have hP0 : dy2 P (0, θ) = 0 := by unfold dy2 P F polarMap; simp only [zero_mul, deriv_const']
    have hQ0 : dy2 Q (0, θ) = 0 := by unfold dy2 Q F polarMap; simp only [zero_mul, deriv_const']
    dsimp [A₁]; rw [hP0, hQ0]; ring
  have hA₂_per : ∀ r : ℝ, A₂ (r, Real.pi) = A₂ (r, -Real.pi) := fun r => by
    have hΦ_per : ∀ t : ℝ, polarMap (t, Real.pi) = polarMap (t, -Real.pi) := fun t => by
      dsimp [polarMap]; rw [Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
    have hP_eq : P (r, Real.pi) = P (r, -Real.pi) := by dsimp [P, F]; rw [hΦ_per]
    have hQ_eq : Q (r, Real.pi) = Q (r, -Real.pi) := by dsimp [Q, F]; rw [hΦ_per]
    have hdxP_eq : dx2 P (r, Real.pi) = dx2 P (r, -Real.pi) := by unfold dx2 P F; congr 1; ext t; rw [hΦ_per]
    have hdxQ_eq : dx2 Q (r, Real.pi) = dx2 Q (r, -Real.pi) := by unfold dx2 Q F; congr 1; ext t; rw [hΦ_per]
    dsimp [A₂]; rw [hP_eq, hQ_eq, hdxP_eq, hdxQ_eq]
  have hdxA₁_cont : Continuous (dx2 A₁) := (contDiff_dx2 hA₁_sm).continuous
  have hdyA₂_cont : Continuous (dy2 A₂) := (contDiff_dy2 hA₂_sm).continuous
  have hint1 : (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, dx2 A₁ (r, θ)) =
      ∫ θ in (-Real.pi)..Real.pi, A₁ (R, θ) := by
    rw [intervalIntegral_swap_of_continuous hR hpi_le hdxA₁_cont]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => A₁ (r, θ)) (f' := fun r => dx2 A₁ (r, θ))
      (fun r _ => ((hA₁_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_prod2 (hasDerivAt_id' r) (hasDerivAt_const r θ))).congr_deriv
        (by rw [← dx2_eq_fderiv hA₁_sm]))
      ((hdxA₁_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 R)
    rw [hftc, hA₁_zero θ, sub_zero]
  have hint2 : (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, dy2 A₂ (r, θ)) = 0 := by
    have hinner : ∀ r : ℝ, ∫ θ in (-Real.pi)..Real.pi, dy2 A₂ (r, θ) = 0 := fun r => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => A₂ (r, θ)) (f' := fun θ => dy2 A₂ (r, θ))
        (fun θ _ => ((hA₂_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
          (hasDerivAt_prod2 (hasDerivAt_const θ r) (hasDerivAt_id' θ))).congr_deriv
          (by rw [← dy2_eq_fderiv hA₂_sm]))
        ((hdyA₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-Real.pi) Real.pi)
      rw [hftc, hA₂_per r, sub_self]
    simp [hinner]
  have hcomb : 2 * (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (r, θ)) * r) =
      ∫ θ in (-Real.pi)..Real.pi, A₁ (R, θ) := by
    calc 2 * (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (r, θ)) * r)
        = ∫ r in (0 : ℝ)..R, 2 * ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (r, θ)) * r := by
            rw [← intervalIntegral.integral_const_mul]
      _ = ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, (dx2 A₁ (r, θ) - dy2 A₂ (r, θ)) := by
            refine intervalIntegral.integral_congr (fun r _ => ?_)
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr (fun θ _ => (hpt_id (r, θ)).symm)
      _ = (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, dx2 A₁ (r, θ)) -
          (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, dy2 A₂ (r, θ)) := by
            have hinner_sub : ∀ r : ℝ,
                (∫ θ in (-Real.pi)..Real.pi, (dx2 A₁ (r, θ) - dy2 A₂ (r, θ))) =
                (∫ θ in (-Real.pi)..Real.pi, dx2 A₁ (r, θ)) -
                (∫ θ in (-Real.pi)..Real.pi, dy2 A₂ (r, θ)) := fun r =>
              intervalIntegral.integral_sub
                ((hdxA₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
                ((hdyA₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
            simp_rw [hinner_sub]
            exact intervalIntegral.integral_sub
              ((continuous_intervalIntegral_of_continuous hpi_le hdxA₁_cont).intervalIntegrable 0 R)
              ((continuous_intervalIntegral_of_continuous hpi_le hdyA₂_cont).intervalIntegrable 0 R)
      _ = ∫ θ in (-Real.pi)..Real.pi, A₁ (R, θ) := by rw [hint1, hint2, sub_zero]
  linarith

private lemma polar_diff_ineq {H : ℝ × ℝ → ℝ × ℝ} {K : ℝ} (hH : ContDiff ℝ ∞ H)
    (hH_qr : ∀ p w : ℝ × ℝ, (fderiv ℝ H p w).1 ^ 2 + (fderiv ℝ H p w).2 ^ 2 ≤ K * det2 H p * (w.1 ^ 2 + w.2 ^ 2))
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (r, θ)) * r) ≤
      (K / 2) * R * ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (R, θ)) * R := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [polar_green_identity hH R hR]
  have hF_sm : ContDiff ℝ ∞ (fun q => H (polarMap q)) := hH.comp contDiff_polarMap
  have hP_sm : ContDiff ℝ ∞ (fun q => (H (polarMap q)).1) := contDiff_fst.comp hF_sm
  have hQ_sm : ContDiff ℝ ∞ (fun q => (H (polarMap q)).2) := contDiff_snd.comp hF_sm
  let pR : ℝ → ℝ := fun θ => (H (polarMap (R, θ))).1
  let qR : ℝ → ℝ := fun θ => (H (polarMap (R, θ))).2
  let pR' : ℝ → ℝ := fun θ => dy2 (fun q => (H (polarMap q)).1) (R, θ)
  let qR' : ℝ → ℝ := fun θ => dy2 (fun q => (H (polarMap q)).2) (R, θ)
  have hpR_c : Continuous pR := hP_sm.continuous.comp (continuous_const.prodMk continuous_id)
  have hqR_c : Continuous qR := hQ_sm.continuous.comp (continuous_const.prodMk continuous_id)
  have hpR'_c : Continuous pR' := (contDiff_dy2 hP_sm).continuous.comp (continuous_const.prodMk continuous_id)
  have hqR'_c : Continuous qR' := (contDiff_dy2 hQ_sm).continuous.comp (continuous_const.prodMk continuous_id)
  have hpR_d : ∀ θ, HasDerivAt pR (pR' θ) θ := fun θ =>
    ((hP_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_prod2 (hasDerivAt_const θ R) (hasDerivAt_id' θ))).congr_deriv
      (by rw [← dy2_eq_fderiv hP_sm])
  have hqR_d : ∀ θ, HasDerivAt qR (qR' θ) θ := fun θ =>
    ((hQ_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_prod2 (hasDerivAt_const θ R) (hasDerivAt_id' θ))).congr_deriv
      (by rw [← dy2_eq_fderiv hQ_sm])
  have hΦ_per : polarMap (R, -Real.pi) = polarMap (R, Real.pi) := by
    dsimp [polarMap]; rw [Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
  have hpR_per : pR (-Real.pi) = pR Real.pi := by dsimp [pR]; rw [hΦ_per]
  have hqR_per : qR (-Real.pi) = qR Real.pi := by dsimp [qR]; rw [hΦ_per]
  let pbar : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, pR θ
  let qbar : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, qR θ
  have hp_mean : ∫ θ in (-Real.pi)..Real.pi, (pR θ - pbar) = 0 := by
    rw [intervalIntegral.integral_sub (hpR_c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [pbar]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2pi]; field_simp [Real.pi_pos.ne']; ring
  have hq_mean : ∫ θ in (-Real.pi)..Real.pi, (qR θ - qbar) = 0 := by
    rw [intervalIntegral.integral_sub (hqR_c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [qbar]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2pi]; field_simp [Real.pi_pos.ne']; ring
  have hwirt_p : ∫ θ in (-Real.pi)..Real.pi, (pR θ - pbar) ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, (pR' θ) ^ 2 :=
    wirtinger_interval (hpR_c.sub continuous_const) hpR'_c (fun θ => (hpR_d θ).sub_const pbar)
      (by rw [hpR_per]) hp_mean
  have hwirt_q : ∫ θ in (-Real.pi)..Real.pi, (qR θ - qbar) ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, (qR' θ) ^ 2 :=
    wirtinger_interval (hqR_c.sub continuous_const) hqR'_c (fun θ => (hqR_d θ).sub_const qbar)
      (by rw [hqR_per]) hq_mean
  have hp'_zero : ∫ θ in (-Real.pi)..Real.pi, pR' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hpR_d θ) (hpR'_c.intervalIntegrable _ _),
      hpR_per, sub_self]
  have hq'_zero : ∫ θ in (-Real.pi)..Real.pi, qR' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hqR_d θ) (hqR'_c.intervalIntegrable _ _),
      hqR_per, sub_self]
  have hshift : (∫ θ in (-Real.pi)..Real.pi, (pR θ * qR' θ - qR θ * pR' θ)) =
      ∫ θ in (-Real.pi)..Real.pi, ((pR θ - pbar) * qR' θ - (qR θ - qbar) * pR' θ) := by
    have hdiff : (fun θ => (pR θ * qR' θ - qR θ * pR' θ) -
          ((pR θ - pbar) * qR' θ - (qR θ - qbar) * pR' θ)) =
        fun θ => pbar * qR' θ - qbar * pR' θ := by ext θ; ring
    have hc1 : Continuous (fun θ => pR θ * qR' θ - qR θ * pR' θ) :=
      (hpR_c.mul hqR'_c).sub (hqR_c.mul hpR'_c)
    have hc2 : Continuous (fun θ => (pR θ - pbar) * qR' θ - (qR θ - qbar) * pR' θ) :=
      ((hpR_c.sub continuous_const).mul hqR'_c).sub ((hqR_c.sub continuous_const).mul hpR'_c)
    have hsub := intervalIntegral.integral_sub (μ := volume) (hc1.intervalIntegrable (-Real.pi) Real.pi)
      (hc2.intervalIntegrable (-Real.pi) Real.pi)
    rw [hdiff] at hsub
    have hzero : ∫ θ in (-Real.pi)..Real.pi, (pbar * qR' θ - qbar * pR' θ) = 0 := by
      have h1 := intervalIntegral.integral_sub (μ := volume)
        (f := fun θ => pbar * qR' θ) (g := fun θ => qbar * pR' θ)
        ((continuous_const.mul hqR'_c).intervalIntegrable (-Real.pi) Real.pi)
        ((continuous_const.mul hpR'_c).intervalIntegrable (-Real.pi) Real.pi)
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hq'_zero, hp'_zero, mul_zero, mul_zero, sub_self]
    linarith
  have hstep1 : (1 / 2) * (∫ θ in (-Real.pi)..Real.pi, (pR θ * qR' θ - qR θ * pR' θ)) ≤
      (1 / 2) * ∫ θ in (-Real.pi)..Real.pi, (pR' θ ^ 2 + qR' θ ^ 2) := by
    rw [hshift]
    have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        (pR θ - pbar) * qR' θ - (qR θ - qbar) * pR' θ ≤
          (1 / 2) * ((pR θ - pbar) ^ 2 + qR' θ ^ 2 + (qR θ - qbar) ^ 2 + pR' θ ^ 2) := fun θ _ => by
      nlinarith [sq_nonneg ((pR θ - pbar) - qR' θ), sq_nonneg ((qR θ - qbar) + pR' θ)]
    have hcL : Continuous (fun θ => (pR θ - pbar) * qR' θ - (qR θ - qbar) * pR' θ) :=
      ((hpR_c.sub continuous_const).mul hqR'_c).sub ((hqR_c.sub continuous_const).mul hpR'_c)
    have hcR : Continuous (fun θ => (1 / 2) * ((pR θ - pbar) ^ 2 + qR' θ ^ 2 + (qR θ - qbar) ^ 2 + pR' θ ^ 2)) :=
      continuous_const.mul (((((hpR_c.sub continuous_const).pow 2).add (hqR'_c.pow 2)).add
        ((hqR_c.sub continuous_const).pow 2)).add (hpR'_c.pow 2))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hpi_le (hcL.intervalIntegrable _ _)
      (hcR.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsplit : (∫ θ in (-Real.pi)..Real.pi, ((pR θ - pbar) ^ 2 + qR' θ ^ 2 + (qR θ - qbar) ^ 2 + pR' θ ^ 2)) =
        (∫ θ in (-Real.pi)..Real.pi, (pR θ - pbar) ^ 2) + (∫ θ in (-Real.pi)..Real.pi, qR' θ ^ 2) +
        (∫ θ in (-Real.pi)..Real.pi, (qR θ - qbar) ^ 2) + (∫ θ in (-Real.pi)..Real.pi, pR' θ ^ 2) := by
      have i1 : IntervalIntegrable (fun θ => (pR θ - pbar) ^ 2) volume (-Real.pi) Real.pi :=
        ((hpR_c.sub continuous_const).pow 2).intervalIntegrable (-Real.pi) Real.pi
      have i2 : IntervalIntegrable (fun θ => qR' θ ^ 2) volume (-Real.pi) Real.pi :=
        (hqR'_c.pow 2).intervalIntegrable (-Real.pi) Real.pi
      have i3 : IntervalIntegrable (fun θ => (qR θ - qbar) ^ 2) volume (-Real.pi) Real.pi :=
        ((hqR_c.sub continuous_const).pow 2).intervalIntegrable (-Real.pi) Real.pi
      have i4 : IntervalIntegrable (fun θ => pR' θ ^ 2) volume (-Real.pi) Real.pi :=
        (hpR'_c.pow 2).intervalIntegrable (-Real.pi) Real.pi
      rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2]
    have hsplit2 : (∫ θ in (-Real.pi)..Real.pi, (pR' θ ^ 2 + qR' θ ^ 2)) =
        (∫ θ in (-Real.pi)..Real.pi, pR' θ ^ 2) + (∫ θ in (-Real.pi)..Real.pi, qR' θ ^ 2) :=
      intervalIntegral.integral_add ((hpR'_c.pow 2).intervalIntegrable _ _) ((hqR'_c.pow 2).intervalIntegrable _ _)
    linarith
  have hstep2 : ∀ θ : ℝ, pR' θ ^ 2 + qR' θ ^ 2 ≤ K * R * (det2 H (polarMap (R, θ)) * R) := by
    intro θ
    have hH_d : DifferentiableAt ℝ H (polarMap (R, θ)) := (hH.differentiable (by decide)).differentiableAt
    have hΦ_d : HasDerivAt (fun t => polarMap (R, t)) (-R * Real.sin θ, R * Real.cos θ) θ :=
      hasDerivAt_prod2 (by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul R)
        (by simpa using (Real.hasDerivAt_sin θ).const_mul R)
    have hcomp := hH_d.hasFDerivAt.comp_hasDerivAt θ hΦ_d
    have hp_eq : pR' θ = (fderiv ℝ H (polarMap (R, θ)) (-R * Real.sin θ, R * Real.cos θ)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hcomp).deriv
    have hq_eq : qR' θ = (fderiv ℝ H (polarMap (R, θ)) (-R * Real.sin θ, R * Real.cos θ)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hcomp).deriv
    rw [hp_eq, hq_eq]
    have hqr := hH_qr (polarMap (R, θ)) (-R * Real.sin θ, R * Real.cos θ)
    have hwnorm : (-R * Real.sin θ) ^ 2 + (R * Real.cos θ) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hwnorm] at hqr
    linarith
  have hJ_c : Continuous (fun θ : ℝ => det2 H (polarMap (R, θ)) * R) :=
    ((continuous_det2 hH).comp (contDiff_polarMap.continuous.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hpi_le
    (((hpR'_c.pow 2).add (hqR'_c.pow 2)).intervalIntegrable (-Real.pi) Real.pi)
    ((continuous_const.mul hJ_c).intervalIntegrable (-Real.pi) Real.pi)
    (fun θ _ => hstep2 θ)
  change ∫ θ in (-Real.pi)..Real.pi, (pR' θ ^ 2 + qR' θ ^ 2) ≤
      ∫ θ in (-Real.pi)..Real.pi, (K * R) * (det2 H (polarMap (R, θ)) * R) at hmono2
  rw [intervalIntegral.integral_const_mul] at hmono2
  change 1 / 2 * ∫ θ in (-Real.pi)..Real.pi, (pR θ * qR' θ - qR θ * pR' θ) ≤
      K / 2 * R * ∫ θ in (-Real.pi)..Real.pi, det2 H (polarMap (R, θ)) * R
  linarith

private lemma polar_area_contradiction
    {H : ℝ × ℝ → ℝ × ℝ} {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hH_sm : ContDiff ℝ ∞ H)
    (hH_bdd : ∀ p : ℝ × ℝ, |(H p).1| ≤ 1 / δ ∧ |(H p).2| ≤ 1 / δ)
    (hdetDH_nn : ∀ p : ℝ × ℝ, 0 ≤ det2 H p)
    (hdetDH0 : 0 < det2 H (0, 0))
    (hH_qr : ∀ p w : ℝ × ℝ,
      (fderiv ℝ H p w).1 ^ 2 + (fderiv ℝ H p w).2 ^ 2 ≤ K * det2 H p * (w.1 ^ 2 + w.2 ^ 2))
    (hH_inj : Set.InjOn H {p | 0 < det2 H p}) : False := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let J : ℝ → ℝ → ℝ := fun r θ => det2 H (polarMap (r, θ)) * r
  have hdetDH_cont : Continuous (det2 H) := continuous_det2 hH_sm
  have hJ_cont : Continuous (fun q : ℝ × ℝ => J q.1 q.2) :=
    (hdetDH_cont.comp contDiff_polarMap.continuous).mul continuous_fst
  let B' : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, J r θ
  have hB'_cont : Continuous B' := continuous_intervalIntegral_of_continuous hpi_le hJ_cont
  let B : ℝ → ℝ := fun R => ∫ r in (0 : ℝ)..R, B' r
  have hB_deriv : ∀ R : ℝ, HasDerivAt B (B' R) R := fun R =>
    intervalIntegral.integral_hasDerivAt_right (hB'_cont.intervalIntegrable 0 R)
      (hB'_cont.stronglyMeasurableAtFilter volume (𝓝 R)) hB'_cont.continuousAt
  have hdiff_ineq : ∀ R : ℝ, 0 ≤ R → B R ≤ (K / 2) * R * B' R :=
    fun R hR => polar_diff_ineq hH_sm hH_qr R hR
  -- Step A: `B r₀ > 0` for some `r₀ > 0`.
  have hex_r0 : ∃ r₀ : ℝ, 0 < r₀ ∧ 0 < B r₀ := by
    have hopen0 : IsOpen {p : ℝ × ℝ | det2 H (0, 0) / 2 < det2 H p} :=
      isOpen_lt continuous_const hdetDH_cont
    rcases Metric.isOpen_iff.mp hopen0 (0, 0) (by show det2 H (0, 0) / 2 < det2 H (0, 0); linarith) with
      ⟨r₀, hr₀_pos, hball⟩
    refine ⟨r₀ / 2, by linarith, ?_⟩
    have hB'_lb : ∀ r ∈ Set.Icc (0 : ℝ) (r₀ / 2), (Real.pi * det2 H (0, 0)) * r ≤ B' r := by
      intro r hr
      have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, (det2 H (0, 0) / 2) * r ≤ J r θ := by
        intro θ _
        have hmem : polarMap (r, θ) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r₀ := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp [polarMap]
          rw [sub_zero, sub_zero, abs_mul, abs_mul, abs_of_nonneg hr.1]
          exact max_lt_iff.mpr
            ⟨lt_of_le_of_lt (mul_le_of_le_one_right hr.1 (Real.abs_cos_le_one θ)) (by linarith [hr.2]),
             lt_of_le_of_lt (mul_le_of_le_one_right hr.1 (Real.abs_sin_le_one θ)) (by linarith [hr.2])⟩
        have hgt : det2 H (0, 0) / 2 < det2 H (polarMap (r, θ)) := hball hmem
        dsimp [J]
        exact mul_le_mul_of_nonneg_right hgt.le hr.1
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hpi_le intervalIntegrable_const
        ((hJ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      change (Real.pi - -Real.pi) * (det2 H (0, 0) / 2 * r) ≤ B' r at hmono
      have heq : (Real.pi - -Real.pi) * (det2 H (0, 0) / 2 * r) = Real.pi * det2 H (0, 0) * r := by ring
      linarith
    have hmonoB := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ r₀ / 2)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 (r₀ / 2))
      (hB'_cont.intervalIntegrable 0 (r₀ / 2)) hB'_lb
    change ∫ r in (0 : ℝ)..(r₀ / 2), Real.pi * det2 H (0, 0) * r ≤ B (r₀ / 2) at hmonoB
    have hval : ∫ r in (0 : ℝ)..(r₀ / 2), Real.pi * det2 H (0, 0) * r =
        Real.pi * det2 H (0, 0) * ((r₀ / 2) ^ 2 / 2) := by
      have h1 : ∫ r in (0 : ℝ)..(r₀ / 2), r = (r₀ / 2) ^ 2 / 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => r ^ 2 / 2)
          (f' := fun r : ℝ => r) (fun r _ => by simpa using ((hasDerivAt_pow 2 r).div_const 2))
          (continuous_id.intervalIntegrable 0 (r₀ / 2))
        simpa using hftc
      rw [intervalIntegral.integral_const_mul, h1]
    rw [hval] at hmonoB
    have hpos_val : 0 < Real.pi * det2 H (0, 0) * ((r₀ / 2) ^ 2 / 2) := by
      have := Real.pi_pos; positivity
    linarith
  rcases hex_r0 with ⟨r₀, hr₀_pos, hBr₀_pos⟩
  -- Step B: Gronwall power lower bound `B R ≥ B r₀ * (R / r₀) ^ (2 / K)`.
  have hB_lb : ∀ R : ℝ, r₀ ≤ R → B r₀ * (R / r₀) ^ (2 / K) ≤ B R := by
    intro R hR
    let α : ℝ := 2 / K
    let ψB : ℝ → ℝ := fun r => r ^ (-α) * B r
    have hψB_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivAt ψB (r ^ (-α - 1) * (r * B' r - α * B r)) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hpow := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr_pos.ne')
      have hprod := hpow.mul (hB_deriv r)
      have hv : -α * r ^ (-α - 1) * B r + r ^ (-α) * B' r = r ^ (-α - 1) * (r * B' r - α * B r) := by
        have hrew : r ^ (-α) = r ^ (-α - 1) * r := by
          rw [← Real.rpow_add_one hr_pos.ne']; ring_nf
        rw [hrew]; ring
      rwa [hv] at hprod
    have hψB_mono : MonotoneOn ψB (Set.Ici r₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici r₀) ?_ ?_ ?_
      · exact (ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (lt_of_lt_of_le hr₀_pos hr).ne')).mul
          (fun r _ => (hB_deriv r).continuousAt.continuousWithinAt)
      · intro r hr
        exact (hψB_deriv r (lt_of_lt_of_le hr₀_pos (interior_subset hr))).differentiableAt.differentiableWithinAt
      · intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos (interior_subset hr)
        rw [(hψB_deriv r hr_pos).deriv]
        have h1 := hdiff_ineq r hr_pos.le
        have h2 : 0 ≤ r * B' r - α * B r := by
          dsimp [α]
          have hK_pos : 0 < K := by linarith
          have hmul : (2 / K) * B r ≤ (2 / K) * ((K / 2) * r * B' r) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hsimp : (2 / K) * ((K / 2) * r * B' r) = r * B' r := by field_simp [hK_pos.ne']
          linarith
        exact mul_nonneg (Real.rpow_nonneg hr_pos.le _) h2
    have hle := hψB_mono Set.self_mem_Ici hR hR
    dsimp [ψB] at hle
    have hR_pos : 0 < R := lt_of_lt_of_le hr₀_pos hR
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hR_pos.le α)
    have hR_cancel : R ^ α * (R ^ (-α) * B R) = B R := by
      rw [← mul_assoc, ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hL_eq : R ^ α * (r₀ ^ (-α) * B r₀) = B r₀ * (R / r₀) ^ α := by
      rw [Real.div_rpow hR_pos.le hr₀_pos.le, Real.rpow_neg hr₀_pos.le, div_eq_mul_inv]
      ring
    linarith
  -- Step C: Uniform upper bound `B R ≤ 4 / δ²` via area formula on `F = H ∘ polarMap`.
  have hB_ub : ∀ R : ℝ, 0 < R → B R ≤ 4 / δ ^ 2 := by
    intro R hR
    let F : ℝ × ℝ → ℝ × ℝ := fun q => H (polarMap q)
    have hF_sm : ContDiff ℝ ∞ F := hH_sm.comp contDiff_polarMap
    let rect : Set (ℝ × ℝ) := Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi
    let s : Set (ℝ × ℝ) := rect ∩ {q | 0 < det2 H (polarMap q)}
    have hs_open : IsOpen s :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const (hdetDH_cont.comp contDiff_polarMap.continuous))
    have hs_meas : MeasurableSet s := hs_open.measurableSet
    have hF_inj : Set.InjOn F s := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hΦ_eq : polarMap q₁ = polarMap q₂ := hH_inj hq₁.2 hq₂.2 heq
      exact polar_injOn R hq₁.1 hq₂.1 hΦ_eq
    have hF_deriv : ∀ q ∈ s, HasFDerivWithinAt F (fderiv ℝ F q) s q := fun q _ =>
      (hF_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      hs_meas hF_deriv hF_inj (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one, MeasureTheory.setIntegral_const] at hcov
    let box : Set (ℝ × ℝ) := Set.Icc (-(1 / δ)) (1 / δ) ×ˢ Set.Icc (-(1 / δ)) (1 / δ)
    have himg_sub : F '' s ⊆ box := by
      rintro _ ⟨q, _, rfl⟩
      rcases hH_bdd (polarMap q) with ⟨h1, h2⟩
      exact ⟨abs_le.mp h1, abs_le.mp h2⟩
    have hbox_vol : volume box = ENNReal.ofReal (4 / δ ^ 2) := by
      dsimp [box]
      have hside : volume (Set.Icc (-(1 / δ)) (1 / δ)) = ENNReal.ofReal (2 / δ) := by
        rw [Real.volume_Icc]
        congr 1; ring
      rw [Measure.volume_eq_prod, Measure.prod_prod, hside, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hvol_le : (volume (F '' s)).toReal ≤ 4 / δ ^ 2 := by
      have hle : volume (F '' s) ≤ volume box := measure_mono himg_sub
      rw [hbox_vol] at hle
      calc (volume (F '' s)).toReal ≤ (ENNReal.ofReal (4 / δ ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = 4 / δ ^ 2 := ENNReal.toReal_ofReal (by positivity)
    have hdet_eq_J : ∀ q ∈ rect, |(fderiv ℝ F q).det| = J q.1 q.2 := by
      intro q hq
      change |LinearMap.det (fderiv ℝ F q : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)| = J q.1 q.2
      rw [det_fderiv_comp_polar hH_sm q]
      exact abs_of_nonneg (mul_nonneg (hdetDH_nn (polarMap q)) hq.1.1.le)
    have hB_eq_rect : B R = ∫ q in rect, J q.1 q.2 ∂volume := by
      dsimp [B, B', rect]
      rw [intervalIntegral.integral_of_le hR.le]
      simp_rw [intervalIntegral.integral_of_le hpi_le]
      have hIoc_eq : (∫ r in Set.Ioc (0 : ℝ) R, ∫ θ in Set.Ioc (-Real.pi) Real.pi, J r θ) =
          ∫ q in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi, J q.1 q.2 ∂volume := by
        have hint : Integrable (fun q : ℝ × ℝ => J q.1 q.2)
            ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
          rw [Measure.prod_restrict]
          exact (hJ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rw [← MeasureTheory.integral_prod (fun q : ℝ × ℝ => J q.1 q.2) hint,
          Measure.prod_restrict, Measure.volume_eq_prod]
      rw [hIoc_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hrect_eq_s : ∫ q in rect, J q.1 q.2 ∂volume = ∫ q in s, J q.1 q.2 ∂volume := by
      rw [← MeasureTheory.integral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        ← MeasureTheory.integral_indicator hs_meas]
      congr 1; ext q
      by_cases hqr : q ∈ rect
      · by_cases hpos : 0 < det2 H (polarMap q)
        · have hqs : q ∈ s := ⟨hqr, hpos⟩
          rw [Set.indicator_of_mem hqr, Set.indicator_of_mem hqs]
        · have hnot : q ∉ s := fun h => hpos h.2
          have hzero : det2 H (polarMap q) = 0 := le_antisymm (not_lt.mp hpos) (hdetDH_nn (polarMap q))
          rw [Set.indicator_of_mem hqr, Set.indicator_of_notMem hnot]
          dsimp [J]; rw [hzero, zero_mul]
      · have hnot : q ∉ s := fun h => hqr h.1
        rw [Set.indicator_of_notMem hqr, Set.indicator_of_notMem hnot]
    have hs_eq : ∫ q in s, |(fderiv ℝ F q).det| ∂volume = ∫ q in s, J q.1 q.2 ∂volume :=
      MeasureTheory.setIntegral_congr_fun hs_meas (fun q hq => hdet_eq_J q hq.1)
    rw [hB_eq_rect, hrect_eq_s, ← hs_eq, ← hcov]
    exact hvol_le
  -- Step D: Contradiction as `R → ∞`.
  have hK_pos : 0 < K := by linarith
  have hα_pos : 0 < 2 / K := div_pos two_pos hK_pos
  have htend : Tendsto (fun R : ℝ => B r₀ * (R / r₀) ^ (2 / K)) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ => R / r₀) atTop atTop :=
      Tendsto.atTop_div_const hr₀_pos tendsto_id
    have h2 : Tendsto (fun R : ℝ => (R / r₀) ^ (2 / K)) atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp h1
    exact Filter.Tendsto.const_mul_atTop hBr₀_pos h2
  rcases (Filter.tendsto_atTop.mp htend (4 / δ ^ 2 + 1)).exists_forall_of_atTop with ⟨R₁, hR₁⟩
  let R := max R₁ r₀
  have h1 : 4 / δ ^ 2 + 1 ≤ B r₀ * (R / r₀) ^ (2 / K) := hR₁ R (le_max_left _ _)
  have h2 : B r₀ * (R / r₀) ^ (2 / K) ≤ B R := hB_lb R (le_max_right _ _)
  have h3 : B R ≤ 4 / δ ^ 2 := hB_ub R (lt_of_lt_of_le hr₀_pos (le_max_right _ _))
  linarith

private lemma convex2d_grad_dense
    (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hconv : ConvexOn ℝ Set.univ g)
    (K : ℝ) (hK : 1 ≤ K)
    (hratio : ∀ p u v : ℝ × ℝ,
      (v.1 ^ 2 + v.2 ^ 2) * (dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2) ≤
        K * (u.1 ^ 2 + u.2 ^ 2) * (dx2 (dx2 g) p * v.1 ^ 2 + 2 * dy2 (dx2 g) p * v.1 * v.2 + dy2 (dy2 g) p * v.2 ^ 2))
    (hdet0 : 0 < dx2 (dx2 g) (0, 0) * dy2 (dy2 g) (0, 0) - dy2 (dx2 g) (0, 0) ^ 2) :
    DenseRange (fun p : ℝ × ℝ => (dx2 g p, dy2 g p)) := by
  by_contra hnot_dense
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (dx2 g p, dy2 g p)
  -- Since `G` is not dense, it omits an open ball `B(p₀, δ)`.
  have hex_ball : ∃ p₀ : ℝ × ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ × ℝ, δ ^ 2 ≤ (dx2 g p - p₀.1) ^ 2 + (dy2 g p - p₀.2) ^ 2 := by
    rw [DenseRange, Metric.dense_iff] at hnot_dense
    push Not at hnot_dense
    rcases hnot_dense with ⟨p₀, δ, hδ, hdisj⟩
    refine ⟨p₀, δ, hδ, fun p => ?_⟩
    have hnot : G p ∉ Metric.ball p₀ δ := fun hmem =>
      Set.eq_empty_iff_forall_notMem.mp hdisj (G p) ⟨hmem, ⟨p, rfl⟩⟩
    rw [Metric.mem_ball, not_lt, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hnot
    have hmax := le_max_iff.mp hnot
    rcases hmax with h1 | h2
    · have : δ ^ 2 ≤ (dx2 g p - p₀.1) ^ 2 := by
        rw [← sq_abs (dx2 g p - p₀.1)]; nlinarith [abs_nonneg (dx2 g p - p₀.1)]
      nlinarith [sq_nonneg (dy2 g p - p₀.2)]
    · have : δ ^ 2 ≤ (dy2 g p - p₀.2) ^ 2 := by
        rw [← sq_abs (dy2 g p - p₀.2)]; nlinarith [abs_nonneg (dy2 g p - p₀.2)]
      nlinarith [sq_nonneg (dx2 g p - p₀.1)]
  rcases hex_ball with ⟨p₀, δ, hδ, hsep⟩
  -- Define shifted gradient `Gt` and inverted map `H = ψ ∘ Gt`.
  let Gt : ℝ × ℝ → ℝ × ℝ := fun p => (dx2 g p - p₀.1, dy2 g p - p₀.2)
  let ρ2 : ℝ × ℝ → ℝ := fun p => (Gt p).1 ^ 2 + (Gt p).2 ^ 2
  have hρ2_ge : ∀ p, δ ^ 2 ≤ ρ2 p := hsep
  have hρ2_pos : ∀ p, 0 < ρ2 p := fun p => lt_of_lt_of_le (by positivity) (hρ2_ge p)
  let H : ℝ × ℝ → ℝ × ℝ := fun p => ((Gt p).1 / ρ2 p, -(Gt p).2 / ρ2 p)
  have hGt1_sm : ContDiff ℝ ∞ (fun p => (Gt p).1) := (contDiff_dx2 hg).sub contDiff_const
  have hGt2_sm : ContDiff ℝ ∞ (fun p => (Gt p).2) := (contDiff_dy2 hg).sub contDiff_const
  have hρ2_sm : ContDiff ℝ ∞ ρ2 := (hGt1_sm.pow 2).add (hGt2_sm.pow 2)
  have hH1_sm : ContDiff ℝ ∞ (fun p => (H p).1) := hGt1_sm.div hρ2_sm (fun p => (hρ2_pos p).ne')
  have hH2_sm : ContDiff ℝ ∞ (fun p => (H p).2) := hGt2_sm.neg.div hρ2_sm (fun p => (hρ2_pos p).ne')
  have hH_sm : ContDiff ℝ ∞ H := hH1_sm.prodMk hH2_sm
  -- Boundedness of `H`.
  have hH_bdd : ∀ p : ℝ × ℝ, |(H p).1| ≤ 1 / δ ∧ |(H p).2| ≤ 1 / δ := by
    intro p
    have hsq : (H p).1 ^ 2 + (H p).2 ^ 2 = 1 / ρ2 p := by
      dsimp [H, ρ2]
      have hne : (Gt p).1 ^ 2 + (Gt p).2 ^ 2 ≠ 0 := (hρ2_pos p).ne'
      field_simp [hne]
    have hle : (H p).1 ^ 2 + (H p).2 ^ 2 ≤ (1 / δ) ^ 2 := by
      rw [hsq, one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (hρ2_ge p)
    have h1 : (H p).1 ^ 2 ≤ (1 / δ) ^ 2 := by nlinarith [sq_nonneg (H p).2]
    have h2 : (H p).2 ^ 2 ≤ (1 / δ) ^ 2 := by nlinarith [sq_nonneg (H p).1]
    constructor
    · rw [← sq_abs] at h1; nlinarith [abs_nonneg (H p).1, one_div_pos.mpr hδ]
    · rw [← sq_abs] at h2; nlinarith [abs_nonneg (H p).2, one_div_pos.mpr hδ]
  -- Derivatives and determinant of `H` via chain rule.
  let detDG : ℝ × ℝ → ℝ := fun p => dx2 (dx2 g) p * dy2 (dy2 g) p - dy2 (dx2 g) p ^ 2
  let detDH : ℝ × ℝ → ℝ := fun p =>
    dx2 (fun q => (H q).1) p * dy2 (fun q => (H q).2) p -
    dy2 (fun q => (H q).1) p * dx2 (fun q => (H q).2) p
  have hDH_formula : ∀ p w : ℝ × ℝ,
      let a := (Gt p).1
      let b := (Gt p).2
      let u₁ := dx2 (dx2 g) p * w.1 + dy2 (dx2 g) p * w.2
      let u₂ := dy2 (dx2 g) p * w.1 + dy2 (dy2 g) p * w.2
      fderiv ℝ H p w =
        (((b ^ 2 - a ^ 2) * u₁ - 2 * a * b * u₂) / (a ^ 2 + b ^ 2) ^ 2,
         (2 * a * b * u₁ + (b ^ 2 - a ^ 2) * u₂) / (a ^ 2 + b ^ 2) ^ 2) := by
    intro p w
    let ψ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
    have hH_comp : H = ψ ∘ Gt := rfl
    have hGt_sm : ContDiff ℝ ∞ Gt := hGt1_sm.prodMk hGt2_sm
    have hGt_diff : DifferentiableAt ℝ Gt p := (hGt_sm.differentiable (by decide)).differentiableAt
    let Lψ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((((Gt p).2 ^ 2 - (Gt p).1 ^ 2) / (ρ2 p) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        ((2 * (Gt p).1 * (Gt p).2) / (ρ2 p) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((2 * (Gt p).1 * (Gt p).2) / (ρ2 p) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (((Gt p).2 ^ 2 - (Gt p).1 ^ 2) / (ρ2 p) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hψ_at : HasFDerivAt ψ Lψ (Gt p) := by
      have hne : (Gt p).1 ^ 2 + (Gt p).2 ^ 2 ≠ 0 := (hρ2_pos p).ne'
      have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (Gt p) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (Gt p) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hden : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2)
          ((2 * (Gt p).1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * (Gt p).2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Gt p) := by
        have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2) ((2 * (Gt p).1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (Gt p) := by
          have h := ((hasDerivAt_pow 2 (Gt p).1).comp_hasFDerivAt (Gt p) hfst)
          have heq : ((2 : ℕ) * (Gt p).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
              (2 * (Gt p).1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
            apply ContinuousLinearMap.ext; intro v; simp
          rwa [heq] at h
        have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2) ((2 * (Gt p).2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Gt p) := by
          have h := ((hasDerivAt_pow 2 (Gt p).2).comp_hasFDerivAt (Gt p) hsnd)
          have heq : ((2 : ℕ) * (Gt p).2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ =
              (2 * (Gt p).2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
            apply ContinuousLinearMap.ext; intro v; simp
          rwa [heq] at h
        exact h1.add h2
      have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt (Gt p) hden
      have hψ1 := hfst.mul hinv
      have hψ2 := hsnd.neg.mul hinv
      have hprod := hψ1.prodMk hψ2
      have hprod' : HasFDerivAt ψ _ (Gt p) :=
        hprod.congr_of_eventuallyEq (Eventually.of_forall (fun z => by ext <;> simp [ψ, div_eq_mul_inv]))
      refine hprod'.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; ext <;> simp [Lψ, ρ2] <;> field_simp [hne] <;> ring
    have hcomp := hψ_at.comp p hGt_diff.hasFDerivAt
    have hGt_v : fderiv ℝ Gt p w =
        (dx2 (dx2 g) p * w.1 + dy2 (dx2 g) p * w.2,
         dy2 (dx2 g) p * w.1 + dy2 (dy2 g) p * w.2) := by
      rw [fderiv_prod2_vec hGt_sm]
      have h1 : dx2 (fun q => (Gt q).1) p = dx2 (dx2 g) p := deriv_sub_const p₀.1
      have h2 : dy2 (fun q => (Gt q).1) p = dy2 (dx2 g) p := deriv_sub_const p₀.1
      have h3 : dx2 (fun q => (Gt q).2) p = dy2 (dx2 g) p := by
        rw [dxy2_eq_dyx2 hg]; exact deriv_sub_const p₀.2
      have h4 : dy2 (fun q => (Gt q).2) p = dy2 (dy2 g) p := deriv_sub_const p₀.2
      rw [h1, h2, h3, h4]
    have hfd := congr_arg (fun L => L w) hcomp.fderiv
    change fderiv ℝ H p w = _
    rw [hH_comp, hfd]
    ext <;> simp [hGt_v, Lψ, ρ2] <;> ring
  -- Exact formula for `detDH` and `K`-quasiregularity of `H`.
  have hdetDH_eq : ∀ p : ℝ × ℝ, detDH p = detDG p / (ρ2 p) ^ 2 := by
    intro p
    have hdet_eq : detDH p = LinearMap.det (fderiv ℝ H p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
      (det_fderiv_prod2 hH_sm p).symm
    rw [hdet_eq, clm_det_prod]
    have h1 := hDH_formula p (1, 0)
    have h2 := hDH_formula p (0, 1)
    rw [h1, h2]
    dsimp [detDG, ρ2]
    have hne : (Gt p).1 ^ 2 + (Gt p).2 ^ 2 ≠ 0 := (hρ2_pos p).ne'
    field_simp [hne]
    ring
  have hdetDG_nn : ∀ p : ℝ × ℝ, 0 ≤ detDG p := fun p =>
    (symm2_norm_sq_le_K_det hK (convex2d_hessian_psd hg hconv p) (hratio p)).1
  have hdetDH_nn : ∀ p : ℝ × ℝ, 0 ≤ detDH p := fun p => by
    rw [hdetDH_eq]; exact div_nonneg (hdetDG_nn p) (sq_nonneg _)
  have hH_qr : ∀ p w : ℝ × ℝ,
      (fderiv ℝ H p w).1 ^ 2 + (fderiv ℝ H p w).2 ^ 2 ≤ K * detDH p * (w.1 ^ 2 + w.2 ^ 2) := by
    intro p w
    rw [hDH_formula p w, hdetDH_eq p]
    have halg := (symm2_norm_sq_le_K_det hK (convex2d_hessian_psd hg hconv p) (hratio p)).2 w
    have hne : (Gt p).1 ^ 2 + (Gt p).2 ^ 2 ≠ 0 := (hρ2_pos p).ne'
    have hnorm_id :
        (((Gt p).2 ^ 2 - (Gt p).1 ^ 2) * (dx2 (dx2 g) p * w.1 + dy2 (dx2 g) p * w.2) -
            2 * (Gt p).1 * (Gt p).2 * (dy2 (dx2 g) p * w.1 + dy2 (dy2 g) p * w.2)) ^ 2 /
          ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 4 +
        (2 * (Gt p).1 * (Gt p).2 * (dx2 (dx2 g) p * w.1 + dy2 (dx2 g) p * w.2) +
            ((Gt p).2 ^ 2 - (Gt p).1 ^ 2) * (dy2 (dx2 g) p * w.1 + dy2 (dy2 g) p * w.2)) ^ 2 /
          ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 4 =
        ((dx2 (dx2 g) p * w.1 + dy2 (dx2 g) p * w.2) ^ 2 +
          (dy2 (dx2 g) p * w.1 + dy2 (dy2 g) p * w.2) ^ 2) / ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2 := by
      field_simp [hne]; ring
    rw [div_pow, div_pow, ← show ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 4 = (((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2) ^ 2 by ring,
      hnorm_id]
    dsimp [detDG, ρ2]
    have hpos : 0 < ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2 := sq_pos_of_pos (hρ2_pos p)
    rw [div_le_iff₀ hpos]
    have hrew : K * (detDG p / (ρ2 p) ^ 2) * (w.1 ^ 2 + w.2 ^ 2) * ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2 =
        K * (dx2 (dx2 g) p * dy2 (dy2 g) p - dy2 (dx2 g) p ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by
      dsimp [detDG, ρ2]; field_simp [hne]
    rw [show K * ((dx2 (dx2 g) p * dy2 (dy2 g) p - dy2 (dx2 g) p ^ 2) /
          ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2) * (w.1 ^ 2 + w.2 ^ 2) *
          ((Gt p).1 ^ 2 + (Gt p).2 ^ 2) ^ 2 =
        K * (dx2 (dx2 g) p * dy2 (dy2 g) p - dy2 (dx2 g) p ^ 2) * (w.1 ^ 2 + w.2 ^ 2) by
      field_simp [hne]]
    exact halg
  -- Injectivity of `H` on `U = {p | 0 < detDH p}`.
  let U : Set (ℝ × ℝ) := {p | 0 < detDH p}
  have hH_inj : Set.InjOn H U := by
    intro p hp q _ heq
    have hp_detDG : 0 < detDG p := by
      have h1 : 0 < detDH p := hp
      rw [hdetDH_eq] at h1
      have hpos : 0 < (ρ2 p) ^ 2 := sq_pos_of_pos (hρ2_pos p)
      exact (div_pos_iff_of_pos_right hpos).mp h1
    -- Inversion `ψ` is an involution on `ℝ² \ {0}`.
    have hGt_eq : Gt p = Gt q := by
      have hinv : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≠ 0 →
          let w1 := z.1 / (z.1 ^ 2 + z.2 ^ 2)
          let w2 := -z.2 / (z.1 ^ 2 + z.2 ^ 2)
          (w1 / (w1 ^ 2 + w2 ^ 2), -w2 / (w1 ^ 2 + w2 ^ 2)) = z := by
        intro z hz
        ext <;> dsimp <;> field_simp [hz]
      have hp_inv := hinv (Gt p) (hρ2_pos p).ne'
      have hq_inv := hinv (Gt q) (hρ2_pos q).ne'
      have heq1 : (H p).1 = (H q).1 := congr_arg Prod.fst heq
      have heq2 : (H p).2 = (H q).2 := congr_arg Prod.snd heq
      dsimp [H, ρ2] at heq1 heq2
      rw [← hp_inv, ← hq_inv, heq1, heq2]
    have hG_eq : (dx2 g p, dy2 g p) = (dx2 g q, dy2 g q) := by
      have h1 := congr_arg Prod.fst hGt_eq
      have h2 := congr_arg Prod.snd hGt_eq
      dsimp [Gt] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    exact convex2d_grad_injOn_posDet hg hconv hK hratio hp_detDG hG_eq
  have hdetDH0 : 0 < det2 H (0, 0) := by
    change 0 < detDH (0, 0)
    rw [hdetDH_eq]
    exact div_pos hdet0 (sq_pos_of_pos (hρ2_pos (0, 0)))
  exact polar_area_contradiction hK hδ hH_sm hH_bdd hdetDH_nn hdetDH0 hH_qr hH_inj

-- ============================================================================
-- Section 5: Higher dimensions `d ≥ 2` — bounded eigenvalue ratio forces a minimizer
-- ============================================================================

private lemma exists_unit_orth {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ inner ℝ v w = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have he₀_n : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_n : ‖e₁‖ = 1 := by simp [e₁]
  have hpick : ∃ e : EuclideanSpace ℝ (Fin d), e - (inner ℝ e v) • v ≠ 0 := by
    by_cases h0 : e₀ - (inner ℝ e₀ v) • v ≠ 0
    · exact ⟨e₀, h0⟩
    · push Not at h0
      refine ⟨e₁, fun h1 => ?_⟩
      have he0 : e₀ = (inner ℝ e₀ v) • v := sub_eq_zero.mp h0
      have he1 : e₁ = (inner ℝ e₁ v) • v := sub_eq_zero.mp h1
      have hinner0 : inner ℝ e₀ e₁ = 0 := by
        simp [e₀, e₁, EuclideanSpace.inner_single_right, h01.symm]
      have hne0 : inner ℝ e₀ v ≠ 0 := fun hz => by
        rw [hz, zero_smul] at he0; rw [he0, norm_zero] at he₀_n; norm_num at he₀_n
      have hne1 : inner ℝ e₁ v ≠ 0 := fun hz => by
        rw [hz, zero_smul] at he1; rw [he1, norm_zero] at he₁_n; norm_num at he₁_n
      rw [he0, he1, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv] at hinner0
      simp only [conj_trivial, one_pow, mul_one] at hinner0
      exact mul_ne_zero hne0 hne1 hinner0
  rcases hpick with ⟨e, he_ne⟩
  let z := e - (inner ℝ e v) • v
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr he_ne
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_norm), inv_mul_cancel₀ hz_norm.ne']
  · rw [inner_smul_right]
    have horth : inner ℝ v z = 0 := by
      dsimp [z]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, real_inner_comm]
      ring
    rw [horth, mul_zero]

private lemma no_minfree_dim_ge_two
    {d : ℕ} (hd : 2 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_grad_ne : ∀ x, gradient f x ≠ 0)
    (hf_ratio : HasBoundedHessianEigenvalueRatio f) : False := by
  rcases hf_ratio with ⟨K, hK, hratio⟩
  -- Step 1: Find `x₀` where the Hessian is nonzero (else `f` is affine with nonzero gradient,
  -- contradicting `0 ≤ f`).
  have hex_x0 : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      ∃ u₀ : EuclideanSpace ℝ (Fin d), 0 < inner ℝ (fderiv ℝ (gradient f) x₀ u₀) u₀ := by
    by_contra hall
    push Not at hall
    have hhess_zero : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ (gradient f) x = 0 := by
      intro x
      -- First show `inner (H x u) u = 0` for all `u` (combining convexity `≥ 0` and `hall` `≤ 0`).
      have hquad_zero : ∀ u : EuclideanSpace ℝ (Fin d), inner ℝ (fderiv ℝ (gradient f) x u) u = 0 := by
        intro u
        have hle := hall x u
        -- Convexity gives `0 ≤ inner (H x u) u` via second derivative along `t ↦ x + t • u`.
        have hge : 0 ≤ inner ℝ (fderiv ℝ (gradient f) x u) u := by
          let φ : ℝ → ℝ := fun t => f (x + t • u)
          let φ' : ℝ → ℝ := fun t => inner ℝ (gradient f (x + t • u)) u
          have hφ_conv : ConvexOn ℝ Set.univ φ := by
            refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
            have hpt : x + (a * s + b * t) • u = a • (x + s • u) + b • (x + t • u) := by
              have hx : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
              conv_lhs => rw [hx]
              rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
              abel
            show f (x + (a * s + b * t) • u) ≤ a * f (x + s • u) + b * f (x + t • u)
            rw [hpt]; exact hf_conv.2 trivial trivial ha hb hab
          have hd1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
            have hdiff : DifferentiableAt ℝ f (x + t • u) :=
              (hf_smooth.differentiable (by decide)).differentiableAt
            have hline : HasDerivAt (fun s : ℝ => x + s • u) u t := by
              simpa using ((hasDerivAt_id t).smul_const u).const_add x
            have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
            have hv : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f (x + t • u)) u = φ' t := by
              rw [InnerProductSpace.toDual_apply_apply]
            rwa [hv] at hcomp
          have hmono : Monotone φ' := by
            have hm := hφ_conv.monotoneOn_deriv (fun t _ => (hd1 t).differentiableAt)
            intro s t hst
            have h1 := hm (Set.mem_univ s) (Set.mem_univ t) hst
            rwa [(hd1 s).deriv, (hd1 t).deriv] at h1
          have hgrad_sm : ContDiff ℝ ∞ (gradient f) :=
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
              (hf_smooth.fderiv_right (by simp))
          have hd2 : HasDerivAt φ' (inner ℝ (fderiv ℝ (gradient f) x u) u) 0 := by
            have hline : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
            have hgd : HasDerivAt (fun s : ℝ => gradient f (x + s • u)) (fderiv ℝ (gradient f) x u) 0 := by
              have h := ((hgrad_sm.differentiable (by decide)).differentiableAt (x := x + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 hline
              simpa only [zero_smul, add_zero, Function.comp_def] using h
            have hclm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).hasFDerivAt.comp_hasDerivAt 0 hgd
            have hfun : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u) ∘
                fun s : ℝ => gradient f (x + s • u)) = φ' := by
              ext s; simp [φ', InnerProductSpace.toDual_apply_apply]
            rw [hfun, InnerProductSpace.toDual_apply_apply, real_inner_comm] at hclm
            exact hclm
          have hnn : 0 ≤ deriv φ' 0 := hmono.deriv_nonneg
          rwa [hd2.deriv] at hnn
        exact le_antisymm hle hge
      -- Symmetry of Hessian + `⟨H u, u⟩ = 0` for all `u` forces `H = 0`.
      have hsymm : ∀ u v : EuclideanSpace ℝ (Fin d),
          inner ℝ (fderiv ℝ (gradient f) x u) v = inner ℝ (fderiv ℝ (gradient f) x v) u := by
        intro u v
        have hsf := hf_smooth.contDiffAt.isSymmSndFDerivAt (x := x)
          (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
        have hconv_g : ∀ a b : EuclideanSpace ℝ (Fin d),
            inner ℝ (fderiv ℝ (gradient f) x a) b = fderiv ℝ (fderiv ℝ f) x a b := by
          intro a b
          have hfd_sm : ContDiff ℝ ∞ (fderiv ℝ f) := hf_smooth.fderiv_right (by simp)
          have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
            (hfd_sm.differentiable (by decide)).differentiableAt
          have h1 : gradient f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f := rfl
          have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.hasFDerivAt.comp x
            hfd_diff.hasFDerivAt
          have hfg := congr_arg (fun L => L a) hcomp.fderiv
          rw [h1, hfg]
          simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            ContinuousLinearEquiv.coe_coe]
          exact InnerProductSpace.toDual_symm_apply
        rw [hconv_g, hconv_g]
        exact hsf.eq u v
      apply ContinuousLinearMap.ext
      intro u
      have hinner_zero : ∀ v, inner ℝ (fderiv ℝ (gradient f) x u) v = 0 := by
        intro v
        have h1 := hquad_zero (u + v)
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad_zero u, hquad_zero v,
          hsymm v u] at h1
        linarith
      have hself := hinner_zero (fderiv ℝ (gradient f) x u)
      rw [real_inner_self_eq_norm_sq] at hself
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
    -- Since `fderiv (gradient f) = 0`, `gradient f` is constant `g₀ ≠ 0`.
    have hgrad_sm : ContDiff ℝ ∞ (gradient f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hf_smooth.fderiv_right (by simp))
    have hgrad_const : ∀ x, gradient f x = gradient f 0 := fun x =>
      convex_univ.is_const_of_fderivWithin_eq_zero
        (fun y _ => (hgrad_sm.differentiable (by decide)).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [fderivWithin_univ]; exact hhess_zero y)
        trivial trivial
    let g₀ := gradient f 0
    have hg₀_ne : g₀ ≠ 0 := hf_grad_ne 0
    have hg₀_sq : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg₀_ne)
    -- `t ↦ f (t • g₀)` has constant derivative `‖g₀‖² > 0`, so becomes negative for large negative `t`.
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • g₀)) (‖g₀‖ ^ 2) t := fun t => by
      have hdiff : DifferentiableAt ℝ f (t • g₀) :=
        (hf_smooth.differentiable (by decide)).differentiableAt
      have hline : HasDerivAt (fun s : ℝ => s • g₀) g₀ t := by
        simpa using (hasDerivAt_id t).smul_const g₀
      have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      have hv : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f (t • g₀)) g₀ = ‖g₀‖ ^ 2 := by
        rw [InnerProductSpace.toDual_apply_apply, hgrad_const, real_inner_self_eq_norm_sq]
      rwa [hv] at hcomp
    let T : ℝ := (f 0 + 1) / ‖g₀‖ ^ 2
    have hT_pos : 0 < T := div_pos (by linarith [hf_nn 0]) hg₀_sq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := 0)
      (f := fun s : ℝ => f (s • g₀)) (f' := fun _ => ‖g₀‖ ^ 2)
      (fun s _ => hline_deriv s) intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_smul] at hftc
    have hneg_val : f ((-T) • g₀) = -1 := by
      have hmul : (0 - -T) * ‖g₀‖ ^ 2 = f 0 + 1 := by
        dsimp [T]; field_simp [hg₀_sq.ne']; ring
      linarith
    linarith [hf_nn ((-T) • g₀)]
  rcases hex_x0 with ⟨x₀, u₀, hu₀_pos⟩
  have hu₀_norm_pos : 0 < ‖u₀‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : u₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u₀])
    rw [h0, map_zero, inner_zero_left] at hu₀_pos
    exact lt_irrefl 0 hu₀_pos
  -- By bounded eigenvalue ratio, `⟨∇²f(x₀) v, v⟩ > 0` for every unit vector `v`.
  have hx0_pos : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      0 < inner ℝ (fderiv ℝ (gradient f) x₀ v) v := by
    intro v hv
    have hrat := hratio x₀ u₀ v
    rw [hv, one_pow, one_mul] at hrat
    have hK_pos : 0 < K := by linarith
    have hKu : 0 < K * ‖u₀‖ ^ 2 := mul_pos hK_pos hu₀_norm_pos
    nlinarith
  -- Step 2: For every unit vector `v`, restrict `f` to `x₀ + span(v, w)` and apply `convex2d_grad_dense`
  -- to find `R_v > 0` with `f (x₀ + R_v • v) > f x₀ + 1`.
  have hray_grow : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      ∃ R : ℝ, 0 < R ∧ f x₀ + 1 < f (x₀ + R • v) := by
    intro v hv
    rcases exists_unit_orth hd v hv with ⟨w, hw, hvw⟩
    let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun p => x₀ + p.1 • v + p.2 • w
    let embL : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
    have hemb_sm : ContDiff ℝ ∞ emb :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
    have hemb_deriv : ∀ p : ℝ × ℝ, HasFDerivAt emb embL p := fun p => by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 • v)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const v
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 • w)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) p :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const w
      exact (h1.const_add x₀).add h2
    have hembL_norm_sq : ∀ u : ℝ × ℝ, ‖embL u‖ ^ 2 = u.1 ^ 2 + u.2 ^ 2 := fun u => by
      have hval : embL u = u.1 • v + u.2 • w := by simp [embL]
      rw [hval, norm_add_sq_real, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, hvw]
      simp
    let g : ℝ × ℝ → ℝ := fun p => f (emb p)
    have hg_sm : ContDiff ℝ ∞ g := hf_smooth.comp hemb_sm
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
      have hpt : emb (a • p + b • q) = a • emb p + b • emb q := by
        dsimp [emb]
        simp only [smul_add, smul_smul, add_smul]
        have hx : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
        conv_lhs => rw [hx]
        abel
      show f (emb (a • p + b • q)) ≤ a * f (emb p) + b * f (emb q)
      rw [hpt]; exact hf_conv.2 trivial trivial ha hb hab
    -- First and second partials of `g` in terms of `gradient f` and `fderiv (gradient f)`.
    have hdx_g : ∀ p : ℝ × ℝ, dx2 g p = inner ℝ (gradient f (emb p)) v := fun p => by
      rw [dx2_eq_fderiv hg_sm]
      have hfd := (hf_smooth.differentiable (by decide)).differentiableAt.hasGradientAt.hasFDerivAt.comp p
        (hemb_deriv p)
      have hval := congr_arg (fun L => L (1, 0)) hfd.fderiv
      change fderiv ℝ (f ∘ emb) p (1, 0) = _
      rw [hval]
      simp [embL]
    have hdy_g : ∀ p : ℝ × ℝ, dy2 g p = inner ℝ (gradient f (emb p)) w := fun p => by
      rw [dy2_eq_fderiv hg_sm]
      have hfd := (hf_smooth.differentiable (by decide)).differentiableAt.hasGradientAt.hasFDerivAt.comp p
        (hemb_deriv p)
      have hval := congr_arg (fun L => L (0, 1)) hfd.fderiv
      change fderiv ℝ (f ∘ emb) p (0, 1) = _
      rw [hval]
      simp [embL]
    have hgrad_sm : ContDiff ℝ ∞ (gradient f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hf_smooth.fderiv_right (by simp))
    have hhess_quad_eq : ∀ p u : ℝ × ℝ,
        dx2 (dx2 g) p * u.1 ^ 2 + 2 * dy2 (dx2 g) p * u.1 * u.2 + dy2 (dy2 g) p * u.2 ^ 2 =
          inner ℝ (fderiv ℝ (gradient f) (emb p) (embL u)) (embL u) := by
      intro p u
      have h2deriv : ∀ a b : EuclideanSpace ℝ (Fin d), ∀ dir : ℝ × ℝ,
          fderiv ℝ (fun q => inner ℝ (gradient f (emb q)) b) p dir =
            inner ℝ (fderiv ℝ (gradient f) (emb p) (embL dir)) b := by
        intro _ b dir
        have hcomp := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) b).hasFDerivAt.comp p
          ((hgrad_sm.differentiable (by decide)).differentiableAt.hasFDerivAt.comp p (hemb_deriv p)))
        have hv := congr_arg (fun L => L dir) hcomp.fderiv
        have hfun : (fun q => inner ℝ (gradient f (emb q)) b) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) b) ∘ (gradient f ∘ emb) := by
          ext q; simp [InnerProductSpace.toDual_apply_apply]
        rw [hfun, hv]
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      have hdxx : dx2 (dx2 g) p = inner ℝ (fderiv ℝ (gradient f) (emb p) v) v := by
        rw [dx2_eq_fderiv (contDiff_dx2 hg_sm)]
        have hfun : dx2 g = fun q => inner ℝ (gradient f (emb q)) v := funext hdx_g
        rw [hfun, h2deriv v v (1, 0)]
        simp [embL]
      have hdxy : dy2 (dx2 g) p = inner ℝ (fderiv ℝ (gradient f) (emb p) w) v := by
        rw [dy2_eq_fderiv (contDiff_dx2 hg_sm)]
        have hfun : dx2 g = fun q => inner ℝ (gradient f (emb q)) v := funext hdx_g
        rw [hfun, h2deriv v v (0, 1)]
        simp [embL]
      have hdyx : dx2 (dy2 g) p = inner ℝ (fderiv ℝ (gradient f) (emb p) v) w := by
        rw [dx2_eq_fderiv (contDiff_dy2 hg_sm)]
        have hfun : dy2 g = fun q => inner ℝ (gradient f (emb q)) w := funext hdy_g
        rw [hfun, h2deriv w w (1, 0)]
        simp [embL]
      have hdyy : dy2 (dy2 g) p = inner ℝ (fderiv ℝ (gradient f) (emb p) w) w := by
        rw [dy2_eq_fderiv (contDiff_dy2 hg_sm)]
        have hfun : dy2 g = fun q => inner ℝ (gradient f (emb q)) w := funext hdy_g
        rw [hfun, h2deriv w w (0, 1)]
        simp [embL]
      have hsymm_vw : inner ℝ (fderiv ℝ (gradient f) (emb p) v) w =
          inner ℝ (fderiv ℝ (gradient f) (emb p) w) v := by
        rw [← hdyx, ← hdxy, dxy2_eq_dyx2 hg_sm]
      have hemb_u : embL u = u.1 • v + u.2 • w := by simp [embL]
      rw [hemb_u, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      rw [hdxx, hdxy, hdyy, hsymm_vw]
      ring
    have hg_ratio : ∀ p u₁ u₂ : ℝ × ℝ,
        (u₂.1 ^ 2 + u₂.2 ^ 2) * (dx2 (dx2 g) p * u₁.1 ^ 2 + 2 * dy2 (dx2 g) p * u₁.1 * u₁.2 + dy2 (dy2 g) p * u₁.2 ^ 2) ≤
          K * (u₁.1 ^ 2 + u₁.2 ^ 2) * (dx2 (dx2 g) p * u₂.1 ^ 2 + 2 * dy2 (dx2 g) p * u₂.1 * u₂.2 + dy2 (dy2 g) p * u₂.2 ^ 2) := by
      intro p u₁ u₂
      rw [hhess_quad_eq p u₁, hhess_quad_eq p u₂, ← hembL_norm_sq u₁, ← hembL_norm_sq u₂]
      exact hratio (emb p) (embL u₁) (embL u₂)
    have hdet0_g : 0 < dx2 (dx2 g) (0, 0) * dy2 (dy2 g) (0, 0) - dy2 (dx2 g) (0, 0) ^ 2 := by
      have hdxx0 : 0 < dx2 (dx2 g) (0, 0) := by
        have h := hhess_quad_eq (0, 0) (1, 0)
        simp only [one_pow, zero_pow two_ne_zero, mul_one, mul_zero, add_zero] at h
        have hemb0 : emb (0, 0) = x₀ := by simp [emb]
        have hembL10 : embL (1, 0) = v := by simp [embL]
        rw [hemb0, hembL10] at h
        rw [h]; exact hx0_pos v hv
      have halg := (symm2_norm_sq_le_K_det hK (convex2d_hessian_psd hg_sm hg_conv (0, 0))
        (hg_ratio (0, 0))).2 (1, 0)
      simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at halg
      have hK_pos : 0 < K := by linarith
      nlinarith [sq_nonneg (dy2 (dx2 g) (0, 0))]
    -- Apply core 2D theorem: `∇ g` is dense in `ℝ²`!
    have hdense := convex2d_grad_dense g hg_sm hg_conv K hK hg_ratio hdet0_g
    -- Pick `p₁` with `dx2 g p₁ > 1/2`.
    have hopen : IsOpen {z : ℝ × ℝ | (1 / 2 : ℝ) < z.1} := isOpen_lt continuous_const continuous_fst
    rcases hdense.exists_mem_open hopen ⟨(1, 0), by norm_num⟩ with ⟨p₁, hp₁⟩
    have hdx_gt : (1 / 2 : ℝ) < dx2 g p₁ := hp₁
    -- By convexity of `g` at `p₁`, `g (R, 0) ≥ g p₁ + dx2 g p₁ * (R - p₁.1) + dy2 g p₁ * (0 - p₁.2)`.
    have hconv_lb : ∀ R : ℝ,
        g p₁ + dx2 g p₁ * (R - p₁.1) + dy2 g p₁ * (0 - p₁.2) ≤ g (R, 0) := by
      intro R
      let u : ℝ × ℝ := (R - p₁.1, 0 - p₁.2)
      let φ : ℝ → ℝ := fun t => g (p₁.1 + t * u.1, p₁.2 + t * u.2)
      let φ' : ℝ → ℝ := fun t =>
        dx2 g (p₁.1 + t * u.1, p₁.2 + t * u.2) * u.1 + dy2 g (p₁.1 + t * u.1, p₁.2 + t * u.2) * u.2
      have hφ_conv : ConvexOn ℝ Set.univ φ := by
        refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
        have hpt : (p₁.1 + (a * s + b * t) * u.1, p₁.2 + (a * s + b * t) * u.2) =
            a • (p₁.1 + s * u.1, p₁.2 + s * u.2) + b • (p₁.1 + t * u.1, p₁.2 + t * u.2) := by
          ext
          · simp; linear_combination -p₁.1 * hab
          · simp; linear_combination -p₁.2 * hab
        show g (p₁.1 + (a * s + b * t) * u.1, p₁.2 + (a * s + b * t) * u.2) ≤
            a * g (p₁.1 + s * u.1, p₁.2 + s * u.2) + b * g (p₁.1 + t * u.1, p₁.2 + t * u.2)
        rw [hpt]; exact hg_conv.2 trivial trivial ha hb hab
      have hd1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := convex2d_line_hasDerivAt hg_sm p₁ u
      have hmono : Monotone φ' := by
        have hm := hφ_conv.monotoneOn_deriv (fun t _ => (hd1 t).differentiableAt)
        intro s t hst
        have h1 := hm (Set.mem_univ s) (Set.mem_univ t) hst
        rwa [(hd1 s).deriv, (hd1 t).deriv] at h1
      have hφ'_c : Continuous φ' := by
        dsimp [φ']
        exact (((contDiff_dx2 hg_sm).continuous.comp
          ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.mul continuous_const)))).mul continuous_const).add
          (((contDiff_dy2 hg_sm).continuous.comp
          ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.mul continuous_const)))).mul continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t _ => hd1 t) (hφ'_c.intervalIntegrable 0 1)
      have hlb_int := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
        (hφ'_c.intervalIntegrable 0 1) (fun t ht => hmono ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hftc] at hlb_int
      have hφ0 : φ 0 = g p₁ := by dsimp [φ]; simp
      have hφ1 : φ 1 = g (R, 0) := by dsimp [φ, u]; congr 1; ext <;> ring
      have hφ'0 : φ' 0 = dx2 g p₁ * (R - p₁.1) + dy2 g p₁ * (0 - p₁.2) := by
        dsimp [φ', u]; simp
      rw [hφ0, hφ1, hφ'0] at hlb_int
      linarith
    let C := f x₀ + 2 - g p₁ + dx2 g p₁ * p₁.1 + dy2 g p₁ * p₁.2
    let R := max 1 (2 * C)
    refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    have hpt : f (x₀ + R • v) = g (R, 0) := by dsimp [g, emb]; simp
    rw [hpt]
    have hlb := hconv_lb R
    have hR_ge : 2 * C ≤ R := le_max_right _ _
    have hR_ge0 : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
    have hdx_mul : (1 / 2) * R ≤ dx2 g p₁ * R := by nlinarith
    have hC_ineq : f x₀ + 1 < g p₁ + (1 / 2) * R - dx2 g p₁ * p₁.1 - dy2 g p₁ * p₁.2 := by
      dsimp [C] at hR_ge; linarith
    linarith
  -- Step 3: Compactness of `S^{d-1}` + convexity gives a uniform `R > 0` such that
  -- `f x₀ + 1 < f y` whenever `R ≤ ‖y - x₀‖`.
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hcover : ∀ v ∈ S, ∃ R : ℝ, 0 < R ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ v ∈ U ∧
        ∀ u ∈ U, f x₀ + 1 < f (x₀ + R • u) := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere] using hv
    rcases hray_grow v hv_norm with ⟨Rv, hRv_pos, hRv_gt⟩
    let U := {u : EuclideanSpace ℝ (Fin d) | f x₀ + 1 < f (x₀ + Rv • u)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (hf_smooth.continuous.comp ((continuous_const_add x₀).comp (continuous_const_smul Rv)))
    exact ⟨Rv, hRv_pos, U, hU_open, hRv_gt, fun u hu => hu⟩
  choose R_of hR_pos U_of hU_open hv_mem hU_gt using hcover
  have hS_sub : S ⊆ ⋃ v : S, U_of v.1 v.2 := fun v hv =>
    Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hv_mem v hv⟩
  rcases hS_comp.elim_finite_subcover (fun v : S => U_of v.1 v.2) (fun v => hU_open v.1 v.2) hS_sub with
    ⟨t, ht_cover⟩
  let R : ℝ := t.sup' (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have he₀_mem : e₀ ∈ S := by simp [S, e₀]
      have hmem := ht_cover he₀_mem
      simp [hempty] at hmem)
    (fun v => R_of v.1 v.2)
  have hR_pos_unif : 0 < R := by
    obtain ⟨v₀, hv₀⟩ : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have he₀_mem : e₀ ∈ S := by simp [S, e₀]
      have hmem := ht_cover he₀_mem
      simp [hempty] at hmem
    exact lt_of_lt_of_le (hR_pos v₀.1 v₀.2) (Finset.le_sup' (fun v : S => R_of v.1 v.2) hv₀)
  have hcoercive : ∀ y : EuclideanSpace ℝ (Fin d), R ≤ ‖y - x₀‖ → f x₀ + 1 < f y := by
    intro y hy
    have hnorm_pos : 0 < ‖y - x₀‖ := lt_of_lt_of_le hR_pos_unif hy
    let u := ‖y - x₀‖⁻¹ • (y - x₀)
    have hu_mem : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    rcases Set.mem_iUnion₂.mp (ht_cover hu_mem) with ⟨v, hv_t, hu_U⟩
    let rv := R_of v.1 v.2
    have hrv_pos : 0 < rv := hR_pos v.1 v.2
    have hrv_le : rv ≤ ‖y - x₀‖ := le_trans (Finset.le_sup' (fun w : S => R_of w.1 w.2) hv_t) hy
    have hgt : f x₀ + 1 < f (x₀ + rv • u) := hU_gt v.1 v.2 u hu_U
    -- Express `x₀ + rv • u` as a convex combination of `x₀` and `y`.
    let θ := rv / ‖y - x₀‖
    have hθ_pos : 0 < θ := div_pos hrv_pos hnorm_pos
    have hθ_le : θ ≤ 1 := (div_le_one hnorm_pos).mpr hrv_le
    have hcomb : x₀ + rv • u = (1 - θ) • x₀ + θ • y := by
      dsimp [u, θ]
      rw [smul_smul, div_eq_mul_inv, smul_sub, sub_smul, one_smul]
      abel
    have hconv_ineq := hf_conv.2 (Set.mem_univ x₀) (Set.mem_univ y) (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring)
    rw [← hcomb] at hconv_ineq
    simp only [smul_eq_mul] at hconv_ineq
    nlinarith
  -- Step 4: `f` attains a global minimum on `closedBall x₀ R`, forcing `gradient f x* = 0`.
  have hcb_ne : (Metric.closedBall x₀ R).Nonempty := ⟨x₀, Metric.mem_closedBall_self hR_pos_unif.le⟩
  rcases (isCompact_closedBall x₀ R).exists_isMinOn hcb_ne hf_smooth.continuous.continuousOn with
    ⟨xstar, hxstar_mem, hxstar_min⟩
  have hglobal_min : IsMinOn f Set.univ xstar := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall x₀ R
    · exact hxstar_min hy
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have h1 : f xstar ≤ f x₀ := hxstar_min (Metric.mem_closedBall_self hR_pos_unif.le)
      have h2 : f x₀ + 1 < f y := hcoercive y hy.le
      show f xstar ≤ f y
      linarith
  have hlocal_min : IsLocalMin f xstar := hglobal_min.isLocalMin Filter.univ_mem
  have hfderiv0 : fderiv ℝ f xstar = 0 := hlocal_min.fderiv_eq_zero
  have hgrad0 : gradient f xstar = 0 := by
    rw [gradient, hfderiv0, map_zero]
  exact hf_grad_ne xstar hgrad0

end OMA.P_mo_282934

open OMA.S_mo_282934 OMA.P_mo_282934 in
theorem OMA.solution : type_of% @OMA.S_mo_282934.main := by
  intro d hd f hf_smooth hf_conv hf_nn hf_grad_ne hf_ratio x₀
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact main_dim_one f hf_smooth hf_grad_ne x₀
  · exact False.elim (no_minfree_dim_ge_two hgt f hf_smooth hf_conv hf_nn hf_grad_ne hf_ratio)
