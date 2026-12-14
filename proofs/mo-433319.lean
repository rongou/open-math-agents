import OMAStatements.S_mo_433319
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Contracting

/-!
Proof of mo-433319 — Weak-strong uniqueness for the Hamilton–Jacobi equation:
  `∂_t f - H(∇_x f) = 0`   a.e. in `(0, ∞) × ℝ^d`.

Method:
Let `g(x) = f(0, x)` and define the explicit straight-line characteristic map
  `Φ(t, y) := y - t • ∇H(∇g(y))`,    `Ψ(t, y) := (t, Φ(t, y))`.
1. Since `g` has uniformly bounded derivatives of all orders and `H ∈ C^∞(ℝ^d)`, `b₀ := ∇H ∘ ∇g`
   is `C²` with uniformly bounded first and second derivatives `B₁, B₂`. For
   `t ∈ [0, T₁]` with `T₁ := min T (1 / (2 (B₁ + 1)))`, `Φ t` is a global `C²` diffeomorphism
   (bijective via `ContractingWith.fixedPoint`, `‖D(Φ t)(y) z‖ ≥ (1/2) ‖z‖`, `(DΨ p).det ≠ 0`).
2. Along characteristics, `q(t) := ∇_x u(t, Φ(t, y)) - ∇g(y)` satisfies `q(0) = 0` and
   `‖q'(t)‖ ≤ C_q ‖q(t)‖` (by differentiating `∂_t u = H(∇_x u)` and Schwarz symmetry),
   hence `d/dt (e^{-2 C_q t} ‖q(t)‖²) ≤ 0`, yielding `∇_x u(t, Φ(t, y)) = ∇g(y)` identically.
3. Pull back `w := f - u` along characteristics: `v(t, y) := w(t, Φ(t, y))`.
   - `v(0, y) = 0`, `v(t, ·)` is uniformly `C₂`-semiconvex and uniformly bounded on `[0, T₁]`.
   - Semiconvexity interpolation: if `|v(t, ·)| ≤ S` and `v(t, ·) + C₂ ‖·‖²` is convex,
     then at every differentiability point `y`, `‖∇_y v(t, y)‖² ≤ 8 C₂ S`.
   - By Rademacher's theorem (`LipschitzOnWith.ae_differentiableWithinAt`), Jacobian null-set
     pullback (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`), and Fubini (`ae_ae_of_ae_prod`),
     for a.e. `y`, for a.e. `t ∈ (0, t₀)`, `f` is differentiable at `(t, Φ(t, y))` and satisfies
     the PDE there. By the chain rule and quadratic Taylor remainder for `H`:
       `|∂_t v(t, y)| = |H(∇_x f) - H(∇_x u) - ⟨∇H(∇_x u), ∇_x f - ∇_x u⟩|`
       `≤ (K_H1 / 2) ‖∇_x w‖² ≤ 2 K_H1 ‖∇_y v‖² ≤ 16 K_H1 C₂ S*`.
   - Integrating from `0` to `t ≤ t₀` via `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
     gives `|v(t, y)| ≤ t₀ (16 K_H1 C₂ S*) ≤ (1/2) S*` for a.e. `y`, hence for all `y` by
     continuity. Taking `sup` gives `S* ≤ (1/2) S*`, so `S* = 0`, `v ≡ 0`, and by surjectivity
     of `Φ t`, `f(t, x) = u(t, x)` on `[0, t₀] × ℝ^d`.
-/

namespace OMA.P_mo_433319

open scoped RealInnerProductSpace Topology ContDiff NNReal
open MeasureTheory Set Filter

-- ============================================================================
-- Section 1: Norm identities, semiconvexity interpolation, and C² composition
-- ============================================================================

private lemma norm_fderiv_eq_norm_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]

private lemma norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : fderiv ℝ f = (continuousMultilinearCurryFin1 ℝ E F) ∘ iteratedFDeriv ℝ 1 f := by
    funext y
    ext v
    simp [continuousMultilinearCurryFin1]
  rw [norm_fderiv_eq_norm_iteratedFDeriv_one, h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    ← norm_fderiv_eq_norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]

private lemma norm_fderiv_fderiv_fderiv_eq_norm_iteratedFDeriv_three {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  have h1 : fderiv ℝ f = (continuousMultilinearCurryFin1 ℝ E F) ∘ iteratedFDeriv ℝ 1 f := by
    funext y; ext v; simp [continuousMultilinearCurryFin1]
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    ← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two, norm_fderiv_eq_norm_iteratedFDeriv_one]
  have hstep : fderiv ℝ (iteratedFDeriv ℝ 1 f) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F) ∘
        iteratedFDeriv ℝ 2 f := by
    funext y
    have h2 := congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := 1)) y
    dsimp only [Function.comp_apply] at h2 ⊢
    rw [h2]
    simp
  rw [hstep, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    ← norm_fderiv_eq_norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]

/-- Semiconvexity interpolation: if `F : E → ℝ` satisfies `|F y| ≤ S` everywhere and
`y ↦ F y + C ‖y‖²` is convex on `univ` (with `C > 0, S ≥ 0`), then at every point `y` where
`HasFDerivAt F L y`, we have `‖L‖² ≤ 8 C S`. -/
private lemma semiconvex_grad_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {L : E →L[ℝ] ℝ} {y : E} {C S : ℝ}
    (hC : 0 < C) (hS : 0 ≤ S)
    (hbd : ∀ z, |F z| ≤ S)
    (hconv : ConvexOn ℝ Set.univ (fun z => F z + C * ‖z‖ ^ 2))
    (hL : HasFDerivAt F L y) :
    ‖L‖ ^ 2 ≤ 8 * C * S := by
  -- Step 1: For every z : E, L z ≤ 2 S + C ‖z‖²
  have hsubgrad : ∀ z : E, L z ≤ 2 * S + C * ‖z‖ ^ 2 := by
    intro z
    let φ : ℝ → ℝ := fun s => F (y + s • z) + C * ‖y + s • z‖ ^ 2
    have hline : HasDerivAt (fun s : ℝ => y + s • z) z 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add y).congr_deriv (one_smul ℝ z)
    have hFφ : HasDerivAt (fun s : ℝ => F (y + s • z)) (L z) 0 := by
      have hL' : HasFDerivAt F L (y + (0 : ℝ) • z) := by simpa using hL
      exact hL'.comp_hasDerivAt 0 hline
    have hnormφ : HasDerivAt (fun s : ℝ => ‖y + s • z‖ ^ 2) (2 * inner ℝ y z) 0 := by
      have heq : (fun s : ℝ => ‖y + s • z‖ ^ 2) =
          fun s => ‖y‖ ^ 2 + (2 * inner ℝ y z) * s + ‖z‖ ^ 2 * s ^ 2 := by
        funext s
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        ring
      rw [heq]
      have h1 := ((hasDerivAt_const (0 : ℝ) (‖y‖ ^ 2)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ y z))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖z‖ ^ 2))
      refine h1.congr_deriv ?_; ring
    have hφd : HasDerivAt φ (L z + C * (2 * inner ℝ y z)) 0 :=
      hFφ.add (hnormφ.const_mul C)
    -- Slope inequality from convexity on (0, 1)
    have hslope : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (φ s - φ 0) / s ≤ φ 1 - φ 0 := by
      intro s hs
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      have hsum : (1 - s) + s = 1 := by ring
      have hpt : (1 - s) • y + s • (y + z) = y + s • z := by
        rw [smul_add, sub_smul, one_smul]; abel
      have hc := hconv.2 (mem_univ y) (mem_univ (y + z)) h1s hs.1.le hsum
      rw [hpt] at hc
      simp only [smul_eq_mul] at hc
      have hφ0 : φ 0 = F y + C * ‖y‖ ^ 2 := by simp [φ]
      have hφ1 : φ 1 = F (y + z) + C * ‖y + z‖ ^ 2 := by simp [φ]
      rw [div_le_iff₀ hs.1, hφ0, hφ1]
      dsimp [φ]
      linarith
    -- Pass to limit s → 0⁺
    have htend : Tendsto (fun s : ℝ => (φ s - φ 0) / s) (𝓝[>] 0) (𝓝 (L z + C * (2 * inner ℝ y z))) := by
      have h := hφd.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (φ s - φ 0) / s ≤ φ 1 - φ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact hslope s hs
    have hle : L z + C * (2 * inner ℝ y z) ≤ φ 1 - φ 0 :=
      le_of_tendsto htend hev
    have hφ10 : φ 1 - φ 0 = F (y + z) - F y + C * (2 * inner ℝ y z) + C * ‖z‖ ^ 2 := by
      simp only [φ, one_smul, zero_smul, add_zero]
      rw [norm_add_sq_real]
      ring
    have hF1 : F (y + z) ≤ S := (abs_le.mp (hbd (y + z))).2
    have hF0 : -S ≤ F y := (abs_le.mp (hbd y)).1
    linarith
  -- Step 2: For any v with ‖v‖ ≤ 1, (L v)² ≤ 8 C S
  have hv_le : ∀ v : E, ‖v‖ ≤ 1 → |L v| ≤ Real.sqrt (8 * C * S) := by
    intro v hv
    have hpos_dir : ∀ w : E, ‖w‖ ≤ 1 → L w ≤ Real.sqrt (8 * C * S) := by
      intro w hw
      by_cases hLw : L w ≤ 0
      · exact hLw.trans (Real.sqrt_nonneg _)
      · push Not at hLw
        let h : ℝ := L w / (2 * C)
        have hh : 0 < h := div_pos hLw (by linarith)
        have hsub := hsubgrad (h • w)
        rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow] at hsub
        have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        have hsub2 : h * L w ≤ 2 * S + C * h ^ 2 := by
          have h1 : C * (h ^ 2 * ‖w‖ ^ 2) ≤ C * h ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg h, hw2]) hC.le
          linarith
        have hsq : (L w) ^ 2 ≤ 8 * C * S := by
          dsimp [h] at hsub2
          have hCne : C ≠ 0 := hC.ne'
          have hmul : (L w) ^ 2 / (4 * C) ≤ 2 * S := by
            have heq : L w / (2 * C) * L w - C * (L w / (2 * C)) ^ 2 = (L w) ^ 2 / (4 * C) := by
              field_simp [hCne]; ring
            linarith
          have h4C : 0 < 4 * C := by linarith
          rw [div_le_iff₀ h4C] at hmul
          linarith
        exact Real.le_sqrt_of_sq_le hsq
    rw [abs_le]
    refine ⟨?_, hpos_dir v hv⟩
    have hneg := hpos_dir (-v) (by simpa using hv)
    rw [map_neg] at hneg
    linarith
  -- Step 3: Bound operator norm ‖L‖ ≤ √(8 C S)
  have hnormL : ‖L‖ ≤ Real.sqrt (8 * C * S) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) (fun v => ?_)
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hu : ‖(‖v‖⁻¹) • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have h1 := hv_le ((‖v‖⁻¹) • v) hu
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnv)] at h1
      rw [Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right h1 hnv.le
      rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hnv.ne'] at this
  have hsq := mul_self_le_mul_self (norm_nonneg L) hnormL
  rwa [← sq, Real.mul_self_sqrt (by positivity)] at hsq

/-- Second derivative along a line `s ↦ f ((1 - s) • x₀ + s • x₁)` for a `C²` function `f`. -/
private lemma hasDerivAt_line_second {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (x₀ x₁ : E) (s : ℝ) :
    HasDerivAt (fun t => f ((1 - t) • x₀ + t • x₁))
      (fderiv ℝ f ((1 - s) • x₀ + s • x₁) (x₁ - x₀)) s ∧
    HasDerivAt (fun t => fderiv ℝ f ((1 - t) • x₀ + t • x₁) (x₁ - x₀))
      (fderiv ℝ (fderiv ℝ f) ((1 - s) • x₀ + s • x₁) (x₁ - x₀) (x₁ - x₀)) s := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun r : ℝ => (1 - r) • x₀ + r • x₁) (x₁ - x₀) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => (1 - r) • x₀) ((-1 : ℝ) • x₀) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x₀).congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ => r • x₁) ((1 : ℝ) • x₁) t :=
      (hasDerivAt_id t).smul_const x₁
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  constructor
  · exact (hf1 _).hasFDerivAt.comp_hasDerivAt s (hγ s)
  · have heval : HasFDerivAt (fun L : E →L[ℝ] F => L (x₁ - x₀))
        (ContinuousLinearMap.apply ℝ F (x₁ - x₀)) (fderiv ℝ f ((1 - s) • x₀ + s • x₁)) :=
      (ContinuousLinearMap.apply ℝ F (x₁ - x₀)).hasFDerivAt
    have hcomp := (hdf1 _).hasFDerivAt.comp_hasDerivAt s (hγ s)
    exact heval.comp_hasDerivAt s hcomp

/-- 1D quadratic convexity bound: if `h : ℝ → ℝ` is `C²` with `|h''(s)| ≤ A` on `[0, 1]`,
then for all `θ ∈ [0, 1]`, `|h θ - ((1 - θ) * h 0 + θ * h 1)| ≤ (A / 2) * θ * (1 - θ)`. -/
private lemma scalar_c2_convex_comb_error {h h' h'' : ℝ → ℝ} {A : ℝ}
    (_hA : 0 ≤ A)
    (hd1 : ∀ s, HasDerivAt h (h' s) s)
    (hd2 : ∀ s, HasDerivAt h' (h'' s) s)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h'' s| ≤ A)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |h θ - ((1 - θ) * h 0 + θ * h 1)| ≤ (A / 2) * θ * (1 - θ) := by
  have haux : ∀ (g g' g'' : ℝ → ℝ),
      (∀ s, HasDerivAt g (g' s) s) → (∀ s, HasDerivAt g' (g'' s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, -A ≤ g'' s) →
      g θ ≤ (1 - θ) * g 0 + θ * g 1 + (A / 2) * θ * (1 - θ) := by
    intro g g' g'' hgd1 hgd2 hgb
    let ψ : ℝ → ℝ := fun s => g s + (A / 2) * s ^ 2
    have hψd1 : ∀ s, HasDerivAt ψ (g' s + A * s) s := fun s => by
      have hsq := (hasDerivAt_pow 2 s).const_mul (A / 2)
      exact (hgd1 s).add (hsq.congr_deriv (by ring))
    have hψd2 : ∀ s, HasDerivAt (fun r => g' r + A * r) (g'' s + A) s := fun s => by
      have hlin : HasDerivAt (fun r : ℝ => A * r) A s := by simpa using (hasDerivAt_id s).const_mul A
      exact (hgd2 s).add hlin
    have hψ_deriv : deriv ψ = fun s => g' s + A * s := funext (fun s => (hψd1 s).deriv)
    have hψ_deriv2 : ∀ s, deriv (deriv ψ) s = g'' s + A := fun s => by
      rw [hψ_deriv]; exact (hψd2 s).deriv
    have hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ := by
      refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
        (fun s _ => (hψd1 s).continuousAt.continuousWithinAt)
        (fun s _ => (hψd1 s).differentiableAt.differentiableWithinAt)
        (fun s _ => by rw [hψ_deriv]; exact (hψd2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          change 0 ≤ deriv (deriv ψ) s
          rw [hψ_deriv2 s]
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
          linarith [hgb s hs'])
    have hc := hψ_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, ψ, zero_pow two_ne_zero, one_pow] at hc
    nlinarith
  rw [abs_le]
  constructor
  · have hneg := haux (fun s => -h s) (fun s => -h' s) (fun s => -h'' s)
      (fun s => (hd1 s).neg) (fun s => (hd2 s).neg)
      (fun s hs => by linarith [(abs_le.mp (hbd s hs)).2])
    linarith
  · have hpos := haux h h' h'' hd1 hd2 (fun s hs => (abs_le.mp (hbd s hs)).1)
    linarith

/-- Vector `C²` convex-combination error bound: if `‖iteratedFDeriv ℝ 2 Φ y‖ ≤ B` everywhere,
then `‖Φ((1-θ)y₀ + θ y₁) - ((1-θ)Φ y₀ + θ Φ y₁)‖ ≤ (B / 2) θ (1 - θ) ‖y₁ - y₀‖²`. -/
private lemma c2_convex_comb_error {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : E → E} {B : ℝ} (hB : 0 ≤ B)
    (hΦ : ContDiff ℝ 2 Φ)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 2 Φ y‖ ≤ B)
    (y₀ y₁ : E) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖Φ ((1 - θ) • y₀ + θ • y₁) - ((1 - θ) • Φ y₀ + θ • Φ y₁)‖ ≤
      (B / 2) * θ * (1 - θ) * ‖y₁ - y₀‖ ^ 2 := by
  set err := Φ ((1 - θ) • y₀ + θ • y₁) - ((1 - θ) • Φ y₀ + θ • Φ y₁)
  by_cases herr0 : err = 0
  · rw [herr0, norm_zero]
    have h1 : 0 ≤ 1 - θ := by linarith
    positivity
  · have hne : 0 < ‖err‖ := norm_pos_iff.mpr herr0
    let e : E := (‖err‖⁻¹) • err
    have hne_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']
    let h : ℝ → ℝ := fun s => inner ℝ (Φ ((1 - s) • y₀ + s • y₁)) e
    let h' : ℝ → ℝ := fun s => inner ℝ (fderiv ℝ Φ ((1 - s) • y₀ + s • y₁) (y₁ - y₀)) e
    let h'' : ℝ → ℝ := fun s => inner ℝ (fderiv ℝ (fderiv ℝ Φ) ((1 - s) • y₀ + s • y₁) (y₁ - y₀) (y₁ - y₀)) e
    have hd1 : ∀ s, HasDerivAt h (h' s) s := fun s =>
      ((hasDerivAt_line_second hΦ y₀ y₁ s).1.inner ℝ (hasDerivAt_const s e)).congr_deriv (by simp [h'])
    have hd2 : ∀ s, HasDerivAt h' (h'' s) s := fun s =>
      ((hasDerivAt_line_second hΦ y₀ y₁ s).2.inner ℝ (hasDerivAt_const s e)).congr_deriv (by simp [h''])
    have hbd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h'' s| ≤ B * ‖y₁ - y₀‖ ^ 2 := fun s _ => by
      have hcs : |h'' s| ≤ ‖fderiv ℝ (fderiv ℝ Φ) ((1 - s) • y₀ + s • y₁) (y₁ - y₀) (y₁ - y₀)‖ * ‖e‖ :=
        abs_real_inner_le_norm _ _
      rw [hne_norm, mul_one] at hcs
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ Φ) ((1 - s) • y₀ + s • y₁) (y₁ - y₀)) (y₁ - y₀)
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ Φ) ((1 - s) • y₀ + s • y₁)) (y₁ - y₀)
      have h3 := hbd ((1 - s) • y₀ + s • y₁)
      rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two] at h3
      have h4 : ‖fderiv ℝ (fderiv ℝ Φ) ((1 - s) • y₀ + s • y₁) (y₁ - y₀)‖ ≤ B * ‖y₁ - y₀‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      have h5 := h1.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      linarith [show B * ‖y₁ - y₀‖ * ‖y₁ - y₀‖ = B * ‖y₁ - y₀‖ ^ 2 by ring]
    have hsc := scalar_c2_convex_comb_error (by positivity) hd1 hd2 hbd2 hθ0 hθ1
    have herr_inner : h θ - ((1 - θ) * h 0 + θ * h 1) = ‖err‖ := by
      have h0 : h 0 = inner ℝ (Φ y₀) e := by simp [h]
      have h1 : h 1 = inner ℝ (Φ y₁) e := by simp [h]
      rw [h0, h1]
      dsimp [h]
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_sub_left]
      change inner ℝ err ((‖err‖⁻¹) • err) = ‖err‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hne.ne']
    rw [herr_inner, abs_of_pos hne] at hsc
    linarith [show (B * ‖y₁ - y₀‖ ^ 2 / 2) * θ * (1 - θ) = (B / 2) * θ * (1 - θ) * ‖y₁ - y₀‖ ^ 2 by ring]

/-- A `C²` scalar function `u : E → ℝ` with `‖iteratedFDeriv ℝ 2 u x‖ ≤ M` everywhere is
`(M / 2)`-semiconvex: `x ↦ u x + (M / 2) ‖x‖²` is convex on `univ`. -/
private lemma semiconvex_of_c2_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : ContDiff ℝ 2 u)
    (hbd : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M) :
    ConvexOn ℝ Set.univ (fun x => u x + (M / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x₀ _ x₁ _ a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb1 : b ≤ 1 := by linarith
  have h1 := hasDerivAt_line_second hu x₀ x₁
  have hsc := scalar_c2_convex_comb_error (A := M * ‖x₁ - x₀‖ ^ 2) (by positivity)
    (fun s => (h1 s).1) (fun s => (h1 s).2) (fun s _ => by
      have hA := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ u) ((1 - s) • x₀ + s • x₁) (x₁ - x₀)) (x₁ - x₀)
      have hB := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ u) ((1 - s) • x₀ + s • x₁)) (x₁ - x₀)
      have hC := hbd ((1 - s) • x₀ + s • x₁)
      rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two] at hC
      rw [Real.norm_eq_abs] at hA
      have h4 := hB.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      have h5 := hA.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      linarith [show M * ‖x₁ - x₀‖ * ‖x₁ - x₀‖ = M * ‖x₁ - x₀‖ ^ 2 by ring])
    hb hb1
  have hle := (abs_le.mp hsc).2
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hle
  -- Parallelogram identity for ‖(1-b)x₀ + b x₁‖²
  have hpar : ‖(1 - b) • x₀ + b • x₁‖ ^ 2 =
      (1 - b) * ‖x₀‖ ^ 2 + b * ‖x₁‖ ^ 2 - b * (1 - b) * ‖x₁ - x₀‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x₁ x₀]
    ring
  simp only [smul_eq_mul]
  nlinarith

/-- Composition of an `L_w`-Lipschitz `C₁`-semiconvex function `w : E → ℝ` with a `C²` map
`Φ : E → E` satisfying `‖fderiv Φ‖ ≤ A` and `‖iteratedFDeriv 2 Φ‖ ≤ B` is semiconvex with
constant `C₁ * A² + (L_w * B) / 2`. -/
private lemma semiconvex_comp_c2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w : E → ℝ} {Φ : E → E} {C₁ L_w A B : ℝ}
    (hC₁ : 0 ≤ C₁) (hLw : 0 ≤ L_w) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw_lip : ∀ x₁ x₂, |w x₁ - w x₂| ≤ L_w * ‖x₁ - x₂‖)
    (hw_sc : ConvexOn ℝ Set.univ (fun x => w x + C₁ * ‖x‖ ^ 2))
    (hΦ : ContDiff ℝ 2 Φ)
    (hΦ1 : ∀ y, ‖fderiv ℝ Φ y‖ ≤ A)
    (hΦ2 : ∀ y, ‖iteratedFDeriv ℝ 2 Φ y‖ ≤ B) :
    ConvexOn ℝ Set.univ (fun y => w (Φ y) + (C₁ * A ^ 2 + L_w * B / 2) * ‖y‖ ^ 2) := by
  have hΦ_lip : ∀ y₀ y₁, ‖Φ y₁ - Φ y₀‖ ≤ A * ‖y₁ - y₀‖ := fun y₀ y₁ => by
    have hdiff : ∀ y ∈ Set.univ, HasFDerivWithinAt Φ (fderiv ℝ Φ y) Set.univ y := fun y _ =>
      ((hΦ.differentiable (by decide)) y).hasFDerivAt.hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      (fun y _ => hΦ1 y) convex_univ (mem_univ y₀) (mem_univ y₁)
  refine ⟨convex_univ, fun y₀ _ y₁ _ a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb1 : b ≤ 1 := by linarith
  let yθ := (1 - b) • y₀ + b • y₁
  let xθ := (1 - b) • Φ y₀ + b • Φ y₁
  have herr := c2_convex_comb_error hB hΦ hΦ2 y₀ y₁ hb hb1
  have h1 : w (Φ yθ) - w xθ ≤ L_w * ‖Φ yθ - xθ‖ := (abs_le.mp (hw_lip (Φ yθ) xθ)).2
  have h2 : w (Φ yθ) ≤ w xθ + L_w * ((B / 2) * b * (1 - b) * ‖y₁ - y₀‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left herr hLw
    linarith
  have h3 := hw_sc.2 (mem_univ (Φ y₀)) (mem_univ (Φ y₁)) ha hb (by ring)
  simp only [smul_eq_mul] at h3 ⊢
  have hparX : ‖xθ‖ ^ 2 =
      (1 - b) * ‖Φ y₀‖ ^ 2 + b * ‖Φ y₁‖ ^ 2 - b * (1 - b) * ‖Φ y₁ - Φ y₀‖ ^ 2 := by
    dsimp [xθ]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (Φ y₁) (Φ y₀)]
    ring
  have hparY : ‖yθ‖ ^ 2 =
      (1 - b) * ‖y₀‖ ^ 2 + b * ‖y₁‖ ^ 2 - b * (1 - b) * ‖y₁ - y₀‖ ^ 2 := by
    dsimp [yθ]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y₁ y₀]
    ring
  have hΦsq : ‖Φ y₁ - Φ y₀‖ ^ 2 ≤ A ^ 2 * ‖y₁ - y₀‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) (hΦ_lip y₀ y₁)
    nlinarith [sq_nonneg (A * ‖y₁ - y₀‖)]
  have hb1b : 0 ≤ b * (1 - b) := mul_nonneg hb ha
  have hC1_step : C₁ * (b * (1 - b) * ‖Φ y₁ - Φ y₀‖ ^ 2) ≤
      C₁ * (b * (1 - b) * (A ^ 2 * ‖y₁ - y₀‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦsq hb1b) hC₁
  rw [hparX] at h3
  rw [hparY]
  nlinarith

-- ============================================================================
-- Section 2: Compact-ball bounds and quadratic Taylor remainder for H ∈ C^∞
-- ============================================================================

private lemma contDiff_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {m : WithTop ℕ∞} (hF : ContDiff ℝ (m + 1) F) :
    ContDiff ℝ m (gradient F) := by
  have hgrad : gradient F = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ F := by
    funext x; rfl
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hF.fderiv_right le_rfl)

private lemma H_compact_ball_bounds {d : ℕ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (R : ℝ) :
    ∃ K₀ K₁ K₂ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖gradient H p‖ ≤ K₀) ∧
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (gradient H) p‖ ≤ K₁) ∧
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖iteratedFDeriv ℝ 2 (gradient H) p‖ ≤ K₂) ∧
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
       ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖gradient H q - gradient H p‖ ≤ K₁ * ‖q - p‖) ∧
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
       ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        |H q - H p - inner ℝ (gradient H p) (q - p)| ≤ (K₁ / 2) * ‖q - p‖ ^ 2) := by
  have hgH : ContDiff ℝ (⊤ : ℕ∞) (gradient H) := contDiff_gradient (by simpa using hH)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  rcases hcomp.exists_bound_of_continuousOn hgH.continuous.continuousOn with ⟨K₀', hK₀'⟩
  rcases hcomp.exists_bound_of_continuousOn
    (hgH.continuous_fderiv (by simp)).continuousOn with ⟨K₁', hK₁'⟩
  rcases hcomp.exists_bound_of_continuousOn
    (hgH.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuousOn with ⟨K₂', hK₂'⟩
  refine ⟨max K₀' 0, max K₁' 0, max K₂' 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun p hp => (hK₀' p hp).trans (le_max_left _ _),
    fun p hp => (hK₁' p hp).trans (le_max_left _ _),
    fun p hp => (hK₂' p hp).trans (le_max_left _ _), ?_, ?_⟩
  · intro p hp q hq
    have hdiff : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        HasFDerivWithinAt (gradient H) (fderiv ℝ (gradient H) x)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) x := fun x _ =>
      ((hgH.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      (fun x hx => (hK₁' x hx).trans (le_max_left _ _))
      (convex_closedBall 0 R) hp hq
  · intro p hp q hq
    have hlip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖gradient H x - gradient H p‖ ≤ max K₁' 0 * ‖x - p‖ := fun x hx => by
      have hdiff : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          HasFDerivWithinAt (gradient H) (fderiv ℝ (gradient H) z)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) z := fun z _ =>
        ((hgH.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
        (fun z hz => (hK₁' z hz).trans (le_max_left _ _))
        (convex_closedBall 0 R) hp hx
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => p + s • (q - p)
    have hγd : ∀ s, HasDerivAt γ (q - p) s := fun s => by
      have h := ((hasDerivAt_id s).smul_const (q - p)).const_add p
      exact h.congr_deriv (one_smul ℝ (q - p))
    have hφd : ∀ s, HasDerivAt (fun r => H (γ r) - H p - r * inner ℝ (gradient H p) (q - p))
        (inner ℝ (gradient H (γ s) - gradient H p) (q - p)) s := fun s => by
      have hH_at : HasFDerivAt H
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H (γ s))) (γ s) :=
        hasGradientAt_iff_hasFDerivAt.mp ((hH.differentiable (by simp)) (γ s)).hasGradientAt
      have h1 : HasDerivAt (fun r => H (γ r)) (inner ℝ (gradient H (γ s)) (q - p)) s := by
        have hcomp : HasDerivAt (H ∘ γ)
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient H (γ s))) (q - p)) s :=
          hH_at.comp_hasDerivAt s (hγd s)
        rw [InnerProductSpace.toDual_apply_apply] at hcomp
        exact hcomp
      have h2 : HasDerivAt (fun r : ℝ => r * inner ℝ (gradient H p) (q - p))
          (inner ℝ (gradient H p) (q - p)) s := by
        simpa using (hasDerivAt_id s).mul_const (inner ℝ (gradient H p) (q - p))
      exact ((h1.sub_const (H p)).sub h2).congr_deriv (by rw [inner_sub_left])
    have hc : Continuous (fun s => inner ℝ (gradient H (γ s) - gradient H p) (q - p)) :=
      ((hgH.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
        continuous_const).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφd s)
      (hc.intervalIntegrable (μ := volume) 0 1)
    have hval : (H (γ 1) - H p - 1 * inner ℝ (gradient H p) (q - p)) -
        (H (γ 0) - H p - 0 * inner ℝ (gradient H p) (q - p)) =
        H q - H p - inner ℝ (gradient H p) (q - p) := by
      simp [γ]
    rw [hval] at hftc
    rw [← hftc]
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖inner ℝ (gradient H (γ s) - gradient H p) (q - p)‖ ≤ (max K₁' 0 * ‖q - p‖ ^ 2) * s := by
      intro s hs
      have hmem : γ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        have heq : γ s = (1 - s) • p + s • q := by
          dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [heq]
        exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) hp hq (by linarith [hs.2]) hs.1 (by ring)
      have hcs : ‖inner ℝ (gradient H (γ s) - gradient H p) (q - p)‖ ≤
          ‖gradient H (γ s) - gradient H p‖ * ‖q - p‖ := by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (gradient H (γ s) - gradient H p) (q - p)
      have hl := hlip (γ s) hmem
      have hγsub : ‖γ s - p‖ = s * ‖q - p‖ := by
        simp [γ, norm_smul, abs_of_nonneg hs.1]
      rw [hγsub] at hl
      have := hcs.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      linarith [show max K₁' 0 * (s * ‖q - p‖) * ‖q - p‖ = (max K₁' 0 * ‖q - p‖ ^ 2) * s by ring]
    have hle1 : |∫ s in (0 : ℝ)..1, inner ℝ (gradient H (γ s) - gradient H p) (q - p)| ≤
        ∫ s in (0 : ℝ)..1, ‖inner ℝ (gradient H (γ s) - gradient H p) (q - p)‖ := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s => inner ℝ (gradient H (γ s) - gradient H p) (q - p)) (μ := volume) zero_le_one
    have hclin : Continuous (fun s : ℝ => (max K₁' 0 * ‖q - p‖ ^ 2) * s) :=
      continuous_const.mul continuous_id
    have hle2 : ∫ s in (0 : ℝ)..1, ‖inner ℝ (gradient H (γ s) - gradient H p) (q - p)‖ ≤
        ∫ s in (0 : ℝ)..1, (max K₁' 0 * ‖q - p‖ ^ 2) * s :=
      intervalIntegral.integral_mono_on zero_le_one
        (hc.norm.intervalIntegrable (μ := volume) 0 1)
        (hclin.intervalIntegrable (μ := volume) 0 1) hpt
    have hint_lin : ∫ s in (0 : ℝ)..1, (max K₁' 0 * ‖q - p‖ ^ 2) * s =
        (max K₁' 0 / 2) * ‖q - p‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      have h1 : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
        have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := fun s =>
          ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          (continuous_id.intervalIntegrable (μ := volume) 0 1)]
        norm_num
      rw [h1]; ring
    linarith

-- ============================================================================
-- Section 3: Main Weak-Strong Uniqueness Theorem
-- ============================================================================

private lemma norm_gradient_eq_norm_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) (x : E) :
    ‖gradient F x‖ = ‖fderiv ℝ F x‖ := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)‖ = ‖fderiv ℝ F x‖
  exact LinearIsometryEquiv.norm_map _ _

private lemma hasDerivAt_fst_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hF : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (fderiv ℝ F (t, x) (1, 0)) t := by
  have hline : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hF.hasFDerivAt.comp_hasDerivAt t hline

private lemma hasFDerivAt_snd_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hF : DifferentiableAt ℝ F (t, x)) :
    HasFDerivAt (fun y => F (t, y)) ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hin : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    exact h.congr_fderiv (by ext v <;> simp)
  exact hF.hasFDerivAt.comp x hin

/-- If `u : ℝ × E → ℝ` is `C²` with `‖fderiv u‖ ≤ M₁` and `‖iteratedFDeriv 2 u‖ ≤ M₂` on
`[0, T] × E`, then for fixed `t ∈ [0, T]`, `y ↦ u (t, y)` has `‖fderiv‖ ≤ M₁` and
`‖iteratedFDeriv 2‖ ≤ M₂`. -/
private lemma slice_u_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} {T M₁ M₂ : ℝ} (hu : ContDiff ℝ 2 u)
    (hM₁ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ u (t, x)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖iteratedFDeriv ℝ 2 u (t, x)‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContDiff ℝ 2 (fun y : E => u (t, y)) ∧
    (∀ x, ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ M₁) ∧
    (∀ x, ‖iteratedFDeriv ℝ 2 (fun y => u (t, y)) x‖ ≤ M₂) := by
  have hin_cd : ContDiff ℝ 2 (fun y : E => (t, y)) := contDiff_const.prodMk contDiff_id
  have hcu : ContDiff ℝ 2 (fun y : E => u (t, y)) := hu.comp hin_cd
  have hin_norm : ‖(ContinuousLinearMap.inr ℝ ℝ E : E →L[ℝ] ℝ × E)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
    simp [Prod.norm_def]
  refine ⟨hcu, fun x => ?_, fun x => ?_⟩
  · have hfd := (hasFDerivAt_snd_of_differentiableAt ((hu.differentiable (by decide)) (t, x))).fderiv
    rw [hfd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by have := mul_le_mul_of_nonneg_left hin_norm (norm_nonneg (fderiv ℝ u (t, x)))
          linarith [hM₁ t ht x])
  · rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    have hfd_fun : fderiv ℝ (fun y : E => u (t, y)) =
        fun y => (fderiv ℝ u (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      funext y
      exact (hasFDerivAt_snd_of_differentiableAt ((hu.differentiable (by decide)) (t, y))).fderiv
    rw [hfd_fun]
    have hpost : HasFDerivAt (fun L : (ℝ × E) →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inr ℝ ℝ E))
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E))
        (fderiv ℝ u (t, x)) :=
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) (t, x) :=
      (hu.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, x)
    have hin : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
      exact ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv (by ext v <;> simp)
    have hff := (hpost.comp x (hdu.hasFDerivAt.comp x hin)).fderiv
    change ‖fderiv ℝ ((fun L : (ℝ × E) →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inr ℝ ℝ E)) ∘
      fderiv ℝ u ∘ Prod.mk t) x‖ ≤ M₂
    rw [hff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg (iteratedFDeriv ℝ 2 u (t, x)), hM₂ t ht x])
      (fun v => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have hM2nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ t ht x)
      positivity) (fun w => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ u) (t, x) ((0 : ℝ), v)) ((0 : ℝ), w)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ u) (t, x)) ((0 : ℝ), v)
    have h3 : ‖fderiv ℝ (fderiv ℝ u) (t, x)‖ ≤ M₂ := by
      rw [norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]; exact hM₂ t ht x
    have hv0 : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
    have hw0 : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    rw [hv0] at h2
    rw [hw0] at h1
    have h4 : ‖fderiv ℝ (fderiv ℝ u) (t, x) ((0 : ℝ), v)‖ ≤ M₂ * ‖v‖ :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg w))

/-- If `a : E → E` is `C²` with `‖fderiv a‖ ≤ B₁` and `‖iteratedFDeriv 2 a‖ ≤ B₂` and
`H ∈ C^∞(E, ℝ)`, and `a y ∈ closedBall 0 R`, then `b₀ = gradient H ∘ a` is `C²` with uniform
first and second derivative bounds. -/
private lemma comp_gradH_c2_bounds {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R K₁ K₂ A₁ A₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (ha : ContDiff ℝ 2 a)
    (ha_ball : ∀ y, a y ∈ Metric.closedBall 0 R)
    (hK1_bd : ∀ p ∈ Metric.closedBall 0 R, ‖fderiv ℝ (gradient H) p‖ ≤ K₁)
    (hK2_bd : ∀ p ∈ Metric.closedBall 0 R, ‖iteratedFDeriv ℝ 2 (gradient H) p‖ ≤ K₂)
    (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ A₁)
    (ha2 : ∀ y, ‖iteratedFDeriv ℝ 2 a y‖ ≤ A₂) :
    ContDiff ℝ 2 (fun y => gradient H (a y)) ∧
    (∀ y, ‖fderiv ℝ (fun z => gradient H (a z)) y‖ ≤ K₁ * A₁) ∧
    (∀ y, ‖iteratedFDeriv ℝ 2 (fun z => gradient H (a z)) y‖ ≤ K₂ * A₁ ^ 2 + K₁ * A₂) := by
  have hgH_inf : ContDiff ℝ (⊤ : ℕ∞) (gradient H) := contDiff_gradient (by simpa using hH)
  have hgH : ContDiff ℝ 2 (gradient H) := hgH_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp : ContDiff ℝ 2 (fun y => gradient H (a y)) := hgH.comp ha
  have hfd1 : ∀ y, fderiv ℝ (fun z => gradient H (a z)) y =
      (fderiv ℝ (gradient H) (a y)).comp (fderiv ℝ a y) := fun y =>
    (((hgH.differentiable (by decide)) (a y)).hasFDerivAt.comp y
      ((ha.differentiable (by decide)) y).hasFDerivAt).fderiv
  refine ⟨hcomp, fun y => ?_, fun y => ?_⟩
  · rw [hfd1 y]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hK1_bd _ (ha_ball y)) (ha1 y) (norm_nonneg _) hK₁)
  · rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    have hfd_eq : fderiv ℝ (fun z => gradient H (a z)) =
        fun z => (fderiv ℝ (gradient H) (a z)).comp (fderiv ℝ a z) := funext hfd1
    rw [hfd_eq]
    have h1 : HasFDerivAt (fun z => fderiv ℝ (gradient H) (a z))
        ((fderiv ℝ (fderiv ℝ (gradient H)) (a y)).comp (fderiv ℝ a y)) y :=
      ((hgH.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (a y)).hasFDerivAt.comp y
        ((ha.differentiable (by decide)) y).hasFDerivAt
    have h2 : HasFDerivAt (fun z => fderiv ℝ a z) (fderiv ℝ (fderiv ℝ a) y) y :=
      ((ha.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero y).hasFDerivAt
    have hprod := h1.clm_comp h2
    rw [hprod.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    -- Bound ‖D(∇H)(a y)(D²a y v w) + (D²(∇H)(a y)(Da y v))(Da y w)‖
    have htri := norm_add_le
      (fderiv ℝ (gradient H) (a y) (fderiv ℝ (fderiv ℝ a) y v w))
      ((fderiv ℝ (fderiv ℝ (gradient H)) (a y) (fderiv ℝ a y v)) (fderiv ℝ a y w))
    have ht1 : ‖(fderiv ℝ (fderiv ℝ (gradient H)) (a y) (fderiv ℝ a y v)) (fderiv ℝ a y w)‖ ≤
        K₂ * A₁ ^ 2 * ‖v‖ * ‖w‖ := by
      have p1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (gradient H)) (a y) (fderiv ℝ a y v)) (fderiv ℝ a y w)
      have p2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (gradient H)) (a y)) (fderiv ℝ a y v)
      have p3 : ‖fderiv ℝ (fderiv ℝ (gradient H)) (a y)‖ ≤ K₂ := by
        rw [norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]; exact hK2_bd _ (ha_ball y)
      have pv : ‖fderiv ℝ a y v‖ ≤ A₁ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (ha1 y) (norm_nonneg v))
      have pw : ‖fderiv ℝ a y w‖ ≤ A₁ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (ha1 y) (norm_nonneg w))
      have p4 : ‖fderiv ℝ (fderiv ℝ (gradient H)) (a y) (fderiv ℝ a y v)‖ ≤ K₂ * (A₁ * ‖v‖) :=
        p2.trans (mul_le_mul p3 pv (norm_nonneg _) hK₂)
      have p5 := p1.trans (mul_le_mul p4 pw (norm_nonneg _) (by positivity))
      linarith [show K₂ * (A₁ * ‖v‖) * (A₁ * ‖w‖) = K₂ * A₁ ^ 2 * ‖v‖ * ‖w‖ by ring]
    have ht2 : ‖fderiv ℝ (gradient H) (a y) (fderiv ℝ (fderiv ℝ a) y v w)‖ ≤
        K₁ * A₂ * ‖v‖ * ‖w‖ := by
      have p1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (gradient H) (a y)) (fderiv ℝ (fderiv ℝ a) y v w)
      have p2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ a) y v) w
      have p3 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ a) y) v
      have p4 : ‖fderiv ℝ (fderiv ℝ a) y‖ ≤ A₂ := by
        rw [norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]; exact ha2 y
      have p5 : ‖fderiv ℝ (fderiv ℝ a) y v w‖ ≤ A₂ * ‖v‖ * ‖w‖ :=
        p2.trans (mul_le_mul_of_nonneg_right (p3.trans (mul_le_mul_of_nonneg_right p4 (norm_nonneg v))) (norm_nonneg w))
      have p6 := p1.trans (mul_le_mul (hK1_bd _ (ha_ball y)) p5 (norm_nonneg _) hK₁)
      linarith [show K₁ * (A₂ * ‖v‖ * ‖w‖) = K₁ * A₂ * ‖v‖ * ‖w‖ by ring]
    linarith

/-- If a `C¹` curve `q : ℝ → E` satisfies `q 0 = 0` and `‖q' t‖ ≤ C * ‖q t‖` for all
`t ∈ [0, T]` (with `0 ≤ C`), then `q t = 0` for all `t ∈ [0, T]`. -/
private lemma eq_zero_of_deriv_le_mul_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q q' : ℝ → E} {T C : ℝ} (_hC : 0 ≤ C)
    (hqd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt q (q' t) t)
    (hq0 : q 0 = 0)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖q' t‖ ≤ C * ‖q t‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, q t = 0 := by
  let r : ℝ → ℝ := fun t => Real.exp (-2 * C * t) * ‖q t‖ ^ 2
  have hrd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt r (Real.exp (-2 * C * t) * (2 * inner ℝ (q t) (q' t) - 2 * C * ‖q t‖ ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-2 * C * s)) (Real.exp (-2 * C * t) * (-2 * C)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -2 * C * s) (-2 * C) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * C)
      exact hlin.exp
    have h2 : HasDerivAt (fun s => ‖q s‖ ^ 2) (2 * inner ℝ (q t) (q' t)) t := by
      have heq : (fun s => ‖q s‖ ^ 2) = fun s => inner ℝ (q s) (q s) := by
        funext s; exact (real_inner_self_eq_norm_sq (q s)).symm
      rw [heq]
      have hi := (hqd t ht).inner ℝ (hqd t ht)
      exact hi.congr_deriv (by rw [real_inner_comm (q' t) (q t)]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hr_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv r t ≤ 0 := fun t ht => by
    rw [(hrd t ht).deriv]
    have hcs : inner ℝ (q t) (q' t) ≤ ‖q t‖ * ‖q' t‖ := real_inner_le_norm (q t) (q' t)
    have hb := hbd t ht
    have hmul : ‖q t‖ * ‖q' t‖ ≤ C * ‖q t‖ ^ 2 := by
      nlinarith [norm_nonneg (q t)]
    have hexp : 0 < Real.exp (-2 * C * t) := Real.exp_pos _
    nlinarith
  have hr_anti : AntitoneOn r (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hrd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hrd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => hr_nonpos t (interior_subset ht))
  intro t ht
  have hle : r t ≤ r 0 := hr_anti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hr0 : r 0 = 0 := by simp [r, hq0]
  rw [hr0] at hle
  have hexp : 0 < Real.exp (-2 * C * t) := Real.exp_pos _
  have hsq0 : ‖q t‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖q t‖]
  have hn0 : ‖q t‖ = 0 := by nlinarith [norm_nonneg (q t)]
  exact norm_eq_zero.mp hn0

/-- Along the straight-line characteristic `Φ t y = y - t • ∇H(∇g(y))`, the spatial gradient
of the classical solution `u` remains constant: `∇_x u(t, Φ t y) = ∇g(y)`. -/
private lemma char_grad_u_eq {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T T₁ M₁ M₂ R K₁ : ℝ}
    (hT1_le_T : T₁ ≤ T) (hM2_nn : 0 ≤ M₂) (hK₁ : 0 ≤ K₁)
    (hu_c2 : ContDiff ℝ 2 u)
    (hu_M1' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ u (t, x)‖ ≤ M₁)
    (hu_M2' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖iteratedFDeriv ℝ 2 u (t, x)‖ ≤ M₂)
    (hu_pde : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      deriv (fun s => u (s, x)) t - H (gradient (fun y => u (t, y)) x) = 0)
    (hu0 : ∀ x, u (0, x) = g x)
    (hM1_le_R : M₁ ≤ R)
    (hb₀_ball : ∀ y, gradient g y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hH_lip : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖gradient H q - gradient H p‖ ≤ K₁ * ‖q - p‖) :
    ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      gradient (fun x => u (t, x)) (y - t • gradient H (gradient g y)) = gradient g y := by
  let E := EuclideanSpace ℝ (Fin d)
  let b₀ : E → E := fun y => gradient H (gradient g y)
  let Φ : ℝ → E → E := fun t y => y - t • b₀ y
  intro y
  let gu : ℝ → E := fun t => gradient (fun x => u (t, x)) (Φ t y)
  let q : ℝ → E := fun t => gu t - gradient g y
  have hq0 : q 0 = 0 := by
    have hu0_eq : (fun x => u (0, x)) = g := funext hu0
    change gradient (fun x => u (0, x)) (y - (0 : ℝ) • b₀ y) - gradient g y = 0
    rw [zero_smul, sub_zero, hu0_eq, sub_self]
  let spatGrad : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E))
  have hgu_spat : gu = fun t => spatGrad (fderiv ℝ u (t, Φ t y)) := by
    funext t
    have hfd := (hasFDerivAt_snd_of_differentiableAt ((hu_c2.differentiable (by decide)) (t, Φ t y))).fderiv
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x => u (t, x)) (Φ t y)) = _
    rw [hfd]; rfl
  have hγd : ∀ t : ℝ, HasDerivAt (fun s => (s, Φ s y)) ((1 : ℝ), -b₀ y) t := fun t => by
    have h2 : HasDerivAt (fun s => Φ s y) (-b₀ y) t := by
      dsimp [Φ]
      exact ((hasDerivAt_const t y).sub ((hasDerivAt_id t).smul_const (b₀ y))).congr_deriv (by simp)
    exact (hasDerivAt_id t).prodMk h2
  let gu' : ℝ → E := fun t => spatGrad (fderiv ℝ (fderiv ℝ u) (t, Φ t y) ((1 : ℝ), -b₀ y))
  have hqd : ∀ t ∈ Set.Icc (0 : ℝ) T₁, HasDerivAt q (gu' t) t := fun t _ => by
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) (t, Φ t y) :=
      (hu_c2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, Φ t y)
    have hcomp := spatGrad.hasFDerivAt.comp_hasDerivAt t (hdu.hasFDerivAt.comp_hasDerivAt t (hγd t))
    have h1 : HasDerivAt gu (gu' t) t := by rw [hgu_spat]; exact hcomp
    exact h1.sub_const (gradient g y)
  have hq_bound : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ‖gu' t‖ ≤ (M₂ * K₁) * ‖q t‖ := by
    intro t ht
    have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hT1_le_T⟩
    have hlhs_eq : (fun x : E => deriv (fun s => u (s, x)) t) =
        fun x => fderiv ℝ u (t, x) ((1 : ℝ), (0 : E)) := by
      funext x
      exact (hasDerivAt_fst_of_differentiableAt ((hu_c2.differentiable (by decide)) (t, x))).deriv
    have hrhs_eq : (fun x : E => H (gradient (fun z => u (t, z)) x)) =
        fun x => H (spatGrad (fderiv ℝ u (t, x))) := by
      funext x
      have hfd := (hasFDerivAt_snd_of_differentiableAt ((hu_c2.differentiable (by decide)) (t, x))).fderiv
      change H ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z => u (t, z)) x)) = _
      rw [hfd]; rfl
    have hpde_eq : (fun x : E => fderiv ℝ u (t, x) ((1 : ℝ), (0 : E))) =
        fun x => H (spatGrad (fderiv ℝ u (t, x))) := by
      rw [← hlhs_eq, ← hrhs_eq]
      funext x
      exact sub_eq_zero.mp (hu_pde t htT x)
    have hin : HasFDerivAt (fun x : E => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E) (Φ t y) :=
      ((hasFDerivAt_const (𝕜 := ℝ) t (Φ t y)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (Φ t y))).congr_fderiv
        (by ext v <;> simp)
    have hdu : HasFDerivAt (fun x : E => fderiv ℝ u (t, x))
        ((fderiv ℝ (fderiv ℝ u) (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Φ t y) :=
      ((hu_c2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, Φ t y)).hasFDerivAt.comp (Φ t y) hin
    have hDlhs : HasFDerivAt (fun x : E => fderiv ℝ u (t, x) ((1 : ℝ), (0 : E)))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).comp
          ((fderiv ℝ (fderiv ℝ u) (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E))) (Φ t y) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).hasFDerivAt.comp (Φ t y) hdu
    have hH_at : HasFDerivAt H (InnerProductSpace.toDual ℝ E (gradient H (gu t))) (gu t) :=
      hasGradientAt_iff_hasFDerivAt.mp ((hH.differentiable (by simp)) (gu t)).hasGradientAt
    have hDrhs : HasFDerivAt (fun x : E => H (spatGrad (fderiv ℝ u (t, x))))
        ((InnerProductSpace.toDual ℝ E (gradient H (gu t))).comp
          (spatGrad.comp ((fderiv ℝ (fderiv ℝ u) (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E))))
        (Φ t y) := by
      have h1 := spatGrad.hasFDerivAt.comp (Φ t y) hdu
      have hgu_val : spatGrad (fderiv ℝ u (t, Φ t y)) = gu t := by rw [hgu_spat]
      have hH_at' : HasFDerivAt H (InnerProductSpace.toDual ℝ E (gradient H (gu t)))
          (spatGrad (fderiv ℝ u (t, Φ t y))) := hgu_val.symm ▸ hH_at
      exact hH_at'.comp (Φ t y) h1
    rw [hpde_eq] at hDlhs
    have hfeq := hDlhs.unique hDrhs
    have hsymm := (hu_c2.contDiffAt (x := (t, Φ t y))).isSymmSndFDerivAt (by simp)
    have hinner_v : ∀ v : E,
        inner ℝ (gu' t) v =
          fderiv ℝ (fderiv ℝ u) (t, Φ t y) ((0 : ℝ), v) ((0 : ℝ), gradient H (gu t) - b₀ y) := by
      intro v
      have h1 : inner ℝ (gu' t) v =
          fderiv ℝ (fderiv ℝ u) (t, Φ t y) ((1 : ℝ), -b₀ y) ((0 : ℝ), v) := by
        dsimp [gu', spatGrad]
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      rw [h1, hsymm.eq]
      have hsplit : ((1 : ℝ), -b₀ y) = ((1 : ℝ), (0 : E)) - ((0 : ℝ), b₀ y) := by
        ext <;> simp
      rw [hsplit, map_sub]
      have hfv := congr_arg (fun L : E →L[ℝ] ℝ => L v) hfeq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.inr_apply, InnerProductSpace.toDual_apply_apply] at hfv
      have hspat_inner : ∀ L : (ℝ × E) →L[ℝ] ℝ,
          inner ℝ (gradient H (gu t)) (spatGrad L) = L ((0 : ℝ), gradient H (gu t)) := fun L => by
        rw [real_inner_comm]
        dsimp [spatGrad]
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      rw [hspat_inner] at hfv
      rw [hfv, ← map_sub]
      congr 1; ext <;> simp
    have hgu_ball : gu t ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsu := (slice_u_bounds hu_c2 hu_M1' hu_M2' htT).2.1 (Φ t y)
      rw [← norm_gradient_eq_norm_fderiv] at hsu
      exact hsu.trans hM1_le_R
    have hgradH_diff : ‖gradient H (gu t) - b₀ y‖ ≤ K₁ * ‖q t‖ :=
      hH_lip (gradient g y) (hb₀_ball y) (gu t) hgu_ball
    by_cases h0 : gu' t = 0
    · rw [h0, norm_zero]; positivity
    · have hv := hinner_v (gu' t)
      rw [real_inner_self_eq_norm_sq] at hv
      have hA := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ u) (t, Φ t y) ((0 : ℝ), gu' t)) ((0 : ℝ), gradient H (gu t) - b₀ y)
      have hB := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ u) (t, Φ t y)) ((0 : ℝ), gu' t)
      have hC : ‖fderiv ℝ (fderiv ℝ u) (t, Φ t y)‖ ≤ M₂ := by
        rw [norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]; exact hu_M2' t htT (Φ t y)
      have hn1 : ‖((0 : ℝ), gu' t)‖ = ‖gu' t‖ := by simp [Prod.norm_def]
      have hn2 : ‖((0 : ℝ), gradient H (gu t) - b₀ y)‖ = ‖gradient H (gu t) - b₀ y‖ := by
        simp [Prod.norm_def]
      rw [hn1] at hB
      rw [hn2] at hA
      have hle : ‖gu' t‖ ^ 2 ≤ M₂ * ‖gu' t‖ * (K₁ * ‖q t‖) := by
        have h4 := hB.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
        have h5 := hA.trans (mul_le_mul h4 hgradH_diff (norm_nonneg _) (by positivity))
        rw [Real.norm_eq_abs, ← hv, abs_of_nonneg (sq_nonneg _)] at h5
        exact h5
      have hpos : 0 < ‖gu' t‖ := norm_pos_iff.mpr h0
      exact le_of_mul_le_mul_left (by
        have hsq : ‖gu' t‖ * ‖gu' t‖ = ‖gu' t‖ ^ 2 := (sq ‖gu' t‖).symm
        have hrhs : ‖gu' t‖ * (M₂ * K₁ * ‖q t‖) = M₂ * ‖gu' t‖ * (K₁ * ‖q t‖) := by ring
        linarith) hpos
  have hq_zero := eq_zero_of_deriv_le_mul_norm (by positivity) hqd hq0 hq_bound
  intro t ht
  exact sub_eq_zero.mp (hq_zero t ht)

/-- Rademacher + Jacobian null-set pullback + Fubini along `Ψ(t, y) = (t, y - t • b₀ y)`. -/
private lemma fubini_pullback_ae_good {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {L : NNReal}
    {b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T₁ t₀ : ℝ}
    (ht₀_le_T1 : t₀ ≤ T₁)
    (hf_lip : LipschitzOnWith L f
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_pde : ∀ᵐ p ∂(volume.restrict
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
      deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0)
    (hb₀_c2 : ContDiff ℝ 2 b₀)
    (hΦ_inj : ∀ t ∈ Set.Icc (0 : ℝ) T₁, Function.Injective (fun y => y - t • b₀ y))
    (hΦ_coerc : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ∀ y z,
      (1 / 2 : ℝ) * ‖z‖ ≤ ‖fderiv ℝ (fun w => w - t • b₀ w) y z‖)
    (hΦ_fderiv : ∀ (t : ℝ) y, fderiv ℝ (fun w => w - t • b₀ w) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - t • fderiv ℝ b₀ y) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) t₀)),
      DifferentiableAt ℝ f (t, y - t • b₀ y) ∧
      deriv (fun s => f (s, y - t • b₀ y)) t -
        H (gradient (fun z => f (t, z)) (y - t • b₀ y)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : ℝ → E → E := fun t y => y - t • b₀ y
  let Ψ : ℝ × E → ℝ × E := fun p => (p.1, Φ p.1 p.2)
  have hΨ_hasFDeriv : ∀ p : ℝ × E,
      HasFDerivAt Ψ
        (ContinuousLinearMap.fst ℝ ℝ E |>.prod
          ((ContinuousLinearMap.snd ℝ ℝ E) -
            (p.1 • (fderiv ℝ b₀ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) -
            ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (b₀ p.2)))) p := by
    intro p
    have h1 : HasFDerivAt (fun z : ℝ × E => z.1) (ContinuousLinearMap.fst ℝ ℝ E) p :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℝ × E => z.2) (ContinuousLinearMap.snd ℝ ℝ E) p :=
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    have h3 : HasFDerivAt (fun z : ℝ × E => b₀ z.2)
        ((fderiv ℝ b₀ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
      ((hb₀_c2.differentiable (by decide)) p.2).hasFDerivAt.comp p h2
    have h4 : HasFDerivAt (fun z : ℝ × E => z.1 • b₀ z.2)
        (p.1 • ((fderiv ℝ b₀ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (b₀ p.2)) p := by
      have hsm := h1.smul h3
      exact hsm.congr_fderiv (by ext v <;> simp [add_comm])
    exact h1.prodMk ((h2.sub h4).congr_fderiv (by
      ext v
      · simp [sub_eq_add_neg, add_assoc]
      · simp [sub_eq_add_neg, add_assoc]))
  have hΨ_det_ne : ∀ p ∈ Set.Icc (0 : ℝ) T₁ ×ˢ (Set.univ : Set E), (fderiv ℝ Ψ p).det ≠ 0 := by
    intro p hp
    have hinjL : Function.Injective (fderiv ℝ Ψ p) := by
      intro v₁ v₂ heq
      have hsub : fderiv ℝ Ψ p (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
      rw [(hΨ_hasFDeriv p).fderiv] at hsub
      have h1 : (v₁ - v₂).1 = 0 := congr_arg Prod.fst hsub
      have h2 : (v₁ - v₂).2 - p.1 • fderiv ℝ b₀ p.2 (v₁ - v₂).2 -
          (v₁ - v₂).1 • b₀ p.2 = 0 := congr_arg Prod.snd hsub
      rw [h1, zero_smul, sub_zero] at h2
      have hco := hΦ_coerc p.1 hp.1 p.2 (v₁ - v₂).2
      rw [hΦ_fderiv p.1 p.2] at hco
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply] at hco
      rw [h2, norm_zero] at hco
      have h2z : (v₁ - v₂).2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (v₁ - v₂).2])
      exact sub_eq_zero.mp (Prod.ext h1 h2z)
    have hsurj : Function.Surjective (fderiv ℝ Ψ p).toLinearMap :=
      LinearMap.surjective_of_injective hinjL
    let e := LinearEquiv.ofBijective (fderiv ℝ Ψ p).toLinearMap ⟨hinjL, hsurj⟩
    have h1 : LinearMap.det ((fderiv ℝ Ψ p).toLinearMap.comp e.symm.toLinearMap) = 1 := by
      have hid : (fderiv ℝ Ψ p).toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => e.apply_symm_apply x
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp] at h1
    intro h0
    change LinearMap.det (fderiv ℝ Ψ p).toLinearMap = 0 at h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure E))
    infer_instance
  let U : Set (ℝ × E) := Set.Ioo (0 : ℝ) t₀ ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hf_ae_good_U : ∀ᵐ p ∂(volume.restrict U),
      DifferentiableAt ℝ f p ∧
      deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0 := by
    have hsub1 : U ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
    have hsub2 : U ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono (Set.Ioo_subset_Ioi_self.trans Set.Ioi_subset_Ici_self) Subset.rfl
    have hpde_U := ae_restrict_of_ae_restrict_of_subset hsub1 hf_pde
    have hdiff_within : ∀ᵐ p ∂(volume.restrict U), DifferentiableWithinAt ℝ f U p :=
      (hf_lip.mono hsub2).ae_differentiableWithinAt hU_meas
    filter_upwards [hdiff_within, hpde_U, ae_restrict_mem hU_meas] with p hdw hpde hpU
    exact ⟨hdw.differentiableAt (hU_open.mem_nhds hpU), hpde⟩
  let BadU : Set (ℝ × E) := {p ∈ U | ¬ (DifferentiableAt ℝ f p ∧
    deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0)}
  have hBadU_null : volume BadU = 0 := by
    have h := hf_ae_good_U
    rw [ae_restrict_iff' hU_meas, ae_iff] at h
    convert h using 2
    ext p; simp [BadU]
  rcases exists_measurable_superset_of_null hBadU_null with ⟨N, hBad_sub_N, hN_meas, hN_null⟩
  let BadPull : Set (ℝ × E) := U ∩ Ψ ⁻¹' N
  have hΨ_cont : Continuous Ψ :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul (hb₀_c2.continuous.comp continuous_snd)))
  have hBadPull_meas : MeasurableSet BadPull :=
    hU_meas.inter (hΨ_cont.measurable hN_meas)
  have hBadPull_null : volume BadPull = 0 := by
    have hΨ_inj_BP : Set.InjOn Ψ BadPull := fun p₁ hp₁ p₂ hp₂ heq => by
      have ht_eq : p₁.1 = p₂.1 := by simpa [Ψ] using congr_arg Prod.fst heq
      have hx_eq : Φ p₁.1 p₁.2 = Φ p₂.1 p₂.2 := by simpa [Ψ] using congr_arg Prod.snd heq
      rw [ht_eq] at hx_eq
      have hy_eq := hΦ_inj p₂.1 ⟨hp₂.1.1.1.le, hp₂.1.1.2.le.trans ht₀_le_T1⟩ hx_eq
      exact Prod.ext ht_eq hy_eq
    have hΨ_fd_BP : ∀ p ∈ BadPull, HasFDerivWithinAt Ψ (fderiv ℝ Ψ p) BadPull p := fun p _ =>
      (hΨ_hasFDeriv p).hasFDerivWithinAt.congr_fderiv (hΨ_hasFDeriv p).fderiv.symm
    have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hBadPull_meas hΨ_fd_BP hΨ_inj_BP (fun _ => (1 : ENNReal))
    simp only [mul_one, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      one_mul] at hlin
    have him_null : volume (Ψ '' BadPull) = 0 :=
      measure_mono_null (fun q ⟨p, hp, hpeq⟩ => hpeq ▸ hp.2) hN_null
    rw [him_null] at hlin
    have hae_zero : (fun p => ENNReal.ofReal |(fderiv ℝ Ψ p).det|) =ᵐ[volume.restrict BadPull] 0 :=
      (lintegral_eq_zero_iff (by
        have hΨ_c1 : Continuous (fderiv ℝ Ψ) := by
          have heq : fderiv ℝ Ψ = fun p =>
              (ContinuousLinearMap.inl ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ ℝ E) +
                (ContinuousLinearMap.inr ℝ ℝ E).comp
                  ((ContinuousLinearMap.snd ℝ ℝ E) -
                    (p.1 • (fderiv ℝ b₀ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) -
                    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (b₀ p.2))) := by
            funext p
            rw [(hΨ_hasFDeriv p).fderiv]
            ext v <;> simp
          rw [heq]
          have h1 : Continuous (fun p : ℝ × E => p.1 • ((fderiv ℝ b₀ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) :=
            continuous_fst.smul (((ContinuousLinearMap.compL ℝ (ℝ × E) E E).flip
              (ContinuousLinearMap.snd ℝ ℝ E)).continuous.comp
              ((hb₀_c2.continuous_fderiv (by decide)).comp continuous_snd))
          have h2 : Continuous (fun p : ℝ × E => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (b₀ p.2)) :=
            ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous).comp
              (hb₀_c2.continuous.comp continuous_snd)
          exact continuous_const.add
            ((ContinuousLinearMap.compL ℝ (ℝ × E) E (ℝ × E) (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp
              ((continuous_const.sub h1).sub h2))
        exact (ENNReal.continuous_ofReal.comp (continuous_abs.comp
          (ContinuousLinearMap.continuous_det.comp hΨ_c1))).measurable)).mp hlin.symm
    have hae_pos : ∀ᵐ p ∂(volume.restrict BadPull), (0 : ENNReal) < ENNReal.ofReal |(fderiv ℝ Ψ p).det| := by
      filter_upwards [ae_restrict_mem hBadPull_meas] with p hp
      exact ENNReal.ofReal_pos.mpr (abs_pos.mpr
        (hΨ_det_ne p ⟨⟨hp.1.1.1.le, hp.1.1.2.le.trans ht₀_le_T1⟩, mem_univ _⟩))
    have hae_false : ∀ᵐ p ∂(volume.restrict BadPull), False := by
      filter_upwards [hae_zero, hae_pos] with p hz hpos
      rw [hz] at hpos; exact lt_irrefl 0 hpos
    rw [ae_iff] at hae_false
    simpa [Measure.restrict_apply_univ] using hae_false
  have hnot_bad : ∀ᵐ p ∂(volume.restrict U), p ∉ BadPull := by
    rw [ae_restrict_iff' hU_meas, ae_iff]
    have hsub : {p | ¬ (p ∈ U → p ∉ BadPull)} ⊆ BadPull := fun p hp => by
      push Not at hp; exact hp.2
    exact measure_mono_null hsub hBadPull_null
  have hprod : volume.restrict U = (volume.restrict (Set.Ioo (0 : ℝ) t₀)).prod (volume : Measure E) := by
    have h1 : (volume : Measure (ℝ × E)) = (volume : Measure ℝ).prod (volume : Measure E) := rfl
    rw [h1, Measure.restrict_prod_eq_prod_univ]
  rw [hprod] at hnot_bad
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) t₀)), ∀ᵐ y : E ∂volume, (t, y) ∉ BadPull :=
    Measure.ae_ae_of_ae_prod hnot_bad
  have h2 : ∀ᵐ y : E ∂volume, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) t₀)), (t, y) ∉ BadPull :=
    (Measure.ae_ae_comm (p := fun t y => (t, y) ∉ BadPull) hBadPull_meas.compl).mp h1
  filter_upwards [h2] with y hy
  filter_upwards [hy, ae_restrict_mem measurableSet_Ioo] with t hnt htIoo
  by_contra hbad
  have hmem : Ψ (t, y) ∈ BadU := ⟨⟨htIoo, mem_univ _⟩, hbad⟩
  exact hnt ⟨⟨htIoo, mem_univ _⟩, hBad_sub_N hmem⟩

theorem main_proof :
    ∀ (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) H →
      ∀ (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        (∃ L : NNReal, LipschitzOnWith L f
          (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) →
        OMA.S_mo_433319.IsSemiconvexOnHalfSpace f →
        OMA.S_mo_433319.HasBoundedSmoothDerivs (fun x => f (0, x)) →
        (∀ᵐ p ∂(volume.restrict
            (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
          deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0) →
        ∀ (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
          OMA.S_mo_433319.IsClassicalHJSolution H T u →
          (∀ x, u (0, x) = f (0, x)) →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ T ∧
            ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ x, f (t, x) = u (t, x) := by
  intro d H hH f ⟨L, hf_lip⟩ ⟨C_f_raw, hf_sc_raw⟩ ⟨hg_smooth, hg_bd⟩ hf_pde
    T u ⟨hT_pos, hu_c2, ⟨M₁_raw, hu_M1⟩, ⟨M₂_raw, hu_M2⟩, hu_pde⟩ hu0
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun x => f (0, x)
  -- Non-negative bounds
  let C_f : ℝ := max C_f_raw 0
  let M₁ : ℝ := max M₁_raw 0
  let M₂ : ℝ := max M₂_raw 0
  have hCf_nn : 0 ≤ C_f := le_max_right _ _
  have hM1_nn : 0 ≤ M₁ := le_max_right _ _
  have hM2_nn : 0 ≤ M₂ := le_max_right _ _
  have hu_M1' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ u (t, x)‖ ≤ M₁ :=
    fun t ht x => (hu_M1 t ht x).trans (le_max_left _ _)
  have hu_M2' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖iteratedFDeriv ℝ 2 u (t, x)‖ ≤ M₂ :=
    fun t ht x => (hu_M2 t ht x).trans (le_max_left _ _)
  -- Bounds on g's derivatives of orders 1, 2, 3
  rcases hg_bd 1 with ⟨G₁_raw, hG1_raw⟩
  rcases hg_bd 2 with ⟨G₂_raw, hG2_raw⟩
  rcases hg_bd 3 with ⟨G₃_raw, hG3_raw⟩
  let G₁ : ℝ := max G₁_raw 0
  let G₂ : ℝ := max G₂_raw 0
  let G₃ : ℝ := max G₃_raw 0
  have hG1_nn : 0 ≤ G₁ := le_max_right _ _
  have hG2_nn : 0 ≤ G₂ := le_max_right _ _
  have hG3_nn : 0 ≤ G₃ := le_max_right _ _
  have hgradg_bd : ∀ y : E, ‖gradient g y‖ ≤ G₁ := fun y => by
    rw [norm_gradient_eq_norm_fderiv, norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact (hG1_raw y).trans (le_max_left _ _)
  have hgradg_inf : ContDiff ℝ (⊤ : ℕ∞) (gradient g) := contDiff_gradient (by simpa using hg_smooth)
  have hgradg_c2 : ContDiff ℝ 2 (gradient g) := hgradg_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgradg_d1 : ∀ y : E, ‖fderiv ℝ (gradient g) y‖ ≤ G₂ := fun y => by
    have hgrad_eq : gradient g = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ g := by funext z; rfl
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one, hgrad_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      ← norm_fderiv_eq_norm_iteratedFDeriv_one, norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    exact (hG2_raw y).trans (le_max_left _ _)
  have hgradg_d2 : ∀ y : E, ‖iteratedFDeriv ℝ 2 (gradient g) y‖ ≤ G₃ := fun y => by
    have hgrad_eq : gradient g = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ g := by funext z; rfl
    rw [hgrad_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_fderiv_fderiv_fderiv_eq_norm_iteratedFDeriv_three]
    exact (hG3_raw y).trans (le_max_left _ _)
  -- Radius R containing all gradients of g, u, and f
  let R : ℝ := max G₁ (max M₁ (L : ℝ)) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  rcases H_compact_ball_bounds hH R with
    ⟨K₀, K₁, K₂, hK₀, hK₁, hK₂, hH_K0, hH_K1, hH_K2, hH_lip, hH_rem⟩
  -- Characteristic velocity b₀(y) := ∇H(∇g(y))
  let b₀ : E → E := fun y => gradient H (gradient g y)
  have hb₀_ball : ∀ y : E, gradient g y ∈ Metric.closedBall (0 : E) R := fun y => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hgradg_bd y).trans (by dsimp [R]; linarith [le_max_left G₁ (max M₁ (L : ℝ))])
  have hb₀_norm : ∀ y : E, ‖b₀ y‖ ≤ K₀ := fun y => hH_K0 _ (hb₀_ball y)
  rcases comp_gradH_c2_bounds hH hK₁ hK₂ hG2_nn hG3_nn hgradg_c2 hb₀_ball hH_K1 hH_K2
    hgradg_d1 hgradg_d2 with ⟨hb₀_c2, hb₀_d1, hb₀_d2⟩
  let B₁ : ℝ := K₁ * G₂
  let B₂ : ℝ := K₂ * G₂ ^ 2 + K₁ * G₃
  have hB1_nn : 0 ≤ B₁ := by positivity
  have hB2_nn : 0 ≤ B₂ := by positivity
  -- Characteristic flow Φ(t, y) = y - t • b₀ y
  let Φ : ℝ → E → E := fun t y => y - t • b₀ y
  -- Time horizon T₁ where t * B₁ ≤ 1/2
  let T₁ : ℝ := min T (1 / (2 * (B₁ + 1)))
  have hT1_pos : 0 < T₁ := lt_min hT_pos (by positivity)
  have hT1_le_T : T₁ ≤ T := min_le_left _ _
  have hT1_B1 : T₁ * B₁ ≤ 1 / 2 := by
    have h1 : T₁ ≤ 1 / (2 * (B₁ + 1)) := min_le_right _ _
    have hden : 0 < 2 * (B₁ + 1) := by linarith
    have h2 : T₁ * (2 * (B₁ + 1)) ≤ 1 := (le_div_iff₀ hden).mp h1
    linarith [hT1_pos, show T₁ * (2 * (B₁ + 1)) = 2 * (T₁ * B₁) + 2 * T₁ by ring]
  -- Lipschitz bound on b₀
  have hb₀_lip : ∀ y₁ y₂ : E, ‖b₀ y₁ - b₀ y₂‖ ≤ B₁ * ‖y₁ - y₂‖ := fun y₁ y₂ => by
    have hdiff : ∀ z ∈ Set.univ, HasFDerivWithinAt b₀ (fderiv ℝ b₀ z) Set.univ z := fun z _ =>
      ((hb₀_c2.differentiable (by decide)) z).hasFDerivAt.hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      (fun z _ => hb₀_d1 z) convex_univ (mem_univ y₂) (mem_univ y₁)
  -- Properties of Φ t for t ∈ [0, T₁]
  have hΦ_c2 : ∀ t : ℝ, ContDiff ℝ 2 (Φ t) := fun t =>
    contDiff_id.sub (hb₀_c2.const_smul t)
  have hΦ_fderiv : ∀ t y, fderiv ℝ (Φ t) y =
      ContinuousLinearMap.id ℝ E - t • fderiv ℝ b₀ y := fun t y => by
    have h1 : HasFDerivAt (Φ t) (ContinuousLinearMap.id ℝ E - t • fderiv ℝ b₀ y) y :=
      (hasFDerivAt_id y).sub (((hb₀_c2.differentiable (by decide)) y).hasFDerivAt.const_smul t)
    exact h1.fderiv
  have hΦ_d1 : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ∀ y, ‖fderiv ℝ (Φ t) y‖ ≤ 3 / 2 := fun t ht y => by
    rw [hΦ_fderiv t y]
    have h1 := norm_sub_le (ContinuousLinearMap.id ℝ E) (t • fderiv ℝ b₀ y)
    have h2 : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ‖t • fderiv ℝ b₀ y‖ ≤ t * B₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (hb₀_d1 y) ht.1
    have htB : t * B₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2 hB1_nn).trans hT1_B1
    linarith
  have hΦ_d2 : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ∀ y, ‖iteratedFDeriv ℝ 2 (Φ t) y‖ ≤ T₁ * B₂ := fun t ht y => by
    rw [← norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    have hfeq : fderiv ℝ (Φ t) = fun z => ContinuousLinearMap.id ℝ E - t • fderiv ℝ b₀ z :=
      funext (hΦ_fderiv t)
    rw [hfeq]
    have hdiff : HasFDerivAt (fun z => ContinuousLinearMap.id ℝ E - t • fderiv ℝ b₀ z)
        (-(t • fderiv ℝ (fderiv ℝ b₀) y)) y := by
      have hdb := ((hb₀_c2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero y).hasFDerivAt
      have h := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E) y).sub (hdb.const_smul t)
      exact h.congr_fderiv (by simp; rfl)
    rw [hdiff.fderiv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two]
    exact mul_le_mul ht.2 (hb₀_d2 y) (norm_nonneg _) hT1_pos.le
  have hΦ_coerc : ∀ t ∈ Set.Icc (0 : ℝ) T₁, ∀ y z, (1 / 2 : ℝ) * ‖z‖ ≤ ‖fderiv ℝ (Φ t) y z‖ := by
    intro t ht y z
    rw [hΦ_fderiv t y]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    have h1 := norm_sub_norm_le z (t • fderiv ℝ b₀ y z)
    have h2 : ‖t • fderiv ℝ b₀ y z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have h3 := ContinuousLinearMap.le_opNorm (fderiv ℝ b₀ y) z
      have h4 := h3.trans (mul_le_mul_of_nonneg_right (hb₀_d1 y) (norm_nonneg z))
      have h5 : t * ‖fderiv ℝ b₀ y z‖ ≤ t * (B₁ * ‖z‖) := mul_le_mul_of_nonneg_left h4 ht.1
      have htB : t * B₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2 hB1_nn).trans hT1_B1
      have h6 : (t * B₁) * ‖z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right htB (norm_nonneg z)
      linarith [show t * (B₁ * ‖z‖) = (t * B₁) * ‖z‖ by ring]
    linarith
  -- Injectivity and surjectivity of Φ t on [0, T₁]
  have hΦ_inj : ∀ t ∈ Set.Icc (0 : ℝ) T₁, Function.Injective (Φ t) := by
    intro t ht y₁ y₂ heq
    have hdiff : y₁ - y₂ = t • (b₀ y₁ - b₀ y₂) := by
      have : y₁ - t • b₀ y₁ = y₂ - t • b₀ y₂ := heq
      rw [smul_sub]
      calc y₁ - y₂ = (y₁ - t • b₀ y₁) - (y₂ - t • b₀ y₂) + (t • b₀ y₁ - t • b₀ y₂) := by abel
      _ = t • b₀ y₁ - t • b₀ y₂ := by rw [this, sub_self, zero_add]
    have hn : ‖y₁ - y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
      have h0 : ‖y₁ - y₂‖ = t * ‖b₀ y₁ - b₀ y₂‖ := by
        calc ‖y₁ - y₂‖ = ‖t • (b₀ y₁ - b₀ y₂)‖ := congr_arg norm hdiff
        _ = t * ‖b₀ y₁ - b₀ y₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hl := mul_le_mul_of_nonneg_left (hb₀_lip y₁ y₂) ht.1
      have htB : t * B₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2 hB1_nn).trans hT1_B1
      have h6 := mul_le_mul_of_nonneg_right htB (norm_nonneg (y₁ - y₂))
      linarith [h0, show t * (B₁ * ‖y₁ - y₂‖) = (t * B₁) * ‖y₁ - y₂‖ by ring]
    have hz : ‖y₁ - y₂‖ = 0 := by linarith [norm_nonneg (y₁ - y₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hΦ_surj : ∀ t ∈ Set.Icc (0 : ℝ) T₁, Function.Surjective (Φ t) := by
    intro t ht x
    let F_x : E → E := fun y => x + t • b₀ y
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) F_x := by
      refine ⟨by norm_num, ?_⟩
      refine LipschitzWith.of_dist_le_mul (fun y₁ y₂ => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(x + t • b₀ y₁) - (x + t • b₀ y₂)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf]
      have hl := mul_le_mul_of_nonneg_left (hb₀_lip y₁ y₂) ht.1
      have htB : t * B₁ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2 hB1_nn).trans hT1_B1
      have h6 := mul_le_mul_of_nonneg_right htB (norm_nonneg (y₁ - y₂))
      linarith [show t * (B₁ * ‖y₁ - y₂‖) = (t * B₁) * ‖y₁ - y₂‖ by ring]
    refine ⟨hcontr.fixedPoint F_x, ?_⟩
    have hfix : x + t • b₀ (hcontr.fixedPoint F_x) = hcontr.fixedPoint F_x :=
      hcontr.fixedPoint_isFixedPt
    dsimp [Φ]
    calc hcontr.fixedPoint F_x - t • b₀ (hcontr.fixedPoint F_x)
        = (x + t • b₀ (hcontr.fixedPoint F_x)) - t • b₀ (hcontr.fixedPoint F_x) := by rw [hfix]
      _ = x := by abel
  -- ==========================================================================
  -- Step 4: Characteristics of the classical solution u: ∇_x u(t, Φ t y) = ∇g y
  -- ==========================================================================
  have hgrad_u_char : ∀ y : E, ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      gradient (fun x => u (t, x)) (Φ t y) = gradient g y :=
    char_grad_u_eq hH hT1_le_T hM2_nn hK₁ hu_c2 hu_M1' hu_M2' hu_pde hu0
      (by dsimp [R]; linarith [le_max_left M₁ (L : ℝ), le_max_right G₁ (max M₁ (L : ℝ))])
      hb₀_ball hH_lip
  -- ==========================================================================
  -- Step 5: Pull back w = f - u along Φ and set up semiconvexity + sup S*
  -- ==========================================================================
  let w : ℝ × E → ℝ := fun p => f p - u p
  let v : ℝ → E → ℝ := fun t y => w (t, Φ t y)
  have hv0 : ∀ y : E, v 0 y = 0 := fun y => by
    simp [v, w, Φ, hu0]
  -- Semiconvexity of v(t, ·) uniformly on [0, T₁]
  let C₁ : ℝ := C_f + M₂ / 2
  let L_w : ℝ := (L : ℝ) + M₁
  let C₂ : ℝ := C₁ * (3 / 2 : ℝ) ^ 2 + L_w * (T₁ * B₂) / 2 + 1
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hLw_nn : 0 ≤ L_w := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hv_sc : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      ConvexOn ℝ Set.univ (fun y => v t y + C₂ * ‖y‖ ^ 2) := by
    intro t ht
    have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hT1_le_T⟩
    have hsu := slice_u_bounds hu_c2 hu_M1' hu_M2' htT
    -- w(t, ·) is L_w-Lipschitz
    have hw_lip : ∀ x₁ x₂ : E, |w (t, x₁) - w (t, x₂)| ≤ L_w * ‖x₁ - x₂‖ := fun x₁ x₂ => by
      have hf1 : |f (t, x₁) - f (t, x₂)| ≤ (L : ℝ) * ‖x₁ - x₂‖ := by
        have hl := hf_lip.dist_le_mul (x := (t, x₁)) (y := (t, x₂)) ⟨ht.1, mem_univ _⟩ ⟨ht.1, mem_univ _⟩
        simpa [Real.dist_eq, Prod.dist_eq, dist_eq_norm] using hl
      have hu1 : |u (t, x₁) - u (t, x₂)| ≤ M₁ * ‖x₁ - x₂‖ := by
        have hdiff : ∀ x ∈ Set.univ,
            HasFDerivWithinAt (fun z => u (t, z)) (fderiv ℝ (fun z => u (t, z)) x) Set.univ x := fun x _ =>
          ((hsu.1.differentiable (by decide)) x).hasFDerivAt.hasFDerivWithinAt
        simpa [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
            (fun x _ => hsu.2.1 x) convex_univ (mem_univ x₂) (mem_univ x₁)
      have htri : |w (t, x₁) - w (t, x₂)| ≤ |f (t, x₁) - f (t, x₂)| + |u (t, x₁) - u (t, x₂)| := by
        have heq : w (t, x₁) - w (t, x₂) = (f (t, x₁) - f (t, x₂)) + (-(u (t, x₁) - u (t, x₂))) := by
          dsimp [w]; ring
        rw [heq]
        calc |(f (t, x₁) - f (t, x₂)) + (-(u (t, x₁) - u (t, x₂)))|
            ≤ |f (t, x₁) - f (t, x₂)| + |-(u (t, x₁) - u (t, x₂))| := abs_add_le _ _
          _ = |f (t, x₁) - f (t, x₂)| + |u (t, x₁) - u (t, x₂)| := by rw [abs_neg]
      linarith [show L_w * ‖x₁ - x₂‖ = (L : ℝ) * ‖x₁ - x₂‖ + M₁ * ‖x₁ - x₂‖ by dsimp [L_w]; ring]
    -- f(t, ·) + C_f ‖·‖² is convex, and -u(t, ·) + (M₂/2) ‖·‖² is convex
    have hf_t_sc : ConvexOn ℝ Set.univ (fun x : E => f (t, x) + C_f * ‖x‖ ^ 2) := by
      refine ⟨convex_univ, fun x₀ _ x₁ _ a b ha hb hab => ?_⟩
      have h1 := hf_sc_raw.2 (x := (t, x₀)) (y := (t, x₁)) ⟨ht.1, mem_univ _⟩ ⟨ht.1, mem_univ _⟩ ha hb hab
      have ht_comb : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ht_comb] at h1
      -- Raise C_f_raw to C_f = max C_f_raw 0 using convexity of ‖·‖²
      have hnsq : ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 2) := by
        have h := semiconvex_of_c2_bound (u := fun _ : E => (0 : ℝ)) (M := 2) (by norm_num)
          contDiff_const (fun _ => by simp)
        simpa using h
      have h2 := hnsq.2 (mem_univ x₀) (mem_univ x₁) ha hb hab
      simp only [smul_eq_mul] at h2 ⊢
      have hdiff : 0 ≤ C_f - C_f_raw := sub_nonneg.mpr (le_max_left _ _)
      have h3 : (C_f - C_f_raw) * ‖a • x₀ + b • x₁‖ ^ 2 ≤
          (C_f - C_f_raw) * (a * ‖x₀‖ ^ 2 + b * ‖x₁‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hdiff
      have h4 : C_f_raw * t ^ 2 = a * (C_f_raw * t ^ 2) + b * (C_f_raw * t ^ 2) := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hu_t_sc : ConvexOn ℝ Set.univ (fun x : E => -u (t, x) + (M₂ / 2) * ‖x‖ ^ 2) :=
      semiconvex_of_c2_bound hM2_nn hsu.1.neg (fun x => by
        change ‖iteratedFDeriv ℝ 2 (-(fun z => u (t, z))) x‖ ≤ M₂
        rw [iteratedFDeriv_neg_apply, norm_neg]
        exact hsu.2.2 x)
    have hw_sc : ConvexOn ℝ Set.univ (fun x : E => w (t, x) + C₁ * ‖x‖ ^ 2) := by
      have heq : (fun x : E => w (t, x) + C₁ * ‖x‖ ^ 2) =
          (fun x => f (t, x) + C_f * ‖x‖ ^ 2) + (fun x => -u (t, x) + (M₂ / 2) * ‖x‖ ^ 2) := by
        funext x; simp only [Pi.add_apply, w, C₁]; ring
      rw [heq]; exact hf_t_sc.add hu_t_sc
    have hcomp_sc := semiconvex_comp_c2 hC₁_nn hLw_nn (by norm_num) (by positivity)
      hw_lip hw_sc (hΦ_c2 t) (hΦ_d1 t ht) (hΦ_d2 t ht)
    have hnsq : ConvexOn ℝ Set.univ (fun y : E => ‖y‖ ^ 2) := by
      have h := semiconvex_of_c2_bound (u := fun _ : E => (0 : ℝ)) (M := 2) (by norm_num)
        contDiff_const (fun _ => by simp)
      simpa using h
    have heq : (fun y : E => v t y + C₂ * ‖y‖ ^ 2) =
        (fun y => w (t, Φ t y) + (C₁ * (3 / 2 : ℝ) ^ 2 + L_w * (T₁ * B₂) / 2) * ‖y‖ ^ 2) +
        (fun y => ‖y‖ ^ 2) := by
      funext y; simp only [Pi.add_apply, v, C₂]; ring
    rw [heq]; exact hcomp_sc.add hnsq
  -- Uniform Lipschitz bound of t ↦ v t y on [0, T₁]
  let L_t : ℝ := L_w * (1 + K₀)
  have hLt_nn : 0 ≤ L_t := by positivity
  have hv_lip_t : ∀ y : E, ∀ s₁ ∈ Set.Icc (0 : ℝ) T₁, ∀ s₂ ∈ Set.Icc (0 : ℝ) T₁,
      |v s₁ y - v s₂ y| ≤ L_t * |s₁ - s₂| := by
    intro y s₁ hs₁ s₂ hs₂
    have hdist_Φ : ‖Φ s₁ y - Φ s₂ y‖ ≤ K₀ * |s₁ - s₂| := by
      have heq : Φ s₁ y - Φ s₂ y = -(s₁ - s₂) • b₀ y := by
        dsimp [Φ]; rw [neg_smul, sub_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb₀_norm y) (abs_nonneg _)
    have hdist_p : ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ ≤ (1 + K₀) * |s₁ - s₂| := by
      rw [Prod.norm_def]
      have h1 : ‖s₁ - s₂‖ = |s₁ - s₂| := Real.norm_eq_abs _
      simp only [Prod.fst_sub, Prod.snd_sub, h1]
      have ha1 : |s₁ - s₂| ≤ (1 + K₀) * |s₁ - s₂| := by
        linarith [mul_nonneg hK₀ (abs_nonneg (s₁ - s₂))]
      have ha2 : ‖Φ s₁ y - Φ s₂ y‖ ≤ (1 + K₀) * |s₁ - s₂| :=
        hdist_Φ.trans (by linarith [abs_nonneg (s₁ - s₂)])
      exact max_le ha1 ha2
    have hf_d : |f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)| ≤ (L : ℝ) * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ := by
      have hl := hf_lip.dist_le_mul (x := (s₁, Φ s₁ y)) (y := (s₂, Φ s₂ y)) ⟨hs₁.1, mem_univ _⟩ ⟨hs₂.1, mem_univ _⟩
      rw [Real.dist_eq, dist_eq_norm] at hl
      exact hl
    have hu_d : |u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y)| ≤ M₁ * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ := by
      have hconv : Convex ℝ (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E)) :=
        (convex_Icc 0 T).prod convex_univ
      have hdiff : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E),
          HasFDerivWithinAt u (fderiv ℝ u p) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) p := fun p _ =>
        ((hu_c2.differentiable (by decide)) p).hasFDerivAt.hasFDerivWithinAt
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
        (fun p hp => hu_M1' p.1 hp.1 p.2) hconv
        (x := (s₂, Φ s₂ y)) (y := (s₁, Φ s₁ y))
        ⟨⟨hs₂.1, hs₂.2.trans hT1_le_T⟩, mem_univ _⟩ ⟨⟨hs₁.1, hs₁.2.trans hT1_le_T⟩, mem_univ _⟩
      rwa [Real.norm_eq_abs] at h
    have htri : |v s₁ y - v s₂ y| ≤ |f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)| + |u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y)| := by
      have heq : v s₁ y - v s₂ y = (f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)) + (-(u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y))) := by
        dsimp [v, w]; ring
      rw [heq]
      calc |(f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)) + (-(u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y)))|
          ≤ |f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)| + |-(u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y))| := abs_add_le _ _
        _ = |f (s₁, Φ s₁ y) - f (s₂, Φ s₂ y)| + |u (s₁, Φ s₁ y) - u (s₂, Φ s₂ y)| := by rw [abs_neg]
    have h4 : |v s₁ y - v s₂ y| ≤ L_w * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ := by
      linarith [htri, hf_d, hu_d, show L_w * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ =
        (L : ℝ) * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ + M₁ * ‖(s₁, Φ s₁ y) - (s₂, Φ s₂ y)‖ by dsimp [L_w]; ring]
    exact h4.trans (by
      have := mul_le_mul_of_nonneg_left hdist_p hLw_nn
      linarith [show L_w * ((1 + K₀) * |s₁ - s₂|) = L_t * |s₁ - s₂| by dsimp [L_t]; ring])
  -- Choose contraction horizon t₀ > 0
  let t₀ : ℝ := min T₁ (1 / (32 * K₁ * C₂ + 1))
  have ht₀_pos : 0 < t₀ := lt_min hT1_pos (by positivity)
  have ht₀_le_T1 : t₀ ≤ T₁ := min_le_left _ _
  have ht₀_le_T : t₀ ≤ T := ht₀_le_T1.trans hT1_le_T
  have ht₀_small : t₀ * (16 * K₁ * C₂) ≤ 1 / 2 := by
    have h1 : t₀ ≤ 1 / (32 * K₁ * C₂ + 1) := min_le_right _ _
    have hden : 0 < 32 * K₁ * C₂ + 1 := by positivity
    have h2 : t₀ * (32 * K₁ * C₂ + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
    linarith [ht₀_pos, show t₀ * (32 * K₁ * C₂ + 1) = 2 * (t₀ * (16 * K₁ * C₂)) + t₀ by ring]
  -- Define S* := sup { |v t y| : t ∈ [0, t₀], y ∈ E }
  let Sset : Set ℝ := {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) t₀, ∃ y : E, r = |v t y|}
  have hSset_ne : Sset.Nonempty := ⟨|v 0 0|, 0, ⟨le_rfl, ht₀_pos.le⟩, 0, rfl⟩
  have hSset_bdd : BddAbove Sset := by
    refine ⟨L_t * T₁, ?_⟩
    rintro r ⟨t, ht, y, rfl⟩
    have h1 := hv_lip_t y t ⟨ht.1, ht.2.trans ht₀_le_T1⟩ 0 ⟨le_rfl, hT1_pos.le⟩
    rw [hv0 y, sub_zero, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ht.2.trans ht₀_le_T1) hLt_nn)
  let Sstar : ℝ := sSup Sset
  have hSstar_nn : 0 ≤ Sstar := by
    have : (0 : ℝ) ≤ |v 0 0| := abs_nonneg _
    exact this.trans (le_csSup hSset_bdd ⟨0, ⟨le_rfl, ht₀_pos.le⟩, 0, rfl⟩)
  have hv_le_Sstar : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ y : E, |v t y| ≤ Sstar :=
    fun t ht y => le_csSup hSset_bdd ⟨t, ht, y, rfl⟩
  -- ==========================================================================
  -- Step 6: Rademacher + Jacobian pullback + Fubini + contraction S* ≤ (1/2) S*
  -- ==========================================================================
  have hFub : ∀ᵐ y : E ∂volume, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) t₀)),
      DifferentiableAt ℝ f (t, Φ t y) ∧
      deriv (fun s => f (s, Φ t y)) t - H (gradient (fun z => f (t, z)) (Φ t y)) = 0 :=
    fubini_pullback_ae_good ht₀_le_T1 hf_lip hf_pde hb₀_c2 hΦ_inj hΦ_coerc hΦ_fderiv
  -- At any good point (t, y) ∈ (0, t₀) × E, bound |deriv (fun s => v s y) t| ≤ 16 * K₁ * C₂ * Sstar
  have hv_deriv_bound : ∀ y : E, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      DifferentiableAt ℝ f (t, Φ t y) →
      deriv (fun s => f (s, Φ t y)) t - H (gradient (fun z => f (t, z)) (Φ t y)) = 0 →
      |deriv (fun s => v s y) t| ≤ 16 * K₁ * C₂ * Sstar := by
    intro y t ht hf_diff hf_eq
    have ht_T1 : t ∈ Set.Icc (0 : ℝ) T₁ := ⟨ht.1.le, ht.2.le.trans ht₀_le_T1⟩
    have ht_T : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le.trans ht₀_le_T⟩
    have ht_t0 : t ∈ Set.Icc (0 : ℝ) t₀ := ⟨ht.1.le, ht.2.le⟩
    have hu_diff : DifferentiableAt ℝ u (t, Φ t y) := (hu_c2.differentiable (by decide)) (t, Φ t y)
    have hw_diff : DifferentiableAt ℝ w (t, Φ t y) := hf_diff.sub hu_diff
    -- Compute deriv (fun s => v s y) t by chain rule
    have hγd : HasDerivAt (fun s => (s, Φ s y)) ((1 : ℝ), -b₀ y) t := by
      have h2 : HasDerivAt (fun s => Φ s y) (-b₀ y) t := by
        dsimp [Φ]
        exact ((hasDerivAt_const t y).sub ((hasDerivAt_id t).smul_const (b₀ y))).congr_deriv (by simp)
      exact (hasDerivAt_id t).prodMk h2
    have hvd_t : HasDerivAt (fun s => v s y) (fderiv ℝ w (t, Φ t y) ((1 : ℝ), -b₀ y)) t := by
      change HasDerivAt (w ∘ fun s => (s, Φ s y)) (fderiv ℝ w (t, Φ t y) ((1 : ℝ), -b₀ y)) t
      exact hw_diff.hasFDerivAt.comp_hasDerivAt t hγd
    rw [hvd_t.deriv]
    -- Split fderiv w (1, -b₀ y) = ∂_t f - ∂_t u - ⟨∇_x f - ∇_x u, b₀ y⟩
    have hfw_split : fderiv ℝ w (t, Φ t y) ((1 : ℝ), -b₀ y) =
        (deriv (fun s => f (s, Φ t y)) t - deriv (fun s => u (s, Φ t y)) t) -
          inner ℝ (gradient (fun z => f (t, z)) (Φ t y) - gradient (fun z => u (t, z)) (Φ t y)) (b₀ y) := by
      have h1 : fderiv ℝ w (t, Φ t y) = fderiv ℝ f (t, Φ t y) - fderiv ℝ u (t, Φ t y) :=
        (hf_diff.hasFDerivAt.sub hu_diff.hasFDerivAt).fderiv
      rw [h1, sub_apply]
      have hv_sp : ((1 : ℝ), -b₀ y) = ((1 : ℝ), (0 : E)) - ((0 : ℝ), b₀ y) := by ext <;> simp
      rw [hv_sp, map_sub, map_sub]
      have hdtf := (hasDerivAt_fst_of_differentiableAt hf_diff).deriv
      have hdtu := (hasDerivAt_fst_of_differentiableAt hu_diff).deriv
      have hdfx : fderiv ℝ f (t, Φ t y) ((0 : ℝ), b₀ y) =
          inner ℝ (gradient (fun z => f (t, z)) (Φ t y)) (b₀ y) := by
        have hfd := (hasFDerivAt_snd_of_differentiableAt hf_diff).fderiv
        have hg : HasGradientAt (fun z => f (t, z)) (gradient (fun z => f (t, z)) (Φ t y)) (Φ t y) :=
          (hasFDerivAt_snd_of_differentiableAt hf_diff).differentiableAt.hasGradientAt
        rw [hasGradientAt_iff_hasFDerivAt] at hg
        have heq := hg.fderiv
        rw [hfd] at heq
        have hval := congr_arg (fun L : E →L[ℝ] ℝ => L (b₀ y)) heq
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          InnerProductSpace.toDual_apply_apply] at hval
        exact hval
      have hdux : fderiv ℝ u (t, Φ t y) ((0 : ℝ), b₀ y) =
          inner ℝ (gradient (fun z => u (t, z)) (Φ t y)) (b₀ y) := by
        have hfd := (hasFDerivAt_snd_of_differentiableAt hu_diff).fderiv
        have hg : HasGradientAt (fun z => u (t, z)) (gradient (fun z => u (t, z)) (Φ t y)) (Φ t y) :=
          (hasFDerivAt_snd_of_differentiableAt hu_diff).differentiableAt.hasGradientAt
        rw [hasGradientAt_iff_hasFDerivAt] at hg
        have heq := hg.fderiv
        rw [hfd] at heq
        have hval := congr_arg (fun L : E →L[ℝ] ℝ => L (b₀ y)) heq
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          InnerProductSpace.toDual_apply_apply] at hval
        exact hval
      rw [hdtf, hdtu, hdfx, hdux, inner_sub_left]
      ring
    rw [hfw_split]
    -- Substitute PDEs and b₀ y = ∇H(∇_x u(t, Φ t y))
    have hdtf_H : deriv (fun s => f (s, Φ t y)) t = H (gradient (fun z => f (t, z)) (Φ t y)) :=
      sub_eq_zero.mp hf_eq
    have hdtu_H : deriv (fun s => u (s, Φ t y)) t = H (gradient (fun z => u (t, z)) (Φ t y)) :=
      sub_eq_zero.mp (hu_pde t ht_T (Φ t y))
    have hb₀_eq : b₀ y = gradient H (gradient (fun z => u (t, z)) (Φ t y)) := by
      dsimp [b₀]; rw [hgrad_u_char y t ht_T1]
    rw [hdtf_H, hdtu_H, hb₀_eq, real_inner_comm]
    -- Check both gradients lie in closedBall 0 R
    have hpf_ball : gradient (fun z => f (t, z)) (Φ t y) ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_gradient_eq_norm_fderiv]
      have hfl : LipschitzWith L (fun z : E => f (t, z)) :=
        LipschitzWith.of_dist_le_mul (fun x₁ x₂ => by
          have hl := hf_lip.dist_le_mul (x := (t, x₁)) (y := (t, x₂)) ⟨ht.1.le, mem_univ _⟩ ⟨ht.1.le, mem_univ _⟩
          simpa [Prod.dist_eq] using hl)
      have hnf : ‖fderiv ℝ (fun z => f (t, z)) (Φ t y)‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ hfl
      exact hnf.trans (by dsimp [R]; linarith [le_max_right M₁ (L : ℝ), le_max_right G₁ (max M₁ (L : ℝ))])
    have hpu_ball : gradient (fun z => u (t, z)) (Φ t y) ∈ Metric.closedBall (0 : E) R := by
      rw [hgrad_u_char y t ht_T1]; exact hb₀_ball y
    have hrem := hH_rem _ hpu_ball _ hpf_ball
    -- Relate ‖∇_x f - ∇_x u‖ = ‖fderiv_x w(t, Φ t y)‖ ≤ 2 ‖fderiv_y (v t) y‖
    have hwx_fd : HasFDerivAt (fun z => w (t, z))
        ((fderiv ℝ w (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Φ t y) :=
      hasFDerivAt_snd_of_differentiableAt hw_diff
    have hv_y_fd : HasFDerivAt (v t)
        (((fderiv ℝ w (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (fderiv ℝ (Φ t) y)) y :=
      hwx_fd.comp y (((hΦ_c2 t).differentiable (by decide)) y).hasFDerivAt
    -- Since D(Φ t)(y) is injective on finite-dim E, it is surjective; and ‖D(Φ t)(y) z‖ ≥ (1/2) ‖z‖
    have hDΦ_surj : Function.Surjective (fderiv ℝ (Φ t) y) := by
      have hinj : Function.Injective (fderiv ℝ (Φ t) y) := fun z₁ z₂ heq => by
        have hsub : fderiv ℝ (Φ t) y (z₁ - z₂) = 0 := by rw [map_sub, heq, sub_self]
        have hco := hΦ_coerc t ht_T1 y (z₁ - z₂)
        rw [hsub, norm_zero] at hco
        exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z₁ - z₂)]))
      exact LinearMap.surjective_of_injective (f := (fderiv ℝ (Φ t) y).toLinearMap) hinj
    have hwx_le_vy : ‖fderiv ℝ (fun z => w (t, z)) (Φ t y)‖ ≤ 2 * ‖fderiv ℝ (v t) y‖ := by
      rw [hwx_fd.fderiv, hv_y_fd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
      rcases hDΦ_surj z with ⟨ζ, hζ⟩
      rw [← hζ]
      have h1 := ContinuousLinearMap.le_opNorm
        (((fderiv ℝ w (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (fderiv ℝ (Φ t) y)) ζ
      have hco := hΦ_coerc t ht_T1 y ζ
      simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
      have hmul := mul_le_mul_of_nonneg_left hco
        (norm_nonneg (((fderiv ℝ w (t, Φ t y)).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (fderiv ℝ (Φ t) y)))
      linarith only [h1, hmul]
    have hgrad_diff_eq : ‖gradient (fun z => f (t, z)) (Φ t y) - gradient (fun z => u (t, z)) (Φ t y)‖ =
        ‖fderiv ℝ (fun z => w (t, z)) (Φ t y)‖ := by
      have h1 : gradient (fun z => f (t, z)) (Φ t y) - gradient (fun z => u (t, z)) (Φ t y) =
          gradient (fun z => w (t, z)) (Φ t y) := by
        have hfd_w : fderiv ℝ (fun z => w (t, z)) (Φ t y) =
            fderiv ℝ (fun z => f (t, z)) (Φ t y) - fderiv ℝ (fun z => u (t, z)) (Φ t y) := by
          have hsub := ((hasFDerivAt_snd_of_differentiableAt hf_diff).sub
            (hasFDerivAt_snd_of_differentiableAt hu_diff)).fderiv
          rw [(hasFDerivAt_snd_of_differentiableAt hf_diff).fderiv,
            (hasFDerivAt_snd_of_differentiableAt hu_diff).fderiv]
          exact hsub
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z => f (t, z)) (Φ t y)) -
            (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z => u (t, z)) (Φ t y)) =
            (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z => w (t, z)) (Φ t y))
        rw [hfd_w, map_sub]
      rw [h1, norm_gradient_eq_norm_fderiv]
    -- Semiconvexity interpolation on v t
    have hv_grad_sq : ‖fderiv ℝ (v t) y‖ ^ 2 ≤ 8 * C₂ * Sstar := by
      rw [hv_y_fd.fderiv]
      exact semiconvex_grad_sq_le hC₂_pos hSstar_nn (hv_le_Sstar t ht_t0) (hv_sc t ht_T1) hv_y_fd
    rw [hgrad_diff_eq] at hrem
    have hsq_wx : ‖fderiv ℝ (fun z => w (t, z)) (Φ t y)‖ ^ 2 ≤ 4 * ‖fderiv ℝ (v t) y‖ ^ 2 := by
      have hsq : ‖fderiv ℝ (fun z => w (t, z)) (Φ t y)‖ ^ 2 ≤ (2 * ‖fderiv ℝ (v t) y‖) ^ 2 := by
        simpa [sq] using mul_self_le_mul_self (norm_nonneg _) hwx_le_vy
      linarith [show (2 * ‖fderiv ℝ (v t) y‖) ^ 2 = 4 * ‖fderiv ℝ (v t) y‖ ^ 2 by ring]
    have hwx_bd : ‖fderiv ℝ (fun z => w (t, z)) (Φ t y)‖ ^ 2 ≤ 32 * C₂ * Sstar := by
      linarith only [hsq_wx, hv_grad_sq]
    have hmul := mul_le_mul_of_nonneg_left hwx_bd (by positivity : 0 ≤ K₁ / 2)
    exact hrem.trans (hmul.trans_eq (by ring))
  -- For a.e. y, integrate from 0 to t ∈ [0, t₀] using AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hv_ae_half : ∀ᵐ y : E ∂volume, ∀ t ∈ Set.Icc (0 : ℝ) t₀, |v t y| ≤ (1 / 2 : ℝ) * Sstar := by
    filter_upwards [hFub] with y hy
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, hv0 y, abs_zero]; positivity
    · have hlip_y : LipschitzOnWith ⟨L_t, hLt_nn⟩ (fun s => v s y) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        refine LipschitzOnWith.of_dist_le_mul (fun s₁ hs₁ s₂ hs₂ => ?_)
        rw [Real.dist_eq, Real.dist_eq]
        exact hv_lip_t y s₁ ⟨hs₁.1, hs₁.2.trans (ht.2.trans ht₀_le_T1)⟩
          s₂ ⟨hs₂.1, hs₂.2.trans (ht.2.trans ht₀_le_T1)⟩
      have hac : AbsolutelyContinuousOnInterval (fun s => v s y) 0 t :=
        hlip_y.absolutelyContinuousOnInterval
      have hftc := hac.integral_deriv_eq_sub
      rw [hv0 y, sub_zero] at hftc
      rw [← hftc]
      have hle1 : |∫ s in (0 : ℝ)..t, deriv (fun r => v r y) s| ≤
          ∫ s in (0 : ℝ)..t, ‖deriv (fun r => v r y) s‖ := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun s => deriv (fun r => v r y) s) (μ := volume) ht.1
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
          ‖deriv (fun r => v r y) s‖ ≤ 16 * K₁ * C₂ * Sstar := by
        have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) t₀ := Set.Ioo_subset_Ioo_right ht.2
        have hIoo := ae_restrict_of_ae_restrict_of_subset hsub hy
        have heq_m : volume.restrict (Set.Icc (0 : ℝ) t) = volume.restrict (Set.Ioo (0 : ℝ) t) :=
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
        rw [heq_m]
        filter_upwards [hIoo, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
        simpa [Real.norm_eq_abs] using hv_deriv_bound y s (hsub hsIoo) hs.1 hs.2
      have hle2 : ∫ s in (0 : ℝ)..t, ‖deriv (fun r => v r y) s‖ ≤
          ∫ s in (0 : ℝ)..t, (16 * K₁ * C₂ * Sstar) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1
          hac.intervalIntegrable_deriv.norm (intervalIntegrable_const) hae_sub
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle2
      have hle3 : t * (16 * K₁ * C₂ * Sstar) ≤ (1 / 2 : ℝ) * Sstar := by
        have h1 : t * (16 * K₁ * C₂) ≤ t₀ * (16 * K₁ * C₂) :=
          mul_le_mul_of_nonneg_right ht.2 (by positivity)
        have h2 := h1.trans ht₀_small
        have h3 : t * (16 * K₁ * C₂ * Sstar) = (t * (16 * K₁ * C₂)) * Sstar := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right h2 hSstar_nn
      exact hle1.trans (hle2.trans hle3)
  -- Extend from a.e. y to ALL y : E by continuity of y ↦ v t y
  have hv_all_half : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ y : E, |v t y| ≤ (1 / 2 : ℝ) * Sstar := by
    intro t ht y
    by_contra hgt
    push Not at hgt
    have hv_cont : Continuous (fun z : E => |v t z|) := by
      have hf_c : Continuous (fun z : E => f (t, Φ t z)) := by
        have hfc : ContinuousOn f (Set.Ici (0 : ℝ) ×ˢ Set.univ) := hf_lip.continuousOn
        have hmap : Continuous (fun z : E => (t, Φ t z)) :=
          continuous_const.prodMk (hΦ_c2 t).continuous
        exact hfc.comp_continuous hmap (fun z => ⟨ht.1, mem_univ _⟩)
      have hu_c : Continuous (fun z : E => u (t, Φ t z)) :=
        hu_c2.continuous.comp (continuous_const.prodMk (hΦ_c2 t).continuous)
      exact (hf_c.sub hu_c).abs
    let O : Set E := {z : E | (1 / 2 : ℝ) * Sstar < |v t z|}
    have hO_open : IsOpen O := isOpen_lt continuous_const hv_cont
    have hO_pos : 0 < volume O := hO_open.measure_pos volume ⟨y, hgt⟩
    have hO_null : volume O = 0 := by
      have hsub : O ⊆ {z : E | ¬ (∀ s ∈ Set.Icc (0 : ℝ) t₀, |v s z| ≤ (1 / 2 : ℝ) * Sstar)} := by
        intro z hz hall
        exact not_lt.mpr (hall t ht) hz
      exact measure_mono_null hsub (ae_iff.mp hv_ae_half)
    exact hO_pos.ne' hO_null
  -- Contraction: S* ≤ (1/2) S* implies S* = 0!
  have hSstar_le : Sstar ≤ (1 / 2 : ℝ) * Sstar := by
    refine csSup_le hSset_ne ?_
    rintro r ⟨t, ht, y, rfl⟩
    exact hv_all_half t ht y
  have hSstar_zero : Sstar = 0 := by linarith only [hSstar_le, hSstar_nn]
  -- Conclude f(t, x) = u(t, x) on [0, t₀] × E by surjectivity of Φ t!
  refine ⟨t₀, ht₀_pos, ht₀_le_T, fun t ht x => ?_⟩
  rcases hΦ_surj t ⟨ht.1, ht.2.trans ht₀_le_T1⟩ x with ⟨y, rfl⟩
  have hv_le0 : |v t y| ≤ 0 := hSstar_zero ▸ hv_le_Sstar t ht y
  have hv_eq0 : v t y = 0 := abs_eq_zero.mp (le_antisymm hv_le0 (abs_nonneg _))
  exact sub_eq_zero.mp hv_eq0

end OMA.P_mo_433319

theorem OMA.solution : type_of% @OMA.S_mo_433319.main :=
  OMA.P_mo_433319.main_proof
