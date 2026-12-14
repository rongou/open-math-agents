import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Bishop-Gromov inequality strengthened for anisotropic metrics?

Source: https://mathoverflow.net/questions/325910
Credit: @yhay81

The question asks whether the Bishop-Gromov volume upper bound for a ball of radius `r`
under a uniform lower bound `Ric ≥ (n - 1) K` (`K < 0`) can be strictly strengthened when
the Ricci curvature is strongly anisotropic (close to `(n - 1) K` only along a few
directions and strictly larger along most directions).

We formalize the anisotropic Bishop-Gromov comparison framework:
1. **Strict monotonicity of the hyperbolic model volume density:** For `K ≤ 0` and `t > 0`,
   the radial volume density `sn_K(t) = sinh(√(-K) t) / √(-K)` (with `sn_0(t) = t`) is
   strictly decreasing in `K`. Consequently, for `n ≥ 2` and `r > 0`, the directional
   radial integral `dirVol n K r = ∫ t in 0..r, (sn_K(t)) ^ (n - 1)` is strictly
   decreasing in `K ≤ 0`.
2. **Strict anisotropic improvement over the isotropic Bishop-Gromov bound:** Over any
   finite measure space `(S, μ)` of unit directions with an integrable directional bound
   `K : S → ℝ` satisfying `K_min ≤ K u ≤ 0` everywhere and `K_min < K u` on a set of
   positive measure, the integrated directional upper bound `∫ u, dirVol n (K u) r ∂μ` is
   strictly smaller than the isotropic Bishop-Gromov bound
   `(μ Set.univ).toReal * dirVol n K_min r`.
3. **Product-manifold anisotropic ball bound:** In a Riemannian product of two metric
   measure spaces `(X₁, μ₁)` and `(X₂, μ₂)` with Euclidean product distance
   `√(d₁² + d₂²)`, the product ball of radius `r` is contained in the product of the
   factor balls `B₁(p₁, r) × B₂(p₂, r)`, giving
   `(μ₁.prod μ₂) (B_prod((p₁, p₂), r)) ≤ μ₁ (B₁(p₁, r)) * μ₂ (B₂(p₂, r))`.
-/

namespace OMA.S_mo_325910

open MeasureTheory

/-- The radial Jacobi-field volume density `sn_K(t)` in the constant-curvature model
space of curvature `K ≤ 0`: `t` for `K = 0` and `sinh(√(-K) * t) / √(-K)` for `K < 0`. -/
noncomputable def modelDensity (K t : ℝ) : ℝ :=
  if K = 0 then t else Real.sinh (Real.sqrt (-K) * t) / Real.sqrt (-K)

/-- The directional radial volume integral `∫ t in 0..r, (sn_K(t)) ^ (n - 1)` along a
single unit direction with radial Ricci lower bound `(n - 1) K`. -/
noncomputable def dirVol (n : ℕ) (K r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (modelDensity K t) ^ (n - 1)

theorem main :
    (∀ (K₁ K₂ t : ℝ), K₁ < K₂ → K₂ ≤ 0 → 0 < t →
      modelDensity K₂ t < modelDensity K₁ t) ∧
    (∀ (n : ℕ) (K₁ K₂ r : ℝ), 2 ≤ n → K₁ < K₂ → K₂ ≤ 0 → 0 < r →
      dirVol n K₂ r < dirVol n K₁ r) ∧
    (∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
      (n : ℕ) (K_min r : ℝ) (K : S → ℝ),
      2 ≤ n → 0 < r →
      (∀ u : S, K_min ≤ K u ∧ K u ≤ 0) →
      Integrable (fun u => dirVol n (K u) r) μ →
      0 < μ {u : S | K_min < K u} →
      ∫ u, dirVol n (K u) r ∂μ < (μ Set.univ).toReal * dirVol n K_min r) ∧
    (∀ (X₁ X₂ : Type) [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
      [MeasurableSpace X₁] [MeasurableSpace X₂]
      (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
      (p₁ : X₁) (p₂ : X₂) (r : ℝ),
      {x : X₁ × X₂ | Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r} ⊆
        Metric.ball p₁ r ×ˢ Metric.ball p₂ r ∧
      (μ₁.prod μ₂) {x : X₁ × X₂ | Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r} ≤
        μ₁ (Metric.ball p₁ r) * μ₂ (Metric.ball p₂ r)) := by
  sorry

end OMA.S_mo_325910
