import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_314443

/-- The decreasing rearrangement `f*(t) = inf {s ≥ 0 | μ {x | |f x| > s} ≤ t}` in `[0, ∞]`. -/
noncomputable def decreasingRearrangement {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | μ {x | s < ENNReal.ofReal |f x|} ≤ t}

/-- The Lorentz quasinorm `‖f‖_{L^{p,q}(μ)}` for `p ∈ (0, ∞)` and `q ∈ (0, ∞]`. -/
noncomputable def lorentzNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (q : ℝ≥0∞) (f : α → ℝ) : ℝ≥0∞ :=
  if q = ⊤ then
    ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal (t.1 ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t.1)
  else
    (∫⁻ t in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t)) ^ q.toReal *
        ENNReal.ofReal t⁻¹ ∂volume) ^ q.toReal⁻¹

/-- The sharp exponent-dependent constant `C(p₁, p₂) = (1 + p₁ / p₂)^(1/p₁) * (1 + p₂ / p₁)^(1/p₂)`
in Hölder's inequality for Lorentz spaces. -/
noncomputable def lorentzHolderConst (p₁ p₂ : ℝ) : ℝ :=
  (1 + p₁ / p₂) ^ p₁⁻¹ * (1 + p₂ / p₁) ^ p₂⁻¹

/-- Optimal constant and large-`p₂` asymptotics for Hölder's inequality in Lorentz spaces
(MO 314443):
1. For every measure space `(α, μ)`, every `p, p₁, p₂ ∈ (0, ∞)` with `1/p = 1/p₁ + 1/p₂`, and
   every `q, q₁, q₂ ∈ (0, ∞]` with `1/q = 1/q₁ + 1/q₂`,
   `‖f * g‖_{L^{p,q}(μ)} ≤ C(p₁, p₂) * ‖f‖_{L^{p₁,q₁}(μ)} * ‖g‖_{L^{p₂,q₂}(μ)}`.
2. This constant `C(p₁, p₂)` is sharp for `q₁ = q₂ = q = ∞` on `(ℝ, volume)`: there exist
   functions `f, g : ℝ → ℝ` with finite nonzero Lorentz norms achieving equality.
3. For every fixed `p₁ > 0`, `C(p₁, p₂) → 1` as `p₂ → ∞`. -/
theorem main :
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
      (p p₁ p₂ : ℝ) (_hp : 0 < p) (_hp1 : 0 < p₁) (_hp2 : 0 < p₂)
      (_hpeq : p⁻¹ = p₁⁻¹ + p₂⁻¹)
      (q q₁ q₂ : ℝ≥0∞) (_hq : 0 < q) (_hq1 : 0 < q₁) (_hq2 : 0 < q₂)
      (_hqeq : q⁻¹ = q₁⁻¹ + q₂⁻¹)
      (f g : α → ℝ),
      lorentzNorm μ p q (fun x => f x * g x) ≤
        ENNReal.ofReal (lorentzHolderConst p₁ p₂) *
          lorentzNorm μ p₁ q₁ f * lorentzNorm μ p₂ q₂ g) ∧
    (∀ (p p₁ p₂ : ℝ), 0 < p → 0 < p₁ → 0 < p₂ → p⁻¹ = p₁⁻¹ + p₂⁻¹ →
      ∃ f g : ℝ → ℝ,
        lorentzNorm volume p₁ ⊤ f = 1 ∧
        lorentzNorm volume p₂ ⊤ g = 1 ∧
        lorentzNorm volume p ⊤ (fun x => f x * g x) =
          ENNReal.ofReal (lorentzHolderConst p₁ p₂)) ∧
    (∀ p₁ : ℝ, 0 < p₁ →
      Filter.Tendsto (fun p₂ : ℝ => lorentzHolderConst p₁ p₂) Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_314443
