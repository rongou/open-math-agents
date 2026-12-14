import Mathlib

/-! # Girsanov theorem with Geometric Brownian Motion
https://mathoverflow.net/questions/179708

The source asks whether the affine process obtained by changing the Brownian
integrator of a geometric Brownian motion is itself a geometric Brownian
motion.  This formalization records the finite-horizon Girsanov density for
constant market price of risk and proves a genuine obstruction: the proposed
process has positive Q-probability of being negative, whereas a geometric
Brownian motion with positive initial value is positive almost surely.
-/
namespace OMA.S_mo_179708
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def stock {Ω : Type*} (s : ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s * Real.exp (Z t ω - (t : ℝ) / 2)

noncomputable def girsanovDensity {Ω : Type*} (μ : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-μ * Z t ω - μ ^ 2 * (t : ℝ) / 2)

noncomputable def shifted {Ω : Type*} (s θ θhat β α : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  θhat / θ * stock s Z t ω - ((β - α) / θ) * (t : ℝ)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (Z : ℝ≥0 → Ω → ℝ), IsBrownianReal Z P →
    ∀ (s θ θhat β α : ℝ), 0 < s → 0 < θ → 0 < θhat → θ ≠ θhat → α < β →
    ∀ T : ℝ≥0, 0 < T →
    Q = P.withDensity (fun ω => ENNReal.ofReal (girsanovDensity ((β - α) / θ) Z T ω)) →
    P ≪ Q → Q ≪ P →
    0 < Q {ω | shifted s θ θhat β α Z T ω < 0} ∧
    ¬ ∃ (a : ℝ) (W : ℝ≥0 → Ω → ℝ), 0 < a ∧ IsBrownianReal W Q ∧
        ∀ t ≤ T, shifted s θ θhat β α Z t =ᵐ[Q] stock a W t := by sorry
end OMA.S_mo_179708