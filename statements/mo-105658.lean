import Mathlib

/-!
# Generalization of the non-existence of a monostatic planar body

Source: https://mathoverflow.net/questions/105658
Credit: @Jingbei-Bai

This states the source's conjecture about the dependence on angle of the potential
minimized over translations. The profile is required to give an attained
translation minimum at each angle, as in the source.

We use the density characterization of log-concave locally finite Borel measures
on their affine support (Borell, *Convex measures on locally convex spaces*,
Ark. Mat. 12 (1974), 239–252, https://doi.org/10.1007/BF02384761). In the plane the support may span the plane, a
line, or a point.
-/

namespace OMA.S_mo_105658

open MeasureTheory Set
open scoped ENNReal NNReal

abbrev Plane := ℝ × ℝ

def LogConcaveDensity {E : Type*} [Add E] [SMul ℝ E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∀ (x y : E) (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a • x + b • y)

def LogConcaveMeasure (μ : Measure Plane) : Prop :=
  (∃ f : Plane → ℝ, Measurable f ∧ LogConcaveDensity f ∧
    μ = volume.withDensity (ENNReal.ofReal ∘ f)) ∨
  (∃ p v : Plane, v ≠ 0 ∧ ∃ f : ℝ → ℝ, Measurable f ∧ LogConcaveDensity f ∧
    μ = Measure.map (fun t : ℝ => p + t • v) (volume.withDensity (ENNReal.ofReal ∘ f))) ∨
  (∃ p : Plane, ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • Measure.dirac p)

noncomputable def rotate (θ : ℝ) (z : Plane) : Plane :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

noncomputable def potential (K : Set Plane) (μ : Measure Plane) (t : Plane) (θ : ℝ) : ℝ :=
  -μ.real ((fun z => t + rotate θ z) '' K)

theorem main :
    ∀ (K : Set Plane), Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∀ (μ : Measure Plane), IsFiniteMeasureOnCompacts μ → LogConcaveMeasure μ →
        ∀ (u : ℝ → ℝ),
          (∀ θ, IsLeast (range (fun t : Plane => potential K μ t θ)) (u θ)) →
          ∀ (θ₁ θ₂ : ℝ), θ₁ ≤ θ₂ → θ₂ ≤ θ₁ + 2 * Real.pi →
            MonotoneOn u (Icc θ₁ θ₂) → AntitoneOn u (Icc θ₂ (θ₁ + 2 * Real.pi)) →
              ∀ x y : ℝ, u x = u y := by
  sorry

end OMA.S_mo_105658
