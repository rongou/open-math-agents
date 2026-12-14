import Mathlib

/-!
# Integer-power semiclassical expansions of Schrödinger eigenvalues

Matthias Ludewig, MathOverflow question 84465.
https://mathoverflow.net/questions/84465

For smooth confining potentials on finite-dimensional real Euclidean spaces, ask
whether every holomorphic eigenvalue branch has an integer-power expansion at
zero. The Laplacian is taken with the sign making the kinetic term nonnegative.
The parameter is the coefficient of the Laplacian itself. Confinement is the
usual sufficient condition for a discrete spectrum in this setting.
-/

namespace OMA.S_mo_84465

open MeasureTheory
open scoped Laplacian

def IsEigenvalue {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)
    (V : E → ℝ) (h e : ℝ) : Prop :=
  ∃ u : E → ℝ, u ≠ 0 ∧ ContDiff ℝ 2 u ∧
    Integrable (fun x => u x ^ 2) μ ∧
    Integrable (fun x => (V x * u x) ^ 2) μ ∧
    ∀ x, -h * (Δ u) x + V x * u x = e * u x

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
      (V : E → ℝ) (U : Set ℂ) (branch : ℂ → ℂ),
      ContDiff ℝ ⊤ V →
      (∀ R : ℝ, ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → R ≤ V x) →
      IsOpen U → (0 : ℂ) ∉ U → (∀ h : ℝ, 0 < h → (h : ℂ) ∈ U) →
      DifferentiableOn ℂ branch U →
      (∀ h : ℝ, 0 < h → ∃ e : ℝ, branch h = (e : ℂ) ∧ IsEigenvalue μ V h e) →
      ∃ a : ℕ → ℝ, ∀ N : ℕ, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ →
          |(branch h).re - ∑ j ∈ Finset.range (N + 1), a j * h ^ j| ≤ C * h ^ (N + 1) := by
  sorry

end OMA.S_mo_84465
