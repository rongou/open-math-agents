import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Complex.Exponential

namespace OMA.S_mo_335432

/-!
MO 335432: Multivalued holomorphic function on Riemann surfaces with monodromy in A <= PSL(2, R).

Question: Let M be an open Riemann surface and f : M -> H a multivalued holomorphic
function with monodromy in the affine subgroup
  A = { (x, y) ↦ (a^2 x + b, a^2 y) : a > 0, b ∈ R } ≤ PSL(2, R).
The answer (for a finite-area punctured Riemann surface) rules out such a map via
the vertical flow Φ_t(x, y) = (x, e^t y) of the unit hyperbolic vector field y ∂/∂y:
  (1) Φ_t commutes with every affine monodromy map g_{a,b} ∈ A, so it descends to M;
  (2) Φ_t contracts the hyperbolic area density y^{-2} dx dy by the factor e^{-t} < 1
      for t > 0: (e^t y)^{-2} * e^t = e^{-t} y^{-2};
  (3) On any measure space (X, μ) of finite positive total measure 0 < μ(X) < ∞,
      even after removing a measure-zero subset E, there is no surjective map
      φ : X \ E → X \ E whose image satisfies μ(φ(X \ E)) = ENNReal.ofReal (e^{-t}) * μ(X \ E)
      for any t > 0.

Credit: @yhay81
-/

/-- Vertical flow `Φ_t(x, y) = (x, e^t * y)` of the vector field `y ∂/∂y` on `ℝ × ℝ`. -/
noncomputable def verticalFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, Real.exp t * p.2)

/-- Affine monodromy action `g_{a, b}(x, y) = (a^2 * x + b, a^2 * y)` of `A ≤ PSL(2, ℝ)` on `ℍ`. -/
def affineMonodromy (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a ^ 2 * p.1 + b, a ^ 2 * p.2)

/-- Hyperbolic area density `y^{-2}` on the upper half-plane `ℍ`. -/
noncomputable def hypAreaDensity (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (-2 : ℤ)

/-- Equivariance, hyperbolic area-density contraction, and finite-measure obstruction
for the vertical flow on `ℍ` under affine monodromy `A ≤ PSL(2, ℝ)`. -/
theorem main :
    (∀ (t a b : ℝ) (p : ℝ × ℝ),
      affineMonodromy a b (verticalFlow t p) = verticalFlow t (affineMonodromy a b p)) ∧
    (∀ (t : ℝ) (p : ℝ × ℝ), 0 < p.2 →
      hypAreaDensity (verticalFlow t p) * Real.exp t = Real.exp (-t) * hypAreaDensity p) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (E : Set X) (t : ℝ),
      0 < μ Set.univ →
      μ Set.univ < ⊤ →
      μ E = 0 →
      0 < t →
      ¬ ∃ (φ : X → X),
        φ '' Eᶜ = Eᶜ ∧
        μ (φ '' Eᶜ) = ENNReal.ofReal (Real.exp (-t)) * μ Eᶜ) := by
  sorry

end OMA.S_mo_335432
