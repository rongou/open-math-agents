import Mathlib

/-!
MathOverflow 194231. A directional moment series for the angular-frequency
transform. The given square integrability is used as stated in the question.
The inner series converges for every frequency. Only the outer limit is in
L². Mathlib uses cycles per unit, so we evaluate the series at w = 2π ξ.
No sign assumption is made on either exponent beyond the posted range.
-/
open MeasureTheory FourierTransform Filter Topology
noncomputable section
namespace OMA.S_mo_194231

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev H := Lp ℂ 2 (volume : Measure Plane)

def window (t y : ℝ) : ℂ :=
  if y = 0 then t else (Complex.exp (Complex.I * t * y) - 1) / (Complex.I * y)

def signal (a b t : ℝ) (x : Plane) : ℂ :=
  (|x 0 * x 1| ^ (-a / 2) : ℝ) *
    ∫ u : ℝ, window t (x 0 + u) * window t (x 1 - u) * (|u| ^ (-b) : ℝ)

/-- Each term is a homogeneous polynomial in angular frequency of degree k. -/
def moment (a b t : ℝ) (n : ℕ) (w : Plane) (k : ℕ) : ℂ :=
  ∫ x in Metric.closedBall (0 : Plane) (n : ℝ),
    ((-((inner ℝ x w : ℝ) : ℂ) * Complex.I) ^ k / k.factorial) * signal a b t x

/-- The squared error is exactly the spatial energy outside the ball. -/
theorem main :
    ∀ (a b t : ℝ), (-1/2 < a ∧ a < 1) → (-1/2 < b ∧ b < 1) →
    1/2 < a + b → ∀ (hf : MemLp (signal a b t) 2 volume),
    (∀ n w, Summable (moment a b t n w)) ∧
    ∃ P : ℕ → H, (∀ n, ∀ᵐ ξ : Plane, P n ξ =
      ∑' k, moment a b t n ((2 * Real.pi) • ξ) k) ∧
    (∀ n, ‖P n - 𝓕 (hf.toLp (signal a b t))‖ ^ 2 =
      ∫ x in (Metric.closedBall (0 : Plane) (n : ℝ))ᶜ, ‖signal a b t x‖ ^ 2) ∧
    Tendsto P atTop (𝓝 (𝓕 (hf.toLp (signal a b t)))) := by sorry

end OMA.S_mo_194231
