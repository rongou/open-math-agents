import Mathlib

/-!
# A uniform quartic estimate under a sextic phase perturbation

Source: https://mathoverflow.net/questions/64693

For a fixed smooth amplitude supported in a disk in the plane, compare the
oscillatory integrals for a quadratic-plus-quartic phase and its sextic
perturbation of size `ε²`. The decay question is stated as a uniform absolute
bound on the difference of the fourth powers, with the constant independent
of `ε` and the spacetime point.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_64693

open MeasureTheory
open scoped InnerProductSpace

/-- The spatial plane with its Euclidean norm and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The oscillatory integral for the real phase `φ` and the amplitude `f`. -/
noncomputable def oscillatoryIntegral (φ : Plane → ℝ) (f : Plane → ℂ)
    (x : Plane) (t : ℝ) : ℂ :=
  ∫ y, Complex.exp (-(↑(⟪x, y⟫_ℝ + t * φ y) : ℂ) * Complex.I) * f y

/-- The two phases differ by `ε² |y|⁶`. -/
noncomputable def phase (ε : ℝ) (y : Plane) : ℝ :=
  ‖y‖ ^ 2 / 2 + ε / 8 * ‖y‖ ^ 4

/-- The difference of fourth powers is uniformly of order `ε² (|x|²+t²)⁻²`. -/
theorem main :
    ∀ (R₁ : ℝ) (f : Plane → ℂ), 0 < R₁ → ContDiff ℝ ⊤ f →
      tsupport f ⊆ Metric.closedBall 0 R₁ →
      ∃ R₀ > (0 : ℝ), ∀ R₂ ≥ R₀,
        ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
          ∀ (x : Plane) (t : ℝ), R₂ ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 →
            |‖oscillatoryIntegral (phase ε) f x t‖ ^ 4 -
              ‖oscillatoryIntegral (fun y => phase ε y + ε ^ 2 * ‖y‖ ^ 6) f x t‖ ^ 4| ≤
              C * ε ^ 2 / (‖x‖ ^ 2 + t ^ 2) ^ 2 := by
  sorry

end OMA.S_mo_64693
