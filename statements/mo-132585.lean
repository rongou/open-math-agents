import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local classical solutions for a continuous reaction term

JCM's local existence question for a scalar reaction–diffusion equation on ℝ.
Source: https://mathoverflow.net/questions/132585/existence-of-solutions-to-a-reaction-diffusion-problem
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_mo_132585

/-- Local Hölder continuity with exponent `α`. The neighborhood and constant can vary
with the center. -/
def LocallyHolder (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ a : ℝ, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r, |f x - f y| ≤ C * |x - y| ^ α

/-- A bounded continuous solution on ℝ × [0,T] whose three indicated partial derivatives
exist and are continuous on ℝ × (0,T]. The time derivative at T is relative to [0,T]. -/
def ClassicalSolution (u₀ f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  let strip := (Set.univ : Set ℝ) ×ˢ Set.Icc 0 T
  let positiveStrip := (Set.univ : Set ℝ) ×ˢ Set.Ioc 0 T
  ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) strip ∧
  (∃ B : ℝ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ B) ∧
  (∀ x : ℝ, u x 0 = u₀ x) ∧
  ∃ uₜ uₓ uₓₓ : ℝ → ℝ → ℝ,
    ContinuousOn (fun z : ℝ × ℝ => uₜ z.1 z.2) positiveStrip ∧
    ContinuousOn (fun z : ℝ × ℝ => uₓ z.1 z.2) positiveStrip ∧
    ContinuousOn (fun z : ℝ × ℝ => uₓₓ z.1 z.2) positiveStrip ∧
    ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (u x) (uₜ x t) (Set.Icc 0 T) t ∧
      HasDerivAt (fun y => u y t) (uₓ x t) x ∧
      HasDerivAt (fun y => uₓ y t) (uₓₓ x t) x ∧
      uₜ x t - uₓₓ x t = f (u x t)

/-- The local existence assertion for the data in the source question. -/
theorem main : ∀ u₀ f : ℝ → ℝ,
    Continuous u₀ → (∃ B : ℝ, ∀ x : ℝ, |u₀ x| ≤ B) →
    Continuous f → (∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) →
    (∀ α : ℝ, 0 < α → ¬ LocallyHolder f α) →
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → ℝ → ℝ, ClassicalSolution u₀ f T u := by
  sorry

end OMA.S_mo_132585
