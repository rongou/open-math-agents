import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bi-Lipschitz distance comparison for Riemannian metrics on a convex Euclidean ball

Source: https://mathoverflow.net/questions/466297
Credit: @yhay81

The question asks how close a coordinate chart `φ : B_{d_g}(x, r) → ℝ^n` (such as
Riemann normal coordinates) is to an isometry, comparing the induced Riemannian
curve-length distance `d_g(y, z)` with the Euclidean distance `d_e(y, z) = ‖y - z‖`.

On a convex Euclidean ball `B = {v ∈ E | ‖v‖ < r}` where the metric tensor satisfies
`a² ‖v‖² ≤ g(x, v) ≤ b² ‖v‖²` (`0 < a ≤ b`; in Riemann normal coordinates `a = 1 - C r²`,
`b = 1 + C r²`), we define `d_g(y, z)` as the infimum of Riemannian lengths
`L_g(γ) = ∫_0^1 √(g(γ(t), γ'(t))) dt` over `C¹` curves `γ : [0, 1] → B` joining `y` to `z`,
and prove:
1. `a * ‖y - z‖ ≤ d_g(y, z) ≤ b * ‖y - z‖` for all `y, z ∈ B`,
2. When `a = 1 - ε` and `b = 1 + ε` (`0 ≤ ε < 1`), `|d_g(y, z) - ‖y - z‖| ≤ ε * ‖y - z‖`.
-/

namespace OMA.S_mo_466297

open MeasureTheory

/-- Bi-Lipschitz comparison `a * ‖y - z‖ ≤ d_g(y, z) ≤ b * ‖y - z‖` (and hence
`|d_g(y, z) - ‖y - z‖| ≤ ε * ‖y - z‖` for `a = 1 - ε, b = 1 + ε`) for the curve-length
infimum distance `d_g` on a Euclidean ball where `a² ‖v‖² ≤ g(x, v) ≤ b² ‖v‖²`. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (r a b : ℝ) (g : E → E → ℝ),
      0 < r → 0 < a → a ≤ b →
      (∀ x : E, ‖x‖ < r → ∀ v : E, a ^ 2 * ‖v‖ ^ 2 ≤ g x v ∧ g x v ≤ b ^ 2 * ‖v‖ ^ 2) →
      (∀ v : E, ContinuousOn (fun x => g x v) {x : E | ‖x‖ < r}) →
      ∀ y z : E, ‖y‖ < r → ‖z‖ < r →
      let d_g : ℝ := sInf
        {L : ℝ | ∃ (γ γ' : ℝ → E),
          γ 0 = y ∧ γ 1 = z ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
          ContinuousOn γ' (Set.Icc 0 1) ∧
          ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.Icc 0 1) ∧
          L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}
      a * ‖y - z‖ ≤ d_g ∧ d_g ≤ b * ‖y - z‖ := by
  sorry

end OMA.S_mo_466297
