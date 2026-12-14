import Mathlib

namespace OMA.S_mo_435964

/-- The 4D heat-conduction-type solution for a complex parameter `ξ`. -/
noncomputable def heatSol (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) : ℂ :=
  Complex.exp (ξ * (x₄ : ℂ)) *
    Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
    ((4 * t ^ 2 : ℝ) : ℂ)

/-- For any complex parameter `ξ`, `heatSol ξ` satisfies the 4D heat-conduction-type PDE
`∂u/∂t = (∂/∂x₄ - ξ)² u + ∂²u/∂x₁² + ∂²u/∂x₂² + ∂²u/∂x₃²` for all `t > 0`, and decays to `0`
as `|x₄| → ∞` regardless of whether `ξ` is real or complex. -/
theorem main :
    (∀ (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ), 0 < t →
      deriv (fun s => heatSol ξ s x₁ x₂ x₃ x₄) t =
        (deriv (fun y => deriv (fun z => heatSol ξ t x₁ x₂ x₃ z) y) x₄ -
          2 * ξ * deriv (fun z => heatSol ξ t x₁ x₂ x₃ z) x₄ +
          ξ ^ 2 * heatSol ξ t x₁ x₂ x₃ x₄) +
        deriv (fun y => deriv (fun z => heatSol ξ t z x₂ x₃ x₄) y) x₁ +
        deriv (fun y => deriv (fun z => heatSol ξ t x₁ z x₃ x₄) y) x₂ +
        deriv (fun y => deriv (fun z => heatSol ξ t x₁ x₂ z x₄) y) x₃) ∧
    (∀ (ξ : ℂ) (t x₁ x₂ x₃ : ℝ), 0 < t →
      Filter.Tendsto (fun x₄ : ℝ => heatSol ξ t x₁ x₂ x₃ x₄)
        (Filter.cocompact ℝ) (nhds 0)) := by
  sorry

end OMA.S_mo_435964
