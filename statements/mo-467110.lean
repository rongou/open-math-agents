import Mathlib
/-! # Derivative with respect to initial condition for the solution of an SDE
https://mathoverflow.net/questions/467110

With zero diffusion the pathwise flow solves an ordinary integral equation. Even in this subclass a Lipschitz drift does not guarantee the derivative needed for the proposed expansion. -/
namespace OMA.S_mo_467110
open Asymptotics Topology
theorem main : ∃ (μ : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ), LipschitzWith 1 μ ∧
    (∀ t x, Φ t x = x + ∫ s in (0 : ℝ)..t, μ (Φ s x)) ∧
    (∀ t > 0, ¬ DifferentiableAt ℝ (Φ t) 0) ∧
    (∀ t > 0, ¬ ∃ d : ℝ, (fun x => Φ t x - Φ t 0 - (x - 0) * d) =o[𝓝 0] (fun x : ℝ => x - 0)) := by sorry
end OMA.S_mo_467110
