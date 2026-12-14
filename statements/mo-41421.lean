import Mathlib
/-! Compatibility conditions for parabolic regularity: a half-line heat equation example.
https://mathoverflow.net/questions/41421 -/
namespace OMA.S_mo_41421
open Filter Topology Set
open scoped ContDiff
theorem main : ∃ u : ℝ × ℝ → ℝ,
    (∀ t > 0, ∀ x : ℝ, ContDiffAt ℝ ∞ u (t,x)) ∧
    (∀ t > 0, ∀ x > 0, deriv (fun s => u (s,x)) t = deriv (deriv (fun y => u (t,y))) x) ∧
    (∀ t > 0, u (t,0) = 0) ∧
    (∀ x > 0, Tendsto (fun t => u (t,x)) (𝓝[>] 0) (𝓝 1)) ∧
    ¬ ContinuousWithinAt u (Ioi 0 ×ˢ Ici 0) (0,0) := by sorry
end OMA.S_mo_41421
