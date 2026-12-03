import Mathlib
/-! # Ricci flat metric on pair (X,D)
https://mathoverflow.net/questions/225715

Use the square elliptic curve with its translation coordinate and divisor [0].
Its canonical bundle is trivial and the point divisor has positive degree.
Write the metric as |dz|²/u²: flatness off the divisor says that locally
u is the modulus of a holomorphic function (the reciprocal of the derivative
of a Euclidean developing coordinate). The angle condition is two-sided
comparability of u to |z|^(1-θ). -/
namespace OMA.S_mo_225715
open Filter Topology
abbrev E := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
noncomputable def chart (x : E) (z : ℂ) : E := x + ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))
theorem main : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ u : E → ℝ, Continuous u ∧ u 0 = 0 ∧ (∀ x ≠ 0, 0 < u x) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ z : ℂ in 𝓝[≠] 0, a * ‖z‖ ^ (1-θ) ≤ u (chart 0 z) ∧ u (chart 0 z) ≤ b * ‖z‖ ^ (1-θ)) ∧
  ∀ x ≠ 0, ∃ f : ℂ → ℂ, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z) ∧ ∀ᶠ z in 𝓝 0, u (chart x z) = ‖f z‖ := by sorry
end OMA.S_mo_225715
