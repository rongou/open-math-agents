import Mathlib
/-! # Generalizations of Kato-Rosenblum theorem?
https://mathoverflow.net/questions/76888

On the one-dimensional Hilbert space ℂ every real scalar Hamiltonian is self-adjoint and every difference is trace class. Its unprojected wave product acts by the scalar below. Even weak operator convergence (tested at the unit vector 1) can fail in both time directions. A weaker substitute for a full limit is simultaneous subnet convergence of all matrix coefficients, available for any family of unitaries.
-/
namespace OMA.S_mo_76888
open Filter Topology
noncomputable def wave (h k t : ℝ) : ℂ := Complex.exp (t * Complex.I * h) * Complex.exp (-(t : ℂ) * Complex.I * k)
theorem main : (∃ h k : ℝ, ∀ d : ℝ, (d = 1 ∨ d = -1) → ¬ ∃ w : ℂ, Tendsto (fun t : ℝ => wave h k (d*t)) atTop (𝓝 w)) ∧
 (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : ℝ → E ≃ₗᵢ[ℂ] E) (l : Filter ℝ) [l.NeBot], ∃ w : E × E → ℂ, ClusterPt w (map (fun t (p : E × E) => inner ℂ p.1 (U t p.2)) l)) := by sorry
end OMA.S_mo_76888
