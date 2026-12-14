import Mathlib
/-! # Convergence of the Rayleigh–Ritz method
https://mathoverflow.net/questions/455279

`V` carries the energy norm (its square is the quadratic form of B); `J` maps a form vector into the ambient Hilbert space. The lowest eigenvalue is expressed by its attained variational characterization.
-/
namespace OMA.S_mo_455279
open Filter Topology

def trial {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (φ : ℕ → V) (n : ℕ) := Submodule.span K (φ '' Set.Iic n)

theorem main : ∀ (K V H : Type*) [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V] [NormedAddCommGroup H] [InnerProductSpace K H] (J : V →ₗ[K] H) (φ : ℕ → V) (E : ℝ) (u : V), 0 < E → (∀ x, E * ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2) → J u ≠ 0 → ‖u‖ ^ 2 = E * ‖J u‖ ^ 2 → Dense (⋃ n, (trial (K := K) φ n : Set V)) → Tendsto (fun n => sInf {r : ℝ | ∃ x ∈ trial (K := K) φ n, J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2}) atTop (𝓝 E) := by sorry
end OMA.S_mo_455279
