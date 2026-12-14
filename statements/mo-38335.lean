import Mathlib
/-! # Proper Sobolev spaces invariant under nonlinearities
https://mathoverflow.net/questions/38335

Fourier model on the circle. Coordinates are preweighted by the base Sobolev
weight of order s, so the base space is ordinary ℓ². The criterion is uniform
higher-norm boundedness on bounded sets of trigonometric polynomials. -/
namespace OMA.S_mo_38335
open Filter Topology
noncomputable section
abbrev Base := lp (fun _ : ℤ => ℂ) 2
def energy (k : ℝ) (u : Base) (n : ℤ) : ℝ :=
  (1 + (n : ℝ)^2)^k * ‖u n‖^2
def Higher (k : ℝ) : Set Base := {u | Summable (energy k u)}
theorem main : ∀ (k : ℝ), 0 < k → ∀ f : Base → Base, Continuous f →
  (∀ R : ℝ, ∃ C : ℝ, ∀ u : Base, (Function.support (fun n => u n)).Finite →
    (∀ A : Finset ℤ, ∑ n ∈ A, energy k u n ≤ R) →
    ∀ A : Finset ℤ, ∑ n ∈ A, energy k (f u) n ≤ C) →
  Set.MapsTo f (Higher k) (Higher k) := by sorry
end
end OMA.S_mo_38335
