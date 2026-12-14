import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Symmetry, nonnegativity, and harmonic kernel of the Hodge Laplacian
Source: https://mathoverflow.net/questions/207853 (first and second comments on the question)

The question asks about the self-adjointness and adjoint of the Laplace-Beltrami
and wave operators; the first two comments note that on a Riemannian manifold
the Hodge Laplacian `□ = d δ + δ d` (with `δ` the formal adjoint of `d`) is
symmetric and has a quadratic form bounded below by `0`.

We formalize this in the abstract setting of a complex inner product space `H`
with linear operators `d, δ : H →ₗ[ℂ] H` that are formal adjoints
(`∀ x y, inner ℂ (d x) y = inner ℂ x (δ y)`). Setting `□ = d ∘ₗ δ + δ ∘ₗ d`,
we prove:
1. `□` is symmetric: `∀ x y, inner ℂ (□ x) y = inner ℂ x (□ y)`.
2. Its quadratic form is real and nonnegative:
   `∀ x, (inner ℂ (□ x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 ∧ 0 ≤ (inner ℂ (□ x) x).re`.
3. `□ x = 0 ↔ d x = 0 ∧ δ x = 0`.

Credit: @yhay81

Not stated: unbounded operator domains (`H^k` vs `L^2`), Friedrichs extensions,
or pseudo-Riemannian wave operators.
-/
namespace OMA.S_mo_207853

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (d δ : H →ₗ[ℂ] H),
      (∀ x y : H, inner ℂ (d x) y = inner ℂ x (δ y)) →
      let lap : H →ₗ[ℂ] H := d.comp δ + δ.comp d
      (∀ x y : H, inner ℂ (lap x) y = inner ℂ x (lap y)) ∧
      (∀ x : H, (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 ∧
        0 ≤ (inner ℂ (lap x) x).re) ∧
      (∀ x : H, lap x = 0 ↔ d x = 0 ∧ δ x = 0) := by
  sorry

end OMA.S_mo_207853
