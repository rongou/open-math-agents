import Mathlib

/-!
# Jacobian trace identity for a polar decomposition of a planar map

Source: https://arxiv.org/abs/2109.02397, Proposition 1 (Yves Capdeboscq and Michael S. Vogelius,
"On optimal cloaking-by-mapping transformations")

In the paper, a map `Φ` from the closed annulus `B̄₁ \ B_ε` to `ℝ²` is written `Φ = exp(ψ) φ`, with
`φ` a `C¹` map into the unit circle and `ψ` a real `C¹` function. Then
`trace(DΦᵀ DΦ) = |Φ|² (|Dφ|² + |Dψ|²)`, where `|Dφ|²` is the squared Frobenius norm of the
Jacobian of `φ` and `|Dψ|²` the squared norm of the gradient of `ψ`.

Modelling note: we state the pointwise version. Let `φ ψ` be maps on `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`), differentiable at a point `x`, with `‖φ‖ = 1` in a neighbourhood of
`x` (this gives `φ · Dφ = 0` at `x`). The trace is written `∑ i j, (∂_j Φ_i)²`, using `fderiv` on
the basis vectors. This implies the paper's statement: the paper's `φ` and `ψ` are `C¹` on the
closed annulus, hence differentiable at every interior point, and at such a point `‖φ‖ = 1` holds in
a whole neighbourhood, so the pointwise identity applies; on the boundary the derivatives are the
one-sided limits (the identity there follows by continuity of the derivatives, or by extending
`φ, ψ` as `C¹` maps to a neighbourhood). The statement is the paper's proposition, not an open
question.
-/

namespace OMA.S_arxiv_2109_02397

open Filter Topology

theorem main : ∀ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
    DifferentiableAt ℝ φ x → DifferentiableAt ℝ ψ x → (∀ᶠ y in 𝓝 x, ‖φ y‖ = 1) →
    ∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (fun y => Real.exp (ψ y) • φ y) x (EuclideanSpace.single j 1) i) ^ 2 =
      ‖Real.exp (ψ x) • φ x‖ ^ 2 *
        ((∑ i : Fin 2, ∑ j : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single j 1) i) ^ 2) +
          ∑ j : Fin 2, (fderiv ℝ ψ x (EuclideanSpace.single j 1)) ^ 2) := by
  sorry

end OMA.S_arxiv_2109_02397
