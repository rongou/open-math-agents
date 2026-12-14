import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Exact kernel equality ker(d_B d_A*) = ker(Δ_A) under small perturbations

Source: https://mathoverflow.net/questions/237260
Credit: @yhay81

For a connection `A` and a nearby connection `B = A - α` on a principal bundle over a
Riemann surface, the deformed covariant Laplacian on `2`-forms is
`L_B = d_B d_A* = Δ_A + P ∘ d_A*`, where `Δ_A = d_A ∘ d_A*` and `P = [α ∧ ·]`.
The question asks whether `ker(d_B d_A*) = ker(Δ_A)` as exact subspaces when `α` is
small, given elliptic regularity `‖Δ_A β‖_{L^p} ≥ c ‖β‖_{W^{2,p}}` on the Hodge
complement `B_A = im(d_A)` and the perturbation estimate
`‖P(d_A* β)‖_{L^p} ≤ ε ‖β‖_{W^{2,p}}` with `ε < c`.

We formalize this affirmatively for normed spaces `E` (modeling `W^{2,p}`), `F`, and
`G` (modeling `L^p`): under `ker(Δ_A) = ker(d_A*)`, the Hodge decomposition
`E = ker(Δ_A) + B_A`, the coercivity bound `c ‖β‖ ≤ ‖Δ_A β‖` on `B_A`, and the small
perturbation bound `‖P(d_A* β)‖ ≤ ε ‖β‖` (`ε < c`), we obtain exact equality of kernels
`ker(L_B) = ker(Δ_A)` and coercivity `(c - ε) ‖β‖ ≤ ‖L_B β‖` on `B_A` (hence injectivity
of `L_B` on `B_A`).
-/

namespace OMA.S_mo_237260

/-- Exact kernel equality `ker((d_A + P) ∘ d_A*) = ker(d_A ∘ d_A*)` and coercivity on
the complement `B_A` whenever the perturbation `P ∘ d_A*` has norm `ε < c`. -/
theorem main :
    ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [AddCommGroup F] [Module ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (dA_star : E →ₗ[ℝ] F) (dA P : F →ₗ[ℝ] G)
      (B_A : Submodule ℝ E) (c ε : ℝ),
      let DeltaA : E →ₗ[ℝ] G := dA.comp dA_star
      let LB : E →ₗ[ℝ] G := (dA + P).comp dA_star
      0 ≤ ε → ε < c →
      LinearMap.ker DeltaA = LinearMap.ker dA_star →
      (∀ β : E, ∃ β₀ ∈ LinearMap.ker DeltaA, ∃ β₁ ∈ B_A, β = β₀ + β₁) →
      (∀ β ∈ B_A, c * ‖β‖ ≤ ‖DeltaA β‖) →
      (∀ β ∈ B_A, ‖P (dA_star β)‖ ≤ ε * ‖β‖) →
      LinearMap.ker LB = LinearMap.ker DeltaA ∧
      (∀ β ∈ B_A, (c - ε) * ‖β‖ ≤ ‖LB β‖) ∧
      (∀ β ∈ B_A, LB β = 0 → β = 0) := by
  sorry

end OMA.S_mo_237260
