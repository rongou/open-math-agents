import Mathlib

/-!
# The pointwise positivity mechanism for a totally real subspace
At a point of the submanifold, the Hessian of a nonnegative function that
vanishes nondegenerately in transverse directions is nonnegative and has
kernel equal to the tangent space L. If L is totally real, then q(v)+q(Jv)
is positive for nonzero v. This formalizes that pointwise linear-algebra step
behind the question; it does not claim the neighborhood or Hessian identities.
Source: https://mathoverflow.net/questions/318757
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_318757

theorem main : ∀ (E : Type*) [AddCommGroup E] [Module ℝ E]
    (J : E →ₗ[ℝ] E) (L : Submodule ℝ E) (q : E → ℝ),
    (∀ v, 0 ≤ q v) → (∀ v, q v = 0 ↔ v ∈ L) →
    (∀ v, v ∈ L → J v ∈ L → v = 0) →
    ∀ v, v ≠ 0 → 0 < q v + q (J v) := by sorry

end OMA.S_mo_318757