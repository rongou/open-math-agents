import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Peak Points Lie in Every Closed Boundary (and Hence in the Shilov Boundary)

Source: https://mathoverflow.net/questions/133715 (question body).
In discussing the Bergman–Shilov boundary `∂_S Ω` of a bounded domain `Ω ⊂ ℂ^n` with respect
to `A(Ω) = C(Ω̄) ∩ 𝒪(Ω)`, the question notes that every peak point is contained in the Shilov
boundary (i.e., in every closed boundary `F` for `A`).

Conventions: `X` is a compact topological space (`[TopologicalSpace X] [CompactSpace X]`),
`A : Set C(X, ℂ)` is a family of continuous complex-valued functions on `X`, a point `x : X`
is a peak point for `A` if `∃ f ∈ A, f x = 1 ∧ ∀ y : X, y ≠ x → ‖f y‖ < 1`, and a closed
subset `F : Set X` is a boundary for `A` if
`∀ g ∈ A, ∀ z : X, ‖g z‖ ≤ sSup ((fun w => ‖g w‖) '' F)`. We prove `x ∈ F`.

Credit: @yhay81

Not stated here: classification of domains in `ℂ^n` where the Shilov boundary coincides with
the set of peak points or strong boundary points.
-/

namespace OMA.S_mo_133715

/-- Every peak point of a family `A ⊆ C(X, ℂ)` on a compact space `X` lies in every closed
boundary `F ⊆ X` of `A`. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] (A : Set C(X, ℂ)) (F : Set X) (x : X),
      IsClosed F →
      (∀ g ∈ A, ∀ z : X, ‖g z‖ ≤ sSup ((fun w => ‖g w‖) '' F)) →
      (∃ f ∈ A, f x = 1 ∧ ∀ y : X, y ≠ x → ‖f y‖ < 1) →
        x ∈ F := by
  sorry

end OMA.S_mo_133715
