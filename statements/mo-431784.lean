import Mathlib

namespace OMA.S_mo_431784

/-- A continuous map `p : M → Circle` (representing the circle-valued map integrating a
nondegenerate closed 1-form with integral periods) is a trivial fiber bundle over `Circle`
with fiber `p ⁻¹' {1}` if and only if there exists a continuous `Circle`-action on `M`
(corresponding to a 1-periodic flow transverse to the fibers) that is equivariant with
respect to `p`. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] (p : M → Circle), Continuous p →
      ((∃ e : M ≃ₜ {x : M // p x = 1} × Circle, ∀ x : M, (e x).2 = p x) ↔
        ∃ (_ : MulAction Circle M) (_ : ContinuousSMul Circle M),
          ∀ (z : Circle) (x : M), p (z • x) = z * p x) := by
  sorry

end OMA.S_mo_431784
