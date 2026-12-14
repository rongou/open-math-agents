import Mathlib

/-!
# A planar center manifold for a double zero eigenvalue

https://mathoverflow.net/questions/306382

At an equilibrium of a planar vector field, suppose the Jacobian has
characteristic polynomial X squared and its zero eigenspace has dimension one.
The generalized zero eigenspace is the entire plane, and an open neighborhood
of the equilibrium is a full-dimensional locally invariant center manifold.
-/

open Filter

namespace OMA.S_mo_306382

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (v : Plane → Plane), ContDiff ℝ 1 v → v 0 = 0 →
    ∀ (U : Set Plane), IsOpen U → 0 ∈ U →
    (fderiv ℝ v 0).toLinearMap.charpoly = Polynomial.X ^ 2 →
    Module.finrank ℝ (fderiv ℝ v 0).toLinearMap.ker = 1 →
    Module.End.genEigenspace (fderiv ℝ v 0).toLinearMap 0 2 = ⊤ ∧
    ∃ W : Set Plane, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧
      ∀ x ∈ W, ∃ γ : ℝ → Plane, γ 0 = x ∧
        ∀ᶠ t in nhds 0, γ t ∈ W ∧ HasDerivAt γ (v (γ t)) t := by
  sorry

end OMA.S_mo_306382
