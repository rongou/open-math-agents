import Mathlib

/-!
# Meta-principle for approximation of kernels
Source: https://mathoverflow.net/questions/498316

A compactness formulation of the finite-to-infinite principle: a family of
closed constraints on bounded real kernel entries has a simultaneous solution
whenever every finite subfamily does. Kernel completion constraints (specified
entries, symmetry, and finite positive-semidefinite quadratic inequalities) are
instances of these closed constraints.
-/
namespace OMA.S_mo_498316

theorem main :
    ∀ {α ι : Type} (C : ι → Set (α × α → ℝ)),
      (∀ i, IsClosed (C i)) →
      (∀ u : Finset ι,
        ({K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} ∩
          ⋂ i ∈ u, C i).Nonempty) →
      ∃ K : α × α → ℝ,
        (∀ p, K p ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i, K ∈ C i := by
  sorry

end OMA.S_mo_498316
