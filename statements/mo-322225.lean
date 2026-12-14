import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Connectivity of real subspace complements by codimension

Source: https://mathoverflow.net/questions/322225 (comment on the question).

In the discussion of complements of arrangements of real subspaces in `ℝ^k` of codimension 1
and codimension 2, the comment notes that removing a codimension-1 real subspace disconnects
`ℝ^k`, whereas codimension-2 real subspaces do not. We state both facts for `Fin k → ℝ`:
(1) for any nonzero linear functional `φ : (Fin k → ℝ) →ₗ[ℝ] ℝ`, the hyperplane complement
`{x | φ x ≠ 0}` is not connected; and
(2) for any linear subspace `V : Submodule ℝ (Fin k → ℝ)` of codimension at least 2
(`Module.finrank ℝ V + 2 ≤ k`), the complement `(V : Set (Fin k → ℝ))ᶜ` is path-connected.

Credit: @yhay81

Not stated here: higher homotopy groups of complements of general arrangements of codimension-1
and codimension-2 subspaces in `ℝ^k`, or intersections of the complex braid arrangement with a
real subspace.
-/

namespace OMA.S_mo_322225

theorem main :
    ∀ (k : ℕ),
      (∀ φ : (Fin k → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 →
        ¬ IsConnected {x : Fin k → ℝ | φ x ≠ 0}) ∧
      (∀ V : Submodule ℝ (Fin k → ℝ), Module.finrank ℝ V + 2 ≤ k →
        IsPathConnected (V : Set (Fin k → ℝ))ᶜ) := by
  sorry

end OMA.S_mo_322225
