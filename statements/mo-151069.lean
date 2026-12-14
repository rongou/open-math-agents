import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_151069

/--
MO 151069 asks whether, for `m ≥ 1`, an `n`-connected topological group `G` can act
continuously on an `m`-manifold `F` extending the standard action of `GL(m, ℝ)` on `ℝ^m`.

As observed by Allen Hatcher in the discussion, `F` cannot be orientable: if `G` is
path-connected (which holds for every `n`-connected group with `n ≥ 0`), any continuous
orientation-sign map `s : G → ℤˣ` (with the discrete topology on `ℤˣ`) satisfying `s 1 = 1`
must be identically `1` on `G`. On the other hand, for every `m ≥ 1`, `GL(m, ℝ)` contains an
orientation-reversing matrix `A` with `det A = -1`. Consequently, no map
`ι : GL(m, ℝ) → G` can satisfy `s (ι A) = -1` whenever `det A < 0` (in particular, no
continuous action of `G` on an orientable manifold can extend the standard `GL(m, ℝ)`-action).

Credit: @yhay81
-/
theorem main :
    ∀ (G : Type) [TopologicalSpace G] [PathConnectedSpace G] [One G]
      (m : ℕ) (_hm : 0 < m)
      (s : G → ℤˣ) [TopologicalSpace ℤˣ] [DiscreteTopology ℤˣ]
      (_hs_cont : Continuous s) (_hs_one : s 1 = 1),
      (∀ g : G, s g = 1) ∧
      (∃ A : Matrix.GeneralLinearGroup (Fin m) ℝ, Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) = -1) ∧
      ¬ (∃ ι : Matrix.GeneralLinearGroup (Fin m) ℝ → G,
          ∀ A : Matrix.GeneralLinearGroup (Fin m) ℝ,
            Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) < 0 → s (ι A) = -1) := by
  sorry

end OMA.S_mo_151069
