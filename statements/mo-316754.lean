import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# The space of pointed oriented great circles in S² is homeomorphic to SO(3)

Source: https://mathoverflow.net/questions/316754 (question body).

In discussing geometric interpretations of `Spin(3)` and configuration spaces of great circles in
`S² ⊂ ℝ³`, the question identifies the space `POC` of pointed oriented great circles in `S²`
(pairs `(x, v) ∈ S² × S²` with `x · v = 0`, where `v` is the oriented axis and `x` is a point on
the great circle) with the special orthogonal group `SO(3)`.

This formalization defines `POC` as `{p : (Fin 3 → ℝ) × (Fin 3 → ℝ) // dotProduct p.1 p.1 = 1 ∧
dotProduct p.2 p.2 = 1 ∧ dotProduct p.1 p.2 = 0}` with the subspace topology, and states that
`POC` is homeomorphic to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.

Credit: @yhay81

Not stated here: the main question on interpreting `Spin(3)` as a configuration space and the
identifications `C ≅ ℝP²`, `POC ≅ ℝP³`.
-/

namespace OMA.S_mo_316754

/-- The space of pointed oriented great circles in `S² ⊂ ℝ³`: pairs `(x, v)` of orthogonal unit
vectors in `ℝ³`, with the subspace topology. -/
abbrev POC : Type :=
  {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) //
    dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 ∧ dotProduct p.1 p.2 = 0}

/-- The space `POC` of pointed oriented great circles in `S²` is homeomorphic to `SO(3)`. -/
theorem main : Nonempty (POC ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  sorry

end OMA.S_mo_316754
