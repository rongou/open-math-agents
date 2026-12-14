import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.Metrizable.Basic

/-!
# Exotic uniform algebras

Source: https://mathoverflow.net/questions/91110

The question asks whether a nontrivial uniform algebra can have a nonmetrizable spectrum.
A uniform algebra is represented by a closed, point-separating complex subalgebra of
`C(K, ℂ)` on a compact Hausdorff space `K`. The subalgebra contains the constants by
definition and is required to be proper, reflecting the question's interest in examples
beyond the full algebra of continuous functions. On compact `K` the topology on `C(K, ℂ)`
is the uniform-norm topology. The spectrum is `WeakDual.characterSpace ℂ A`, the space
of characters with the topology of pointwise convergence on `A`.
-/

namespace OMA.S_mo_91110

theorem main :
    ∃ (K : Type) (t : TopologicalSpace K),
      letI := t
      CompactSpace K ∧ T2Space K ∧
        ∃ A : Subalgebra ℂ C(K, ℂ),
          IsClosed (A : Set C(K, ℂ)) ∧ A.SeparatesPoints ∧ A ≠ ⊤ ∧
            ¬ TopologicalSpace.MetrizableSpace (WeakDual.characterSpace ℂ A) := by sorry

end OMA.S_mo_91110
