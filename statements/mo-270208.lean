import Mathlib
/-! # Lifting cellular structures to fibre bundles
https://mathoverflow.net/questions/270208

Even trivial bundles with compact fibres of the homotopy type of a point need not admit a finite CW structure on their total space.
-/
namespace OMA.S_mo_270208
open Set Topology
abbrev Fiber := ℝ → unitInterval
theorem main : (∃ H : C(unitInterval × Fiber, Fiber), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = 0) ∧ CompactSpace Fiber ∧ ∀ (B : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] [CWComplex (univ : Set B)] [CWComplex.Finite (univ : Set B)], ¬ ∃ c : CWComplex (univ : Set (B × Fiber)), letI := c; CWComplex.Finite (univ : Set (B × Fiber)) := by sorry
end OMA.S_mo_270208
