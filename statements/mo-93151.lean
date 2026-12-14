import Mathlib.Topology.Separation.Hausdorff

/-!
# Fixed point sets that carry topology

Source: https://mathoverflow.net/questions/93151
Credit: @yhay81

The question studies fixed-point sets `Fix(f) = {x | f x = x}` of self-maps on closed manifolds,
contrasting isolated fixed-point sets with infinite fixed-point sets carrying nontrivial topology.
We formalize the basic topological properties of fixed-point sets on Hausdorff spaces:
(1) for any continuous self-map `f : X → X` on a Hausdorff space `X`, `Fix(f)` is closed;
(2) if `X` is compact Hausdorff, then `Fix(f)` is compact;
(3) if `X` is compact Hausdorff and every point of `Fix(f)` is isolated in `Fix(f)`, then `Fix(f)`
is finite.
-/

namespace OMA.S_mo_93151

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (f : X → X),
      Continuous f →
      IsClosed {x : X | f x = x} ∧
      (CompactSpace X → IsCompact {x : X | f x = x}) ∧
      (CompactSpace X →
        (∀ x ∈ {x : X | f x = x}, ∃ U : Set X, IsOpen U ∧ U ∩ {x : X | f x = x} = {x}) →
        ({x : X | f x = x}).Finite) := by
  sorry

end OMA.S_mo_93151
