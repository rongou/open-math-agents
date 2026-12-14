import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff

/-!
# Closedness and compactness of the fixed-point set of a continuous group action

Source: https://mathoverflow.net/questions/293590 (question body).
The question asks how pathological the fixed-point set `X^G` of a continuous action of the
circle group `G = S^1` on a closed topological manifold (or compact Hausdorff space) `X`
can be. As a basic topological constraint on `X^G`, we formalize that for any continuous
action of a group `G` on a Hausdorff space `X`, the fixed-point set
`X^G = {x ∈ X | ∀ g ∈ G, g • x = x}` is closed in `X`, and hence compact whenever `X` is
compact.

Conventions: `G` is a `Group` acting on a `T2Space` `X` via `MulAction G X` with
`ContinuousConstSMul G X` (each translation `x ↦ g • x` is continuous).

Credit: @yhay81

Not stated: the question's main request for pathological examples of fixed-point sets of
continuous circle actions on closed topological manifolds, and equivariant cohomology
localization.
-/

namespace OMA.S_mo_293590

theorem main :
    ∀ (G X : Type) [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
      [ContinuousConstSMul G X],
      IsClosed {x : X | ∀ g : G, g • x = x} ∧
      (CompactSpace X → IsCompact {x : X | ∀ g : G, g • x = x}) := by
  sorry

end OMA.S_mo_293590
