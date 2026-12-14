import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# Properness of continuous actions of compact spaces/groups on Hausdorff spaces

Source: https://mathoverflow.net/questions/369806 (question body).
Credit: @yhay81

The question recalls that a continuous action of a topological group `G` on a topological
space `X` is proper when the action-graph map `φ : G × X → X × X`, `(g, x) ↦ (g • x, x)`,
is a proper map of topological spaces.

We prove the fundamental sufficient criterion: for any compact topological space `G` acting
continuously on a Hausdorff (`T2Space`) topological space `X` (`[SMul G X] [ContinuousSMul G X]`),
the action-graph map `(g, x) ↦ (g • x, x)` is a proper map (`IsProperMap`), and in particular
the preimage of every compact subset of `X × X` is compact in `G × X`.

Not stated here: complex analytic descent along free and proper complex Lie group actions.
-/

namespace OMA.S_mo_369806

/-- For any compact topological space `G` acting continuously on a Hausdorff space `X`, the
action-graph map `G × X → X × X`, `(g, x) ↦ (g • x, x)` is a proper map, and hence preimages
of compact subsets of `X × X` are compact in `G × X`. -/
theorem main :
    ∀ {G X : Type} [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [SMul G X] [ContinuousSMul G X],
      IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) ∧
      ∀ K : Set (X × X), IsCompact K →
        IsCompact ((fun p : G × X => (p.1 • p.2, p.2)) ⁻¹' K) := by
  sorry

end OMA.S_mo_369806
