import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Do classifying spaces determine categories of principal bundles?
Source: https://mathoverflow.net/questions/414033
Credit: @yhay81

The question asks whether the classifying space BG alone determines the
category of principal G-bundles over a topological space X (up to equivalence).
Any contractible topological group G has contractible universal bundle EG = G
and classifying space BG = pt; every principal G-bundle over X is trivial with
gauge automorphism group isomorphic to C(X, G). If BG alone determined the
category of principal G-bundles over X, then any two contractible topological
groups G₁, G₂ (both having BG = pt) would yield isomorphic gauge automorphism
groups C(X, G₁) ≃+ C(X, G₂) over every space X.
We state this claim to be disproved (taking G₁ = PUnit, G₂ = ℝ, X = PUnit).
-/
namespace OMA.S_mo_414033

theorem main :
    ∀ (G₁ G₂ : Type) [TopologicalSpace G₁] [AddGroup G₁] [IsTopologicalAddGroup G₁]
      [ContractibleSpace G₁]
      [TopologicalSpace G₂] [AddGroup G₂] [IsTopologicalAddGroup G₂]
      [ContractibleSpace G₂]
      (X : Type) [TopologicalSpace X],
      Nonempty (C(X, G₁) ≃+ C(X, G₂)) := by
  sorry

end OMA.S_mo_414033
