import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness of the open inclusion `X \ B → X \ A`

Source: https://mathoverflow.net/questions/334211 (question body and comment 6).
For a compact Hausdorff space `X` and closed subsets `A ⊆ B ⊆ X`, the question considers
the inclusion `i : X \ B → X \ A`, and comment 6 observes that this inclusion is in general
not proper (so compactly supported cohomology does not have a pullback `i*` along `i`).

Conventions: `X` is a compact Hausdorff topological space (`CompactSpace X`, `T2Space X`),
`A ⊆ B` are closed subsets (`IsClosed A`, `IsClosed B`), and `i : ↥(Bᶜ) → ↥(Aᶜ)` is the
canonical inclusion `fun x => ⟨x.1, fun hx => x.2 (hAB hx)⟩`. Properness is `IsProperMap`.
The statement asserts that `i` is always proper (which is false; see `OMA.disproof`).

Credit: @yhay81

Not stated: the Poincaré–Lefschetz duality naturality question for Čech cohomology and
compactly supported cohomology of open orientable manifolds.
-/

namespace OMA.S_mo_334211

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (A B : Set X), IsClosed A → IsClosed B → ∀ (hAB : A ⊆ B),
      IsProperMap (fun x : ↥(Bᶜ) => (⟨x.1, fun hx => x.2 (hAB hx)⟩ : ↥(Aᶜ))) := by
  sorry

end OMA.S_mo_334211
