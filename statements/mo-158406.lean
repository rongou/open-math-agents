import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Zariski-homeomorphisms

Source: https://mathoverflow.net/questions/158406 (question body, unanswered).
Credit: @yhay81

In the discussion of Zariski-homeomorphisms between irreducible complex projective varieties,
the question remarks that in dimension 1 any bijection between irreducible projective curves is
a Zariski-homeomorphism.

Topologically, the Zariski topology on an irreducible algebraic curve is the cofinite topology,
characterized by the property that a subset `s` is closed if and only if `s = Set.univ` or
`s.Finite`. We state that for any two topological spaces `X` and `Y` whose closed sets are
precisely `Set.univ` and the finite sets, every bijection `e : X ≃ Y` is a homeomorphism
(`∃ h : X ≃ₜ Y, (h : X → Y) = e`).

Not stated here: higher-dimensional Zariski-homeomorphisms (`dim ≥ 2`), `ℂPⁿ`, `Gal(ℂ / ℚ)`,
or Question 1 on biregular maps and the Zariski reconstruction problem.
-/

namespace OMA.S_mo_158406

/-- If `X` and `Y` are topological spaces with the cofinite topology (as in the Zariski topology
on irreducible algebraic curves), then every bijection `e : X ≃ Y` is a homeomorphism. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
      (∀ s : Set X, IsClosed s ↔ s = Set.univ ∨ s.Finite) →
      (∀ s : Set Y, IsClosed s ↔ s = Set.univ ∨ s.Finite) →
      ∀ e : X ≃ Y, ∃ h : X ≃ₜ Y, (h : X → Y) = e := by
  sorry

end OMA.S_mo_158406
