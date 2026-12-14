import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The Inertia Set of a Class Function on a Normal Subgroup Forms a Subgroup Containing N

Source: https://mathoverflow.net/questions/75941 (question body).
In describing Clifford's construction for irreducible characters of a normal subgroup `N ◁ G`,
the question introduces the inertia subgroup of a character `ϑ : N → ℂ` relative to `G` as
the set of elements `g ∈ G` fixing `ϑ` under conjugation: `ϑ(g h g⁻¹) = ϑ(h)` for all `h ∈ N`.

Conventions: we work for any group `G`, normal subgroup `N : Subgroup G` (`[N.Normal]`), and
any target type `α` (including `ℂ`), with a class function `ϑ : N → α` satisfying
`∀ x y : N, ϑ (y * x * y⁻¹) = ϑ x`. We state that the inertia set is the carrier of a
`Subgroup G` containing `N`.

Credit: @yhay81

Not stated here: computing the associated 2-cocycle / cohomology class in GAP or Clifford
theory for induced characters.
-/

namespace OMA.S_mo_75941

/-- For any normal subgroup `N ◁ G` and class function `ϑ : N → α`, the inertia set
`{g : G | ∀ h : N, ϑ(g h g⁻¹) = ϑ(h)}` forms a subgroup of `G` containing `N`. -/
theorem main :
    ∀ (G α : Type*) [Group G] (N : Subgroup G) [hN : N.Normal] (ϑ : N → α),
      (∀ x y : N, ϑ (y * x * y⁻¹) = ϑ x) →
        ∃ I : Subgroup G,
          (∀ g : G, g ∈ I ↔ ∀ h : N, ϑ ⟨g * h.1 * g⁻¹, hN.conj_mem h.1 h.2 g⟩ = ϑ h) ∧
          N ≤ I := by
  sorry

end OMA.S_mo_75941
