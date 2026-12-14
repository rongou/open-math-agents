import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Prod

/-!
# Shearing maps on domain of assembly map in algebraic K-theory

Source: https://mathoverflow.net/questions/469345 (question body, second paragraph).
Credit: @yhay81

For an inclusion of abelian groups `H ≤ G`, the question uses the shearing isomorphism
`G × G → G × G`, `(g, g') ↦ (g, g⁻¹ * g')`, which intertwines the diagonal `H`-action
`(h * g, h * g')` on `G × G` with the first-factor `H`-action `(h * g, g')`. Here `G` is
modeled as a `CommGroup` in multiplicative notation, `H` as a `Subgroup G`, and the
isomorphism as a `MulEquiv`.

Not stated here: the main question asking for an analogous shearing map on
`S[BG] ⊗_S K(R ⊗_{Z[H]} Z[G])` mirroring this under the algebraic K-theory assembly map.
-/

namespace OMA.S_mo_469345

theorem main :
    ∀ (G : Type) [CommGroup G] (H : Subgroup G),
      ∃ φ : G × G ≃* G × G,
        (∀ g g' : G, φ (g, g') = (g, g⁻¹ * g')) ∧
        (∀ h : H, ∀ g g' : G,
          φ ((h : G) * g, (h : G) * g') = ((h : G) * (φ (g, g')).1, (φ (g, g')).2)) := by
  sorry

end OMA.S_mo_469345
