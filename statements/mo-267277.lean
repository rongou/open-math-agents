import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Automorphism group of a homogeneous space `G ⧸ H`

Source: https://mathoverflow.net/questions/267277, question body.

In the setup of the question, for a group `G` and a left `G`-space `X`, the group of
`G`-equivariant automorphisms is defined as
`Aut_G(X) = {μ ∈ Aut(X) | μ(g • x) = g • μ(x) for all g ∈ G, x ∈ X}`.
The question states that when `X = G / H` is a homogeneous space, `Aut_G(G / H) ≅ N_G(H) / H`,
where `N_G(H)` is the normalizer of `H` in `G`.

We formalize `Aut_G(G ⧸ H)` as the subgroup `autG G H` of `Equiv.Perm (G ⧸ H)` consisting of
`G`-equivariant bijections, and `N_G(H) / H` as the quotient group
`Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))`.

Credit: @yhay81

Not stated here: the algebraic-group structure, spherical homogeneous spaces, the fact that
`N(H)/H` is of multiplicative type for spherical varieties, and the computation of `Aut(G, X)`.
-/

namespace OMA.S_mo_267277

/-- The group of `G`-equivariant bijections of the left coset space `G ⧸ H`. -/
def autG (G : Type*) [Group G] (H : Subgroup G) : Subgroup (Equiv.Perm (G ⧸ H)) where
  carrier := {μ : Equiv.Perm (G ⧸ H) | ∀ (g : G) (x : G ⧸ H), μ (g • x) = g • μ x}
  one_mem' _ _ := rfl
  mul_mem' hμ hν g x := by
    change _ = g • _
    rw [Equiv.Perm.mul_apply, hν g x, hμ g _]
    rfl
  inv_mem' {μ} hμ g x := by
    apply μ.injective
    change μ (μ.symm (g • x)) = μ (g • μ.symm x)
    rw [hμ g (μ.symm x), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- For every group `G` and subgroup `H`, the group of `G`-equivariant automorphisms of
`G ⧸ H` is isomorphic to `N_G(H) / H`. -/
theorem main :
    ∀ {G : Type} [Group G] (H : Subgroup G),
      let N := Subgroup.normalizer (H : Set G)
      haveI : (H.subgroupOf N).Normal :=
        ⟨fun h hh n => (Subgroup.mem_normalizer_iff.mp n.2 h.1).mp hh⟩
      Nonempty ((N ⧸ H.subgroupOf N) ≃* autG G H) := by
  sorry

end OMA.S_mo_267277
