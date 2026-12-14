import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Central product of two groups along isomorphic central subgroups

Source: https://mathoverflow.net/questions/390468 (question body).
Credit: @yhay81

The question describes almost quaternionic structures via the central product
`GL(n, ℍ) · ℍˣ`, explaining that "the dot represents the central product which divides out
the direct product by their mutual centre".

Here, given groups `G` and `H`, central subgroups `Z₁ ≤ Subgroup.center G` and
`Z₂ ≤ Subgroup.center H`, and an isomorphism `θ : Z₁ ≃* Z₂`, we define the anti-diagonal
subgroup `antiDiag hZ₁ hZ₂ θ = {(z, θ(z)⁻¹) | z ∈ Z₁}` of `G × H`. We state that
`antiDiag hZ₁ hZ₂ θ` lies in the center of `G × H`, and that in the central product
`(G × H) ⧸ antiDiag hZ₁ hZ₂ θ`, the canonical homomorphisms from `G` and `H` are both
injective and their images commute elementwise.

Not stated here: the open question on whether there is a reasonable definition of an
octonionic manifold.
-/

namespace OMA.S_mo_390468

/-- The anti-diagonal subgroup `{(z, θ(z)⁻¹) | z ∈ Z₁}` of `G × H`. -/
def antiDiag {G H : Type} [Group G] [Group H]
    {Z₁ : Subgroup G} {Z₂ : Subgroup H}
    (hZ₁ : Z₁ ≤ Subgroup.center G) (hZ₂ : Z₂ ≤ Subgroup.center H)
    (θ : Z₁ ≃* Z₂) : Subgroup (G × H) where
  carrier := {p | ∃ z : Z₁, p = (z.1, (θ z).1⁻¹)}
  one_mem' := ⟨1, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨z₁ * z₂, Prod.ext rfl ?_⟩
    have hc : (θ z₁).1⁻¹ * (θ z₂).1⁻¹ = (θ z₂).1⁻¹ * (θ z₁).1⁻¹ :=
      ((Subgroup.center H).inv_mem (hZ₂ (θ z₁).2)).comm (θ z₂).1⁻¹
    simp [map_mul, mul_inv_rev, hc]
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp⟩

instance antiDiag_normal {G H : Type} [Group G] [Group H]
    {Z₁ : Subgroup G} {Z₂ : Subgroup H}
    (hZ₁ : Z₁ ≤ Subgroup.center G) (hZ₂ : Z₂ ≤ Subgroup.center H)
    (θ : Z₁ ≃* Z₂) : (antiDiag hZ₁ hZ₂ θ).Normal where
  conj_mem := by
    rintro _ ⟨z, rfl⟩ ⟨g, h⟩
    refine ⟨z, Prod.ext ?_ ?_⟩
    · have hc : z.1 * g = g * z.1 := (hZ₁ z.2).comm g
      simp [← hc]
    · have hc' : h * (θ z).1⁻¹ = (θ z).1⁻¹ * h :=
        (((Subgroup.center H).inv_mem (hZ₂ (θ z).2)).comm h).symm
      simp [hc']

theorem main :
    ∀ (G H : Type) [Group G] [Group H]
      (Z₁ : Subgroup G) (Z₂ : Subgroup H)
      (hZ₁ : Z₁ ≤ Subgroup.center G) (hZ₂ : Z₂ ≤ Subgroup.center H)
      (θ : Z₁ ≃* Z₂),
      let N := antiDiag hZ₁ hZ₂ θ
      let iG : G →* (G × H) ⧸ N := (QuotientGroup.mk' N).comp (MonoidHom.inl G H)
      let iH : H →* (G × H) ⧸ N := (QuotientGroup.mk' N).comp (MonoidHom.inr G H)
      N ≤ Subgroup.center (G × H) ∧
      Function.Injective iG ∧
      Function.Injective iH ∧
      ∀ (g : G) (h : H), iG g * iH h = iH h * iG g := by
  sorry

end OMA.S_mo_390468
