import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Simple $\mathfrak{g}$-modules preserved by twisting

Source: https://mathoverflow.net/questions/285415 (question body, unanswered).
Credit: @yhay81

For a Lie algebra `L` over a field `k`, a representation `M` of `L`, and a group `G` acting on `L`
by Lie algebra automorphisms `φ : G → (L ≃ₗ⁅k⁆ L)`, the twisted module `M^φ` has action
`X · m = ⁅(φ g).symm X, m⁆`. The question notes that if `M` satisfies Schur's lemma (every
`L`-linear automorphism of `M` is a nonzero scalar multiple of the identity) and `M^(φ g) ≅ M`
for every `g ∈ G`, then sending `g` to the class of an intertwining isomorphism `M^(φ g) ≃ M` in
`PGL(M) = GL(M) / kˣ` defines a group homomorphism `G →* PGL(M)`.

We formalize `GL(M)` as `M ≃ₗ[k] M` with its Mathlib `Group` instance (`automorphismGroup`),
`kˣ` as the normal subgroup `scalarSubgroup k M` of nonzero scalar automorphisms, and `PGL(M)`
as the quotient group `(M ≃ₗ[k] M) ⧸ scalarSubgroup k M`.

Not stated here: the realization of `M` as a representation of a simply connected semisimple Lie
group `G` and the open question of how this projective representation relates to the original
Lie algebra representation or whether infinite-dimensional examples exist.
-/

namespace OMA.S_mo_285415

/-- The subgroup of nonzero scalar automorphisms `{c • id | c : kˣ}` in `GL(M) = (M ≃ₗ[k] M)`. -/
def scalarSubgroup (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M] :
    Subgroup (M ≃ₗ[k] M) where
  carrier := {T | ∃ c : kˣ, ∀ m : M, T m = (c : k) • m}
  mul_mem' := by
    rintro T₁ T₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ * c₂, fun m => by
      change T₁ (T₂ m) = ((c₁ * c₂ : kˣ) : k) • m
      rw [h₂, h₁, Units.val_mul, mul_smul]⟩
  one_mem' := ⟨1, fun m => by simp⟩
  inv_mem' := by
    rintro T ⟨c, h⟩
    refine ⟨c⁻¹, fun m => ?_⟩
    apply T.injective
    change T (T.symm m) = T ((c⁻¹ : kˣ) • m)
    rw [T.apply_symm_apply, h, Units.smul_def, Units.val_inv_eq_inv_val, smul_smul,
      mul_inv_cancel₀ c.ne_zero, one_smul]

/-- `scalarSubgroup k M` is normal in `M ≃ₗ[k] M` (indeed central). -/
instance scalarSubgroup_normal (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M] :
    (scalarSubgroup k M).Normal where
  conj_mem T hT S := by
    rcases hT with ⟨c, hc⟩
    refine ⟨c, fun m => ?_⟩
    change S (T (S.symm m)) = (c : k) • m
    rw [hc, S.map_smul, S.apply_symm_apply]

/-- A `k`-linear automorphism `T` of `M` intertwines the `φ g`-twisted `L`-action with the
original `L`-action: `T ⁅(φ g).symm X, m⁆ = ⁅X, T m⁆`. -/
def Intertwines {k L M G : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] [LieRingModule L M]
    (φ : G → (L ≃ₗ⁅k⁆ L)) (g : G) (T : M ≃ₗ[k] M) : Prop :=
  ∀ (X : L) (m : M), T ⁅(φ g).symm X, m⁆ = ⁅X, T m⁆

/-- Under Schur's lemma and existence of intertwiners for all `g ∈ G`, the map sending `g` to the
class of its intertwiner in `PGL(M) = (M ≃ₗ[k] M) ⧸ scalarSubgroup k M` is a well-defined group
homomorphism. -/
theorem main :
    ∀ (k : Type) [Field k] (L : Type) [LieRing L] [LieAlgebra k L]
      (M : Type) [AddCommGroup M] [Module k M] [LieRingModule L M]
      (G : Type) [Group G] (φ : G → (L ≃ₗ⁅k⁆ L)),
      (∀ g h X, φ (g * h) X = φ g (φ h X)) →
      (∀ T : M ≃ₗ[k] M, (∀ (X : L) (m : M), T ⁅X, m⁆ = ⁅X, T m⁆) → T ∈ scalarSubgroup k M) →
      (∀ g : G, ∃ T : M ≃ₗ[k] M, Intertwines φ g T) →
      ∃ ρ : G →* (M ≃ₗ[k] M) ⧸ scalarSubgroup k M,
        ∀ (g : G) (T : M ≃ₗ[k] M), Intertwines φ g T → ρ g = QuotientGroup.mk T := by
  sorry

end OMA.S_mo_285415
