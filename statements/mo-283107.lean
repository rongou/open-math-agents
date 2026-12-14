import Mathlib.RingTheory.TensorProduct.Basic

/-! # Affine descent coring B ⊗_A B (counit, comultiplication, coassociativity, B-bilinearity)
Source: https://mathoverflow.net/questions/283107
Credit: @yhay81

MO 283107 recalls that for a morphism of schemes `f : X → Y`, the structure
sheaf `𝒪_{X ×_Y X}` carries a canonical counital coalgebra (coring) structure
with counit given by multiplication and comultiplication given by inserting `1`
in the middle.

We formalize this canonical affine descent coring for any commutative `A`-algebra
`B` (`[CommRing A] [CommRing B] [Algebra A B]`):
- Counit `counit A B := LinearMap.mul' A B : (B ⊗[A] B) →ₗ[A] B`, sending `b₁ ⊗ₜ b₂ ↦ b₁ * b₂`.
- Comultiplication `comul A B : (B ⊗[A] B) →ₗ[A] (B ⊗[A] (B ⊗[A] B))`, sending
  `b₁ ⊗ₜ b₂ ↦ b₁ ⊗ₜ (1 ⊗ₜ b₂)`.

We prove:
1. `counit A B` and `comul A B` are `B`-bilinear (equivariant for both left
   multiplication on the first factor and right multiplication on the last factor).
2. Left and right counit identities:
   - `(TensorProduct.map (counit A B) LinearMap.id) ∘ₗ (TensorProduct.assoc A B B B).symm.toLinearMap ∘ₗ comul A B = LinearMap.id`
   - `(TensorProduct.map LinearMap.id (counit A B)) ∘ₗ comul A B = LinearMap.id`
3. Coassociativity:
   `(TensorProduct.map LinearMap.id (TensorProduct.assoc A B B B).toLinearMap) ∘ₗ`
   `(TensorProduct.assoc A B (TensorProduct A B B) B).toLinearMap ∘ₗ`
   `(TensorProduct.map (comul A B) LinearMap.id) ∘ₗ`
   `(TensorProduct.assoc A B B B).symm.toLinearMap ∘ₗ comul A B`
   `= (TensorProduct.map LinearMap.id (comul A B)) ∘ₗ comul A B`.
-/
namespace OMA.S_mo_283107

open TensorProduct

noncomputable def counit (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (B ⊗[A] B) →ₗ[A] B :=
  LinearMap.mul' A B

noncomputable def comul (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (B ⊗[A] B) →ₗ[A] (B ⊗[A] (B ⊗[A] B)) :=
  TensorProduct.lift
    { toFun := fun b₁ =>
        { toFun := fun b₂ => b₁ ⊗ₜ[A] ((1 : B) ⊗ₜ[A] b₂)
          map_add' := fun x y => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          map_smul' := fun r x => by simp [TensorProduct.tmul_smul] }
      map_add' := fun x y => by ext b₂; simp [TensorProduct.add_tmul]
      map_smul' := fun r x => by ext b₂; simp [TensorProduct.smul_tmul'] }

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
      (∀ b : B,
        (counit A B).comp (TensorProduct.map (LinearMap.mulLeft A b) LinearMap.id) =
          (LinearMap.mulLeft A b).comp (counit A B) ∧
        (counit A B).comp (TensorProduct.map LinearMap.id (LinearMap.mulRight A b)) =
          (LinearMap.mulRight A b).comp (counit A B) ∧
        (comul A B).comp (TensorProduct.map (LinearMap.mulLeft A b) LinearMap.id) =
          (TensorProduct.map (LinearMap.mulLeft A b) LinearMap.id).comp (comul A B) ∧
        (comul A B).comp (TensorProduct.map LinearMap.id (LinearMap.mulRight A b)) =
          (TensorProduct.map LinearMap.id
            (TensorProduct.map LinearMap.id (LinearMap.mulRight A b))).comp (comul A B)) ∧
      ((TensorProduct.map (counit A B) LinearMap.id).comp
        ((TensorProduct.assoc A B B B).symm.toLinearMap.comp (comul A B)) = LinearMap.id) ∧
      ((TensorProduct.map LinearMap.id (counit A B)).comp (comul A B) = LinearMap.id) ∧
      ((TensorProduct.map LinearMap.id (TensorProduct.assoc A B B B).toLinearMap).comp
        ((TensorProduct.assoc A B (B ⊗[A] B) B).toLinearMap.comp
          ((TensorProduct.map (comul A B) LinearMap.id).comp
            ((TensorProduct.assoc A B B B).symm.toLinearMap.comp (comul A B)))) =
        (TensorProduct.map LinearMap.id (comul A B)).comp (comul A B)) := by
  sorry

end OMA.S_mo_283107
