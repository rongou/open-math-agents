import Mathlib

namespace OMA.S_mo_290807

/-- The Amitsur differential `d₁ : B ⊗[A] B →ₗ[A] B ⊗[A] (B ⊗[A] B)` for the additive group `𝔾_a`:
`d₁(x ⊗ y) = 1 ⊗ (x ⊗ y) - x ⊗ (1 ⊗ y) + x ⊗ (y ⊗ 1)`. -/
noncomputable def amitsurD1 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    TensorProduct A B B →ₗ[A] TensorProduct A B (TensorProduct A B B) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            TensorProduct.tmul A (1 : B) (TensorProduct.tmul A x y) -
              TensorProduct.tmul A x (TensorProduct.tmul A (1 : B) y) +
              TensorProduct.tmul A x (TensorProduct.tmul A y (1 : B))
          map_add' := fun y₁ y₂ => by
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
            abel
          map_smul' := fun a y => by
            simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul, smul_sub, smul_add,
              RingHom.id_apply] }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      map_smul' := fun a x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add] }

/-- Additive Hilbert's Theorem 90 (faithfully flat descent for `𝔾_a`):
for any faithfully flat `A`-algebra `B`, every `1`-cocycle `c ∈ B ⊗[A] B`
satisfying `amitsurD1 A B c = 0` is a `1`-coboundary `1 ⊗ b - b ⊗ 1` for some `b ∈ B`.
Consequently, every fppf (or étale) `𝔾_a`-torsor over an affine scheme `Spec A` is trivial,
so every fppf `𝔾_a`-torsor over any scheme is Zariski-locally trivial. -/
theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
      (c : TensorProduct A B B),
      amitsurD1 A B c = 0 →
      ∃ b : B, c = TensorProduct.tmul A (1 : B) b - TensorProduct.tmul A b (1 : B) := by
  sorry

end OMA.S_mo_290807
