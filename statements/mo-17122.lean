import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Exactness of Amitsur's complex in the presence of an `A`-linear retraction

Source: https://mathoverflow.net/questions/17122 (question body).
The question recalls the key step in the proof of exactness of the Amitsur complex
`0 → A → B → B ⊗_A B → B ⊗_A B ⊗_A B → ...`: if the structural map `A → B` admits an
`A`-linear retraction `s : B →ₗ[A] A`, then the complex is exact via an explicit
contracting homotopy.

Conventions: `A` is a `CommRing`, `B` is a `CommRing` with `Algebra A B`, and
`s : B →ₗ[A] A` satisfies `s 1 = 1` (equivalently `s (algebraMap A B a) = a` for all `a`).
The Amitsur differentials in degrees 0, 1, 2 are `eta := Algebra.linearMap A B`,
`d0 b = 1 ⊗ₜ b - b ⊗ₜ 1`, and
`d1 (b1 ⊗ₜ b2) = (1 ⊗ₜ b1) ⊗ₜ b2 - (b1 ⊗ₜ 1) ⊗ₜ b2 + (b1 ⊗ₜ b2) ⊗ₜ 1`.
We prove that `eta` is injective, `ker d0 = range eta`, and `ker d1 = range d0`.

Credit: @yhay81

Not stated: higher degrees of the Amitsur complex, reduction of the faithfully flat case
by tensoring with `B`, and the historical attribution question.
-/

open scoped TensorProduct

namespace OMA.S_mo_17122

/-- The degree-0 Amitsur differential `d0 : B →ₗ[A] B ⊗[A] B`, `b ↦ 1 ⊗ₜ b - b ⊗ₜ 1`. -/
noncomputable def d0 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₗ[A] B ⊗[A] B :=
  { toFun := fun b => (1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] (1 : B)
    map_add' := fun x y => by
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    map_smul' := fun r x => by
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub, RingHom.id_apply] }

/-- The degree-1 Amitsur differential `d1 : B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B`. -/
noncomputable def d1 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B ⊗[A] B →ₗ[A] (B ⊗[A] B) ⊗[A] B :=
  TensorProduct.lift
    { toFun := fun b1 =>
        { toFun := fun b2 =>
            ((1 : B) ⊗ₜ[A] b1) ⊗ₜ[A] b2 - (b1 ⊗ₜ[A] (1 : B)) ⊗ₜ[A] b2 +
              (b1 ⊗ₜ[A] b2) ⊗ₜ[A] (1 : B)
          map_add' := fun x y => by
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
            abel
          map_smul' := fun r x => by
            simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub,
              RingHom.id_apply] }
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun r x => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add, smul_sub] }

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (s : B →ₗ[A] A),
      s 1 = 1 →
      Function.Injective (Algebra.linearMap A B) ∧
      LinearMap.ker (d0 A B) = LinearMap.range (Algebra.linearMap A B) ∧
      LinearMap.ker (d1 A B) = LinearMap.range (d0 A B) := by
  sorry

end OMA.S_mo_17122
