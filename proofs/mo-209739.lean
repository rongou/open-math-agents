import OMAStatements.S_mo_209739
import Mathlib

-- Problem: mo-209739
-- Upstream: https://mathoverflow.net/questions/209739
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_209739

open scoped TensorProduct
open Algebra.TensorProduct

section

variable {k U V : Type*} [Field k]
  [CommRing U] [Algebra k U] [CommRing V] [Algebra k V]

def Separates (k U : Type*) [Field k] [CommRing U] [Algebra k U] : Prop :=
  ∀ a : U, (∀ g : U →ₐ[k] k, g a = 0) → a = 0

theorem separates_of_reduced [IsAlgClosed k] [Algebra.FiniteType k U] [IsReduced U] :
    Separates k U := by
  intro a ha
  let : IsJacobsonRing U := isJacobsonRing_of_finiteType (A := k)
  have h : a ∈ (⊥ : Ideal U).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro I hI
    have : I.IsMaximal := hI.2
    let : Field (U ⧸ I) := Ideal.Quotient.field I
    let : Module.Finite k (U ⧸ I) :=
      finite_of_finite_type_of_isJacobsonRing k (U ⧸ I)
    let f : (U ⧸ I) →ₐ[k] k := IsAlgClosed.lift
    have hf : f (Ideal.Quotient.mkₐ k I a) = 0 := ha (f.comp (Ideal.Quotient.mkₐ k I))
    have hz : Ideal.Quotient.mkₐ k I a = 0 :=
      (RingHom.injective f.toRingHom) (hf.trans (map_zero f).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  rwa [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at h

theorem separates_eq (hs : Separates k U) {a b : U}
    (h : ∀ f : U →ₐ[k] k, f a = f b) : a = b := by
  apply sub_eq_zero.mp
  apply hs
  intro f
  rw [map_sub, h f, sub_self]

theorem separates_tensor (hu : Separates k U) (hv : Separates k V)
    {z w : U ⊗[k] V}
    (h : ∀ (g : U →ₐ[k] k) (x : V →ₐ[k] k), productMap g x z = productMap g x w) :
    z = w := by
  classical
  let b := Module.Free.chooseBasis k V
  let e := TensorProduct.equivFinsuppOfBasisRight (M := U) b
  let p (g : U →ₐ[k] k) : U ⊗[k] V →ₐ[k] V :=
    productMap ((Algebra.ofId k V).comp g) (AlgHom.id k V)
  have hp (g : U →ₐ[k] k) (x : V →ₐ[k] k) :
      x.comp (p g) = productMap g x := by
    apply Algebra.TensorProduct.ext'
    intro a c
    simp [p, productMap_apply_tmul, AlgHom.commutes]
  have hpart (g : U →ₐ[k] k) : p g z = p g w := by
    apply separates_eq hv
    intro x
    exact AlgHom.congr_fun (hp g x) z |>.trans ((h g x).trans
      (AlgHom.congr_fun (hp g x) w).symm)
  have hcoord (g : U →ₐ[k] k) (t : U ⊗[k] V) (i : Module.Free.ChooseBasisIndex k V) :
      g (e t i) = b.repr (p g t) i := by
    induction t using TensorProduct.induction_on with
    | zero => simp [e]
    | tmul a c =>
      simp [e, p, productMap_apply_tmul, Algebra.smul_def, mul_comm]
      rw [mul_comm c, ← Algebra.smul_def]
      simp
    | add t s ht hs =>
      simp only [map_add, Finsupp.add_apply, ht, hs]
  apply e.injective
  ext i
  apply separates_eq hu
  intro g
  rw [hcoord, hcoord, hpart]

theorem point_tensor (f : U ⊗[k] V →ₐ[k] k) :
    productMap (f.comp includeLeft) (f.comp includeRight) = f := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [productMap_apply_tmul, AlgHom.comp_apply, includeLeft_apply, includeRight_apply]
  rw [← map_mul, tmul_mul_tmul, mul_one, one_mul]

theorem separates_tensor_all (hu : Separates k U) (hv : Separates k V) :
    Separates k (U ⊗[k] V) := by
  intro z hz
  apply separates_tensor hu hv
  intro g x
  rw [hz, map_zero]

end

end OMA.Aux_mo_209739

namespace OMA.Aux_mo_209739

open scoped TensorProduct
open Algebra.TensorProduct

section

variable {k U V B C D : Type*} [Field k]
  [CommRing U] [Algebra k U] [CommRing V] [Algebra k V]
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  [CommRing D] [Algebra k D]

theorem point_map (f : U →ₐ[k] B) (g : V →ₐ[k] C)
    (x : B →ₐ[k] k) (y : C →ₐ[k] k) :
    (productMap x y).comp (Algebra.TensorProduct.map f g) =
      productMap (x.comp f) (y.comp g) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [productMap_apply_tmul]

theorem point_assoc (g : U →ₐ[k] k) (h : V →ₐ[k] k) (x : B →ₐ[k] k) :
    (productMap g (productMap h x)).comp
      (Algebra.TensorProduct.assoc k k k U V B).toAlgHom =
    productMap (productMap g h) x := by
  apply Algebra.TensorProduct.ext'
  intro t b
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp [productMap_apply_tmul, mul_assoc]
  | add t s ht hs =>
    simp only [TensorProduct.add_tmul, map_add, ht, hs]

theorem point_lid (x : U →ₐ[k] k) :
    x.comp (Algebra.TensorProduct.lid k U).toAlgHom = productMap (AlgHom.id k k) x := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [productMap_apply_tmul, Algebra.smul_def, AlgHom.commutes]

end

end OMA.Aux_mo_209739

open scoped TensorProduct
open OMA.Aux_mo_209739 OMA.S_mo_209739 Algebra.TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_209739.main := by
  classical
  intro k H A _ _ _ _ _ _ _ _ _ _ _ _ _ m h_unit h_assoc h_regular
  have hH : Separates k H := separates_of_reduced
  have hA : Separates k A := separates_of_reduced
  choose F hF using h_regular
  let ρ : A →ₐ[k] H ⊗[k] A :=
    { toFun := F
      map_one' := by
        apply separates_tensor hH hA
        intro g x
        simp [hF]
      map_mul' := by
        intro a b
        apply separates_tensor hH hA
        intro g x
        simp [hF]
      map_zero' := by
        apply separates_tensor hH hA
        intro g x
        simp [hF]
      map_add' := by
        intro a b
        apply separates_tensor hH hA
        intro g x
        simp [hF]
      commutes' := by
        intro r
        apply separates_tensor hH hA
        intro g x
        simp [hF, AlgHom.commutes] }
  have hr (g : H →ₐ[k] k) (x : A →ₐ[k] k) :
      (productMap g x).comp ρ = m g x :=
    AlgHom.ext (hF · g x)
  refine ⟨ρ, ⟨?_, ?_⟩, hr⟩
  · apply AlgHom.ext
    intro a
    apply separates_eq hA
    intro x
    change (x.comp ((Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A)))).comp ρ a = x a
    rw [← AlgHom.comp_assoc, point_lid, point_map]
    simp only [AlgHom.id_comp, AlgHom.comp_id]
    rw [hr, h_unit]
  · apply AlgHom.ext
    intro a
    apply separates_tensor hH (separates_tensor_all hH hA)
    intro g y
    rw [← point_tensor y]
    let h := y.comp (includeLeft : H →ₐ[k] H ⊗[k] A)
    let x := y.comp (includeRight : A →ₐ[k] H ⊗[k] A)
    change ((productMap g (productMap h x)).comp
      (((Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A))).comp ρ)) a =
      ((productMap g (productMap h x)).comp
        ((Algebra.TensorProduct.map (AlgHom.id k H) ρ).comp ρ)) a
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, point_assoc, point_map]
    rw [← AlgHom.comp_assoc, point_map, AlgHom.comp_id, AlgHom.comp_id, hr]
    rw [hr h x, hr g (m h x)]
    exact AlgHom.congr_fun (h_assoc g h x) a
