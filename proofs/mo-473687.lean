import OMAStatements.S_mo_473687
import Mathlib
-- Credit: @pankajarm
open TensorProduct

namespace X198w2D

open OMA.S_mo_473687

noncomputable def Phi (k H M N : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρM : H →ₗ[k] (M →ₗ[k] M)) (ρN : H →ₗ[k] (N →ₗ[k] N)) :
    TensorProduct k H H →ₗ[k] (TensorProduct k M N →ₗ[k] TensorProduct k M N) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a b => TensorProduct.map (ρM a) (ρN b))
      (fun a₁ a₂ b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.add_tmul])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.smul_tmul'])
      (fun a b₁ b₂ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_add])
      (fun c a b => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_smul]))

theorem tensorAct_eq (k H M N : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρM : H →ₗ[k] (M →ₗ[k] M)) (ρN : H →ₗ[k] (N →ₗ[k] N)) (h : H) :
    tensorAct k H M N ρM ρN h = Phi k H M N ρM ρN (Coalgebra.comul (R := k) h) := rfl

theorem Phi_tmul (k H M N : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρM : H →ₗ[k] (M →ₗ[k] M)) (ρN : H →ₗ[k] (N →ₗ[k] N)) (a b : H) :
    Phi k H M N ρM ρN (a ⊗ₜ b) = TensorProduct.map (ρM a) (ρN b) := by
  simp [Phi]

theorem Phi_mul (k H M N : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (ρM : H →ₗ[k] (M →ₗ[k] M)) (ρN : H →ₗ[k] (N →ₗ[k] N))
    (hM : ∀ a b, ρM (a * b) = (ρM a).comp (ρM b))
    (hN : ∀ a b, ρN (a * b) = (ρN a).comp (ρN b)) (c d : TensorProduct k H H) :
    Phi k H M N ρM ρN (c * d) = (Phi k H M N ρM ρN c).comp (Phi k H M N ρM ρN d) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, LinearMap.add_comp]
  | tmul a b =>
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, LinearMap.comp_add]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Phi_tmul, Phi_tmul, Phi_tmul, hM, hN,
        TensorProduct.map_comp]

theorem modRep_mul (k H M : Type) [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] (a b : H) :
    modRep k H M (a * b) = (modRep k H M a).comp (modRep k H M b) := by
  ext m
  exact mul_smul a b m

theorem modRep_one (k H M : Type) [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    modRep k H M 1 = LinearMap.id := by
  ext m
  exact one_smul H m

theorem modRep_apply (k H M : Type) [CommRing k] [Ring H] [Algebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] (a : H) (m : M) :
    modRep k H M a m = a • m := rfl

theorem ev_key (k H M : Type) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
    (f : M →ₗ[k] k) (m : M) (c : TensorProduct k H H) :
    evalMap k M (Phi k H (M →ₗ[k] k) M (dualRep k H M) (modRep k H M) c (f ⊗ₜ m)) =
      f (LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebra.antipode k) c) • m) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add, add_smul, map_add]
  | tmul a b =>
    rw [Phi_tmul, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      mul_smul]
    rfl

end X198w2D

open X198w2D in
theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨Bialgebra.counit_one, Bialgebra.counit_mul⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [tensorAct_eq, Bialgebra.comul_one, Algebra.TensorProduct.one_def, Phi_tmul,
      modRep_one, modRep_one, TensorProduct.map_id]
  · intro h₁ h₂
    rw [tensorAct_eq, tensorAct_eq, tensorAct_eq, Bialgebra.comul_mul,
      Phi_mul _ _ _ _ _ _ (modRep_mul k H M) (modRep_mul k H N)]
  · ext f m
    simp [OMA.S_mo_473687.dualRep, HopfAlgebra.antipode_one, modRep_one]
  · intro h₁ h₂
    ext f m
    simp only [OMA.S_mo_473687.dualRep, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      HopfAlgebra.antipode_mul_antidistrib, modRep_mul]
  · intro h t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    | tmul f m =>
      rw [tensorAct_eq, ev_key, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        algebraMap_smul, map_smul]
      simp [OMA.S_mo_473687.evalMap]
