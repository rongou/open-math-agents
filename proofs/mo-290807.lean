import OMAStatements.S_mo_290807

namespace OMA_mo_290807_proof

noncomputable def amitsurD0 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₗ[A] TensorProduct A B B where
  toFun b := TensorProduct.tmul A (1 : B) b - TensorProduct.tmul A b (1 : B)
  map_add' b₁ b₂ := by
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  map_smul' a b := by
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul, smul_sub, RingHom.id_apply]

noncomputable def mulLeftMap (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    TensorProduct A B (TensorProduct A B M) →ₗ[A] TensorProduct A B M :=
  TensorProduct.lift
    { toFun := fun w =>
        TensorProduct.lift
          { toFun := fun x =>
              { toFun := fun m => TensorProduct.tmul A (w * x) m
                map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
                map_smul' := fun a m => TensorProduct.tmul_smul _ _ _ }
            map_add' := fun x₁ x₂ => by
              ext m
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                mul_add, TensorProduct.add_tmul]
            map_smul' := fun a x => by
              ext m
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                Algebra.mul_smul_comm, TensorProduct.smul_tmul'] }
      map_add' := fun w₁ w₂ => by
        apply TensorProduct.ext'
        intro x m
        simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun a w => by
        apply TensorProduct.ext'
        intro x m
        simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul'] }

lemma homotopy_eq (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (z : TensorProduct A B (TensorProduct A B B)) :
    mulLeftMap A B (TensorProduct A B B) ((OMA.S_mo_290807.amitsurD1 A B).lTensor B z) =
      z - (amitsurD0 A B).lTensor B (mulLeftMap A B B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
    abel
  | tmul w t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
      abel
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, OMA.S_mo_290807.amitsurD1, amitsurD0, mulLeftMap,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.tmul_sub, TensorProduct.tmul_add, map_sub, map_add, mul_one]
      abel

lemma exact_amitsur (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] :
    Function.Exact (amitsurD0 A B) (OMA.S_mo_290807.amitsurD1 A B) := by
  rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact A B]
  intro z
  constructor
  · intro hz
    refine ⟨mulLeftMap A B B z, ?_⟩
    have h := homotopy_eq A B z
    rw [hz, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · rintro ⟨u, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul w b =>
      simp only [LinearMap.lTensor_tmul, amitsurD0, OMA.S_mo_290807.amitsurD1,
        LinearMap.coe_mk, AddHom.coe_mk, map_sub, TensorProduct.lift.tmul,
        TensorProduct.tmul_sub]
      abel

end OMA_mo_290807_proof

theorem OMA.solution : type_of% @OMA.S_mo_290807.main := by
  intro A B _ _ _ _ c hc
  obtain ⟨b, hb⟩ := (OMA_mo_290807_proof.exact_amitsur A B c).mp hc
  exact ⟨b, hb.symm⟩
