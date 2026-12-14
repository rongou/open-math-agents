import OMAStatements.S_mo_391455

open scoped TensorProduct
open OMA.S_mo_391455

namespace OMA.P_mo_391455

section Helpers

variable (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

noncomputable def counitLeftAlg : H ⊗[k] H →ₐ[k] H :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))
    (AlgHom.id k H)
    (fun _ _ => Algebra.commute_algebraMap_left _ _)

noncomputable def counitRightAlg : H ⊗[k] H →ₐ[k] H :=
  Algebra.TensorProduct.lift
    (AlgHom.id k H)
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))
    (fun _ _ => Algebra.commute_algebraMap_right _ _)

noncomputable def counitPairAlg : H ⊗[k] H →ₐ[k] k :=
  Algebra.TensorProduct.lift
    (Bialgebra.counitAlgHom k H)
    (Bialgebra.counitAlgHom k H)
    (fun _ _ => Commute.all _ _)

@[simp] lemma counitLeftAlg_tmul (a b : H) :
    counitLeftAlg k H (a ⊗ₜ[k] b) = algebraMap k H (Coalgebra.counit (R := k) a) * b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

@[simp] lemma counitRightAlg_tmul (a b : H) :
    counitRightAlg k H (a ⊗ₜ[k] b) = a * algebraMap k H (Coalgebra.counit (R := k) b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

@[simp] lemma counitPairAlg_tmul (a b : H) :
    counitPairAlg k H (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) b := by
  simp [counitPairAlg]

lemma counitLeftAlg_comul (a : H) :
    counitLeftAlg k H (Coalgebra.comul (R := k) a) = a := by
  have h := Coalgebra.sum_counit_smul (Coalgebra.Repr.arbitrary k a)
  rw [← (Coalgebra.Repr.arbitrary k a).eq, map_sum]
  simpa [Algebra.smul_def] using h

lemma counitRightAlg_comul (a : H) :
    counitRightAlg k H (Coalgebra.comul (R := k) a) = a := by
  have h := congr_arg (TensorProduct.rid k H) (Coalgebra.lTensor_counit_comul (R := k) a)
  rw [← (Coalgebra.Repr.arbitrary k a).eq] at h ⊢
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, counitRightAlg_tmul,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, one_smul] at h ⊢
  exact h

lemma counitPairAlg_eq_counit_counitLeft (X : H ⊗[k] H) :
    counitPairAlg k H X = Coalgebra.counit (R := k) (counitLeftAlg k H X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Bialgebra.counit_mul, Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp [hx, hy]

lemma counitPairAlg_comul (a : H) :
    counitPairAlg k H (Coalgebra.comul (R := k) a) = Coalgebra.counit (R := k) a := by
  rw [counitPairAlg_eq_counit_counitLeft, counitLeftAlg_comul]

lemma counitLeft_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    counitLeftAlg k H R = 1 := by
  let φ : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.map (counitLeftAlg k H) (AlgHom.id k H)
  have hL : ∀ X : H ⊗[k] H,
      φ (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H)) X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change counitLeftAlg k H (Coalgebra.comul (R := k) a) ⊗ₜ[k] b = a ⊗ₜ[k] b
      rw [counitLeftAlg_comul]
    | add x y hx hy => simp [map_add, hx, hy]
  have h13 : ∀ X : H ⊗[k] H, φ (R₁₃ k H X) = (1 : H) ⊗ₜ[k] counitLeftAlg k H X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₁₃]
    | tmul a b =>
      simp only [φ, R₁₃, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.id_apply, counitLeftAlg_tmul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, smul_mul_assoc, one_mul]
    | add x y hx hy =>
      have hR13 : R₁₃ k H (x + y) = R₁₃ k H x + R₁₃ k H y := map_add _ _ _
      rw [hR13, map_add, hx, hy, map_add, TensorProduct.tmul_add]
  have h23 : ∀ X : H ⊗[k] H, φ (R₂₃ k H X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₂₃]
    | tmul a b => simp [φ, R₂₃]
    | add x y hx hy =>
      have hR23 : R₂₃ k H (x + y) = R₂₃ k H x + R₂₃ k H y := by simp only [R₂₃, map_add]
      rw [hR23, map_add, hx, hy]
  have hEq : R = ((1 : H) ⊗ₜ[k] counitLeftAlg k H R) * R := by
    calc R = φ (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H)) R) := (hL R).symm
      _ = φ (R₁₃ k H R * R₂₃ k H R) := by rw [hQT.comul_tensor_id]
      _ = φ (R₁₃ k H R) * φ (R₂₃ k H R) := map_mul φ _ _
      _ = ((1 : H) ⊗ₜ[k] counitLeftAlg k H R) * R := by rw [h13 R, h23 R]
  have hOne : (1 : H) ⊗ₜ[k] counitLeftAlg k H R = 1 := by
    have hmul := congr_arg (· * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) hEq
    simpa [mul_assoc] using hmul.symm
  have hRes := congr_arg (counitLeftAlg k H) hOne
  simpa using hRes

lemma counitRight_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    counitRightAlg k H R = 1 := by
  let φ : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.lift
      (AlgHom.id k (H ⊗[k] H))
      ((Algebra.ofId k (H ⊗[k] H)).comp (Bialgebra.counitAlgHom k H))
      (fun x y => Algebra.commute_algebraMap_right (Coalgebra.counit (R := k) y) x)
  have hφ : ∀ (z : H ⊗[k] H) (c : H),
      φ (z ⊗ₜ[k] c) = z * algebraMap k (H ⊗[k] H) (Coalgebra.counit (R := k) c) :=
    fun z c => Algebra.TensorProduct.lift_tmul _ _ _ z c
  have hL : ∀ X : H ⊗[k] H, φ ((Algebra.TensorProduct.assoc k k k H H H).symm
      (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) X)) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb := counitRightAlg_comul k H b
      rw [← (Coalgebra.Repr.arbitrary k b).eq] at hb
      rw [LinearMap.lTensor_tmul, ← (Coalgebra.Repr.arbitrary k b).eq]
      simp only [TensorProduct.tmul_sum, map_sum]
      have hterm : ∀ i,
          φ ((Algebra.TensorProduct.assoc k k k H H H).symm
            (a ⊗ₜ[k] ((Coalgebra.Repr.arbitrary k b).left i ⊗ₜ[k]
              (Coalgebra.Repr.arbitrary k b).right i))) =
          a ⊗ₜ[k] ((Coalgebra.Repr.arbitrary k b).left i *
            algebraMap k H (Coalgebra.counit (R := k) ((Coalgebra.Repr.arbitrary k b).right i))) := by
        intro i
        rw [Algebra.TensorProduct.assoc_symm_tmul, hφ, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, ← TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one]
      simp_rw [hterm]
      rw [← TensorProduct.tmul_sum]
      congr 1
      simpa [map_sum, counitRightAlg_tmul] using hb
    | add x y hx hy => simp [map_add, hx, hy]
  have h13 : ∀ X : H ⊗[k] H, φ (R₁₃ k H X) = counitRightAlg k H X ⊗ₜ[k] (1 : H) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₁₃]
    | tmul a b =>
      simp only [R₁₃, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.id_apply, hφ, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, counitRightAlg_tmul]
    | add x y hx hy =>
      have hR13 : R₁₃ k H (x + y) = R₁₃ k H x + R₁₃ k H y := map_add _ _ _
      rw [hR13, map_add, hx, hy, map_add, TensorProduct.add_tmul]
  have h12 : ∀ X : H ⊗[k] H, φ (R₁₂ k H X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₁₂]
    | tmul a b =>
      simp only [R₁₂, Algebra.TensorProduct.includeLeft_apply, hφ, Bialgebra.counit_one,
        map_one, mul_one]
    | add x y hx hy =>
      have hR12 : R₁₂ k H (x + y) = R₁₂ k H x + R₁₂ k H y := map_add _ _ _
      rw [hR12, map_add, hx, hy]
  have hEq : R = (counitRightAlg k H R ⊗ₜ[k] (1 : H)) * R := by
    calc R = φ ((Algebra.TensorProduct.assoc k k k H H H).symm
            (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) R)) := (hL R).symm
      _ = φ (R₁₃ k H R * R₁₂ k H R) := by rw [hQT.id_tensor_comul]
      _ = φ (R₁₃ k H R) * φ (R₁₂ k H R) := map_mul φ _ _
      _ = (counitRightAlg k H R ⊗ₜ[k] (1 : H)) * R := by rw [h13 R, h12 R]
  have hOne : counitRightAlg k H R ⊗ₜ[k] (1 : H) = 1 := by
    have hmul := congr_arg (· * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) hEq
    simpa [mul_assoc] using hmul.symm
  have hRes := congr_arg (counitRightAlg k H) hOne
  simpa using hRes

lemma counitPair_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    counitPairAlg k H R = 1 := by
  rw [counitPairAlg_eq_counit_counitLeft, counitLeft_R k H hQT, Bialgebra.counit_one]

lemma counitPair_R₂₁ {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    counitPairAlg k H (R₂₁ k H R) = 1 := by
  have hcomm : ∀ X : H ⊗[k] H, counitPairAlg k H (R₂₁ k H X) = counitPairAlg k H X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₂₁]
    | tmul a b => simp [R₂₁, mul_comm]
    | add x y hx hy =>
      have hR21 : R₂₁ k H (x + y) = R₂₁ k H x + R₂₁ k H y := map_add _ _ _
      rw [hR21, map_add, map_add, hx, hy]
  rw [hcomm, counitPair_R k H hQT]

lemma antipode_rTensor_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    (HopfAlgebra.antipode k).rTensor H R = (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  let ψ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H
  have hL : ψ (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H)) R) = 1 := by
    have h1 : ∀ X : H ⊗[k] H,
        ψ (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H)) X) =
          (1 : H) ⊗ₜ[k] counitLeftAlg k H X := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [ψ, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          HopfAlgebra.mul_antipode_rTensor_comul_apply, counitLeftAlg_tmul,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_mul_assoc, one_mul]
      | add x y hx hy => simp [map_add, TensorProduct.tmul_add, hx, hy]
    rw [h1, counitLeft_R k H hQT, Algebra.TensorProduct.one_def]
  have hR : ∀ X Y : H ⊗[k] H,
      ψ (R₁₃ k H X * R₂₃ k H Y) = (HopfAlgebra.antipode k).rTensor H X * Y := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp [R₁₃]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp [R₂₃]
      | tmul c d =>
        simp [ψ, R₁₃, R₂₃, Algebra.TensorProduct.tmul_mul_tmul]
      | add y1 y2 hy1 hy2 =>
        have hR23 : R₂₃ k H (y1 + y2) = R₂₃ k H y1 + R₂₃ k H y2 := by simp only [R₂₃, map_add]
        rw [hR23, mul_add, map_add, hy1, hy2, mul_add]
    | add x1 x2 hx1 hx2 =>
      have hR13 : R₁₃ k H (x1 + x2) = R₁₃ k H x1 + R₁₃ k H x2 := map_add _ _ _
      rw [hR13, add_mul, map_add, hx1, hx2, map_add, add_mul]
  have hProd : (HopfAlgebra.antipode k).rTensor H R * R = 1 := by
    rw [← hR R R, ← hQT.comul_tensor_id, hL]
  have hmul := congr_arg (· * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) hProd
  simpa [mul_assoc] using hmul

lemma antipode_lTensor_Rinv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    (HopfAlgebra.antipode k).lTensor H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = R := by
  let ψ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).lTensor H ∘ₗ
      (Algebra.TensorProduct.assoc k k k H H H).toLinearMap
  have hL : ψ ((Algebra.TensorProduct.assoc k k k H H H).symm
      (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) R)) = 1 := by
    have h1 : ∀ X : H ⊗[k] H,
        ψ ((Algebra.TensorProduct.assoc k k k H H H).symm
          (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) X)) =
          counitRightAlg k H X ⊗ₜ[k] (1 : H) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [ψ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
          LinearMap.lTensor_tmul, HopfAlgebra.mul_antipode_rTensor_comul_apply, counitRightAlg_tmul,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          mul_smul_comm, mul_one]
      | add x y hx hy => simp [map_add, TensorProduct.add_tmul, hx, hy]
    rw [h1, counitRight_R k H hQT, Algebra.TensorProduct.one_def]
  let idOp : H ⊗[k] H ≃ₗ[k] H ⊗[k] Hᵐᵒᵖ :=
    TensorProduct.congr (LinearEquiv.refl k H) (MulOpposite.opLinearEquiv k)
  let ι : H ⊗[k] H →ₐ[k] H ⊗[k] Hᵐᵒᵖ :=
    Algebra.TensorProduct.map (AlgHom.id k H) (HopfAlgebra.antipodeAlgHomOp k H)
  have hR : ∀ X Y : H ⊗[k] H,
      idOp (ψ (R₁₃ k H X * R₁₂ k H Y)) = idOp X * ι Y := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp [R₁₃]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp [R₁₂]
      | tmul c d =>
        simp [ψ, R₁₃, R₁₂, idOp, ι, Algebra.TensorProduct.tmul_mul_tmul, MulOpposite.op_mul]
      | add y1 y2 hy1 hy2 =>
        have hR12 : R₁₂ k H (y1 + y2) = R₁₂ k H y1 + R₁₂ k H y2 := map_add _ _ _
        rw [hR12, mul_add, map_add, map_add, hy1, hy2, map_add, mul_add]
    | add x1 x2 hx1 hx2 =>
      have hR13 : R₁₃ k H (x1 + x2) = R₁₃ k H x1 + R₁₃ k H x2 := map_add _ _ _
      rw [hR13, add_mul, map_add, map_add, hx1, hx2, map_add, add_mul]
  have hProd : idOp R * ι R = 1 := by
    have h1 := congr_arg idOp hL
    rw [hQT.id_tensor_comul, hR] at h1
    simpa [idOp, Algebra.TensorProduct.one_def] using h1
  have hInv : ι R * ι (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
    have hRRinv : R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
      simpa using hQT.isUnit_R.unit.mul_inv
    rw [← map_mul, hRRinv, map_one]
  have hEq : idOp R = ι (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
    calc idOp R = idOp R * 1 := (mul_one _).symm
      _ = idOp R * (ι R * ι (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) := by rw [hInv]
      _ = (idOp R * ι R) * ι (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by rw [mul_assoc]
      _ = ι (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by rw [hProd, one_mul]
  have hι : ∀ X : H ⊗[k] H, ι X = idOp ((HopfAlgebra.antipode k).lTensor H X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ι, idOp]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hι] at hEq
  exact (idOp.injective hEq).symm

lemma antipode_map_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) R = R := by
  have hcomp : TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) =
      (HopfAlgebra.antipode k).lTensor H ∘ₗ (HopfAlgebra.antipode k).rTensor H := by
    ext a b; simp
  rw [hcomp, LinearMap.comp_apply, antipode_rTensor_R k H hQT, antipode_lTensor_Rinv k H hQT]

lemma antipode_map_mul (X Y : H ⊗[k] H) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (X * Y) =
      TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) Y *
        TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib]
    | add y1 y2 hy1 hy2 => simp [mul_add, add_mul, map_add, hy1, hy2]
  | add x1 x2 hx1 hx2 => simp [add_mul, mul_add, map_add, hx1, hx2]

lemma antipode_map_Rinv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
      (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val =
      (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  have hProd : TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
      (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val * R = 1 := by
    have hRRinv : R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
      simpa using hQT.isUnit_R.unit.mul_inv
    conv_lhs => arg 2; rw [← antipode_map_R k H hQT]
    rw [← antipode_map_mul, hRRinv]
    simp [Algebra.TensorProduct.one_def]
  have hmul := congr_arg (· * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) hProd
  simpa [mul_assoc] using hmul

lemma counit_drinfeldU {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    Coalgebra.counit (R := k) (drinfeldU (k := k) R) = 1 := by
  have h1 : ∀ X : H ⊗[k] H,
      Coalgebra.counit (R := k)
        (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (R₂₁ k H X))) =
        counitPairAlg k H X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₂₁]
    | tmul a b => simp [R₂₁, Bialgebra.counit_mul, mul_comm]
    | add x y hx hy =>
      have hR21 : R₂₁ k H (x + y) = R₂₁ k H x + R₂₁ k H y := map_add _ _ _
      rw [hR21, map_add, map_add, map_add, hx, hy, map_add]
  exact (h1 R).trans (counitPair_R k H hQT)

lemma antipode_sq_mul_u {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) (h : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k h) * drinfeldU (k := k) R =
      drinfeldU (k := k) R * h := by
  let S := HopfAlgebra.antipode k (A := H)
  let θ₁ : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (S.rTensor H) ∘ₗ (TensorProduct.comm k H H).toLinearMap
  let θ : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
    LinearMap.mul' k H ∘ₗ ((S ∘ₗ S).rTensor H) ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      (θ₁.rTensor H)
  have hθ : ∀ a b c : H, θ ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = S (S c) * (S b * a) := by
    intro a b c
    simp [θ, θ₁]
  have hLR : R₁₂ k H R * LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
        (Coalgebra.comul (R := k) h) =
      LinearMap.rTensor H (Algebra.TensorProduct.comm k H H).toLinearMap
        (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
          (Coalgebra.comul (R := k) h)) * R₁₂ k H R := by
    rw [← (Coalgebra.Repr.arbitrary k h).eq]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.rTensor_tmul, R₁₂, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [hQT.mul_comul_eq]
    rfl
  have hL_eval : θ (R₁₂ k H R * LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
      (Coalgebra.comul (R := k) h)) = drinfeldU (k := k) R * h := by
    rw [← Coalgebra.coassoc_symm_apply h]
    have hstep : ∀ X : H ⊗[k] H,
        θ (R₁₂ k H X * (TensorProduct.assoc k H H H).symm
          (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H)) (Coalgebra.comul (R := k) h))) =
        LinearMap.mul' k H (S.rTensor H (R₂₁ k H X)) * h := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp [R₁₂, R₂₁]
      | tmul a b =>
        rw [← (Coalgebra.Repr.arbitrary k h).eq]
        simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
        have hsum : ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
            θ (R₁₂ k H (a ⊗ₜ[k] b) *
              (TensorProduct.assoc k H H H).symm
                (LinearMap.lTensor H (Coalgebra.comul (R := k) (A := H))
                  ((Coalgebra.Repr.arbitrary k h).left i ⊗ₜ[k]
                    (Coalgebra.Repr.arbitrary k h).right i))) =
            ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
              (S b * a) * (Coalgebra.counit (R := k) ((Coalgebra.Repr.arbitrary k h).right i) •
                (Coalgebra.Repr.arbitrary k h).left i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          set x := (Coalgebra.Repr.arbitrary k h).left i
          set y := (Coalgebra.Repr.arbitrary k h).right i
          rw [LinearMap.lTensor_tmul, ← (Coalgebra.Repr.arbitrary k y).eq]
          simp only [TensorProduct.tmul_sum, map_sum, Finset.mul_sum,
            TensorProduct.assoc_symm_tmul, R₁₂, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, hθ]
          have hterm : ∀ j,
              S (S ((Coalgebra.Repr.arbitrary k y).right j)) *
                (S (b * (Coalgebra.Repr.arbitrary k y).left j) * (a * x)) =
              S ((Coalgebra.Repr.arbitrary k y).left j *
                S ((Coalgebra.Repr.arbitrary k y).right j)) * ((S b * a) * x) := by
            intro j
            simp only [S, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
          simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
          dsimp only [S]
          rw [HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (Coalgebra.Repr.arbitrary k y),
            Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
            smul_mul_assoc, one_mul, mul_smul_comm]
        rw [hsum, ← Finset.mul_sum]
        have hc := counitRightAlg_comul k H h
        rw [← (Coalgebra.Repr.arbitrary k h).eq, map_sum] at hc
        have hc' : ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
            Coalgebra.counit (R := k) ((Coalgebra.Repr.arbitrary k h).right i) •
              (Coalgebra.Repr.arbitrary k h).left i = h := by
          simpa [Algebra.smul_def, Algebra.commutes] using hc
        rw [hc']
        simp [R₂₁]
      | add x1 x2 hx1 hx2 =>
        have hR12 : R₁₂ k H (x1 + x2) = R₁₂ k H x1 + R₁₂ k H x2 := map_add _ _ _
        have hR21 : R₂₁ k H (x1 + x2) = R₂₁ k H x1 + R₂₁ k H x2 := map_add _ _ _
        rw [hR12, add_mul, map_add, hx1, hx2, hR21, map_add, map_add, add_mul]
    exact hstep R
  have hR_eval : θ (LinearMap.rTensor H (Algebra.TensorProduct.comm k H H).toLinearMap
      (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
        (Coalgebra.comul (R := k) h)) * R₁₂ k H R) =
      S (S h) * drinfeldU (k := k) R := by
    have hstep : ∀ X : H ⊗[k] H,
        θ (LinearMap.rTensor H (Algebra.TensorProduct.comm k H H).toLinearMap
          (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
            (Coalgebra.comul (R := k) h)) * R₁₂ k H X) =
        S (S h) * LinearMap.mul' k H (S.rTensor H (R₂₁ k H X)) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp [R₁₂, R₂₁]
      | tmul a b =>
        rw [← (Coalgebra.Repr.arbitrary k h).eq]
        simp only [map_sum, Finset.sum_mul]
        have hsum : ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
            θ (LinearMap.rTensor H (Algebra.TensorProduct.comm k H H).toLinearMap
              (LinearMap.rTensor H (Coalgebra.comul (R := k) (A := H))
                ((Coalgebra.Repr.arbitrary k h).left i ⊗ₜ[k]
                  (Coalgebra.Repr.arbitrary k h).right i)) *
              R₁₂ k H (a ⊗ₜ[k] b)) =
            ∑ i ∈ (Coalgebra.Repr.arbitrary k h).index,
              S (S (Coalgebra.counit (R := k) ((Coalgebra.Repr.arbitrary k h).left i) •
                (Coalgebra.Repr.arbitrary k h).right i)) * (S b * a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          set x := (Coalgebra.Repr.arbitrary k h).left i
          set y := (Coalgebra.Repr.arbitrary k h).right i
          rw [LinearMap.rTensor_tmul, ← (Coalgebra.Repr.arbitrary k x).eq]
          simp only [TensorProduct.sum_tmul, map_sum, Finset.sum_mul,
            LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply,
            Algebra.TensorProduct.comm_tmul, R₁₂, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, hθ]
          have hterm : ∀ j,
              S (S y) * (S ((Coalgebra.Repr.arbitrary k x).left j * b) *
                ((Coalgebra.Repr.arbitrary k x).right j * a)) =
              S (S y) * S b * (S ((Coalgebra.Repr.arbitrary k x).left j) *
                (Coalgebra.Repr.arbitrary k x).right j) * a := by
            intro j
            simp only [S, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
          simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [S]
          rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (Coalgebra.Repr.arbitrary k x),
            Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
            map_smul, map_smul, smul_mul_assoc, mul_assoc]
        rw [hsum, ← Finset.sum_mul, ← map_sum, ← map_sum, Coalgebra.sum_counit_smul]
        simp [R₂₁]
      | add x1 x2 hx1 hx2 =>
        have hR12 : R₁₂ k H (x1 + x2) = R₁₂ k H x1 + R₁₂ k H x2 := map_add _ _ _
        have hR21 : R₂₁ k H (x1 + x2) = R₂₁ k H x1 + R₂₁ k H x2 := map_add _ _ _
        rw [hR12, mul_add, map_add, hx1, hx2, hR21, map_add, map_add, mul_add]
    exact hstep R
  rw [← hR_eval, ← hL_eval, hLR]

noncomputable def drinfeldW {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) : H :=
  LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H
    (R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val))

lemma u_mul_w {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldU (k := k) R * drinfeldW k H hQT = 1 := by
  let S := HopfAlgebra.antipode k (A := H)
  have hstep : ∀ X : H ⊗[k] H,
      drinfeldU (k := k) R * LinearMap.mul' k H (S.lTensor H (R₂₁ k H X)) =
      LinearMap.mul' k H (S.rTensor H (R₂₁ k H (R * TensorProduct.map S S X))) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₂₁]
    | tmul x y =>
      simp only [R₂₁, Algebra.TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, TensorProduct.map_tmul]
      rw [← mul_assoc, ← antipode_sq_mul_u k H hQT y]
      have hinner : ∀ Y : H ⊗[k] H,
          S (S y) * LinearMap.mul' k H (S.rTensor H (R₂₁ k H Y)) * S x =
          LinearMap.mul' k H (S.rTensor H (R₂₁ k H (Y * (S x ⊗ₜ[k] S y)))) := by
        intro Y
        induction Y using TensorProduct.induction_on with
        | zero => simp [R₂₁]
        | tmul a b =>
          simp only [R₂₁, Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
            S, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
        | add y1 y2 hy1 hy2 =>
          have hR21 : ∀ u v : H ⊗[k] H, R₂₁ k H (u + v) = R₂₁ k H u + R₂₁ k H v :=
            fun _ _ => map_add _ _ _
          rw [hR21, map_add, map_add, mul_add, add_mul, hy1, hy2, add_mul, hR21, map_add, map_add]
      exact hinner R
    | add x1 x2 hx1 hx2 =>
      have hR21 : ∀ u v : H ⊗[k] H, R₂₁ k H (u + v) = R₂₁ k H u + R₂₁ k H v :=
        fun _ _ => map_add _ _ _
      rw [hR21, map_add, map_add, mul_add, hx1, hx2, map_add, mul_add, hR21, map_add, map_add]
  have hRRinv : R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
    simpa using hQT.isUnit_R.unit.mul_inv
  rw [drinfeldW, hstep, antipode_map_Rinv k H hQT, hRRinv]
  simp [S, R₂₁, Algebra.TensorProduct.one_def]

lemma antipode_sq_w {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT)) = drinfeldW k H hQT := by
  have h1 : HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT)) *
      drinfeldU (k := k) R = 1 := by
    rw [antipode_sq_mul_u k H hQT, u_mul_w k H hQT]
  calc HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT))
      = HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT)) * 1 := (mul_one _).symm
    _ = HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT)) *
          (drinfeldU (k := k) R * drinfeldW k H hQT) := by rw [u_mul_w k H hQT]
    _ = (HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldW k H hQT)) *
          drinfeldU (k := k) R) * drinfeldW k H hQT := by rw [mul_assoc]
    _ = drinfeldW k H hQT := by rw [h1, one_mul]

lemma w_mul_u {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldW k H hQT * drinfeldU (k := k) R = 1 := by
  rw [← antipode_sq_w k H hQT, antipode_sq_mul_u k H hQT, u_mul_w k H hQT]

lemma antipode_sq_u {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (drinfeldU (k := k) R)) =
      drinfeldU (k := k) R := by
  have h1 := antipode_sq_mul_u k H hQT (drinfeldU (k := k) R)
  have h2 := congr_arg (· * drinfeldW k H hQT) h1
  simpa [mul_assoc, u_mul_w k H hQT] using h2

lemma mul_w_eq_w_mul_antipode_sq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) (h : H) :
    h * drinfeldW k H hQT =
      drinfeldW k H hQT * HopfAlgebra.antipode k (HopfAlgebra.antipode k h) := by
  calc h * drinfeldW k H hQT
      = 1 * (h * drinfeldW k H hQT) := (one_mul _).symm
    _ = (drinfeldW k H hQT * drinfeldU (k := k) R) * (h * drinfeldW k H hQT) := by
        rw [w_mul_u k H hQT]
    _ = drinfeldW k H hQT * (drinfeldU (k := k) R * h) * drinfeldW k H hQT := by
        simp only [mul_assoc]
    _ = drinfeldW k H hQT *
          (HopfAlgebra.antipode k (HopfAlgebra.antipode k h) * drinfeldU (k := k) R) *
          drinfeldW k H hQT := by rw [← antipode_sq_mul_u k H hQT]
    _ = drinfeldW k H hQT * HopfAlgebra.antipode k (HopfAlgebra.antipode k h) *
          (drinfeldU (k := k) R * drinfeldW k H hQT) := by simp only [mul_assoc]
    _ = drinfeldW k H hQT * HopfAlgebra.antipode k (HopfAlgebra.antipode k h) := by
        rw [u_mul_w k H hQT, mul_one]

lemma comm_u_antipode_w {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldW k H hQT) =
      HopfAlgebra.antipode k (drinfeldW k H hQT) * drinfeldU (k := k) R := by
  have h := antipode_sq_mul_u k H hQT (HopfAlgebra.antipode k (drinfeldW k H hQT))
  rw [antipode_sq_w k H hQT] at h
  exact h.symm

lemma comm_antipode_u_w {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    HopfAlgebra.antipode k (drinfeldU (k := k) R) * drinfeldW k H hQT =
      drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldU (k := k) R) := by
  have h := mul_w_eq_w_mul_antipode_sq k H hQT (HopfAlgebra.antipode k (drinfeldU (k := k) R))
  rw [antipode_sq_u k H hQT] at h
  exact h

lemma antipode_w_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    HopfAlgebra.antipode k (drinfeldW k H hQT) =
      LinearMap.mul' k H
        (((HopfAlgebra.antipode k).comp (HopfAlgebra.antipode k)).rTensor H R) := by
  let S := HopfAlgebra.antipode k (A := H)
  have h1 : ∀ X : H ⊗[k] H,
      S (LinearMap.mul' k H (S.lTensor H (R₂₁ k H (S.rTensor H X)))) =
      LinearMap.mul' k H ((S.comp S).rTensor H (TensorProduct.map S S X)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp [R₂₁]
    | tmul a b =>
      simp only [R₂₁, LinearMap.rTensor_tmul, Algebra.TensorProduct.comm_tmul,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, TensorProduct.map_tmul,
        LinearMap.comp_apply, S, HopfAlgebra.antipode_mul_antidistrib]
    | add x y hx hy =>
      have hR21 : R₂₁ k H (S.rTensor H (x + y)) =
          R₂₁ k H (S.rTensor H x) + R₂₁ k H (S.rTensor H y) := by
        rw [map_add, R₂₁, map_add]; rfl
      rw [hR21, map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  rw [drinfeldW, ← antipode_rTensor_R k H hQT, h1 R, antipode_map_R k H hQT]

lemma R21_R12_inv_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    (((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).unit⁻¹ :
      (H ⊗[k] H)ˣ).val =
      (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val *
        R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  set uProd := ((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).unit
  have hVal : uProd.val = R₂₁ k H R * R := rfl
  have hRRinv : R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
    simpa using hQT.isUnit_R.unit.mul_inv
  have hProd : uProd.val *
      ((hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val *
        R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) = 1 := by
    rw [hVal]
    calc R₂₁ k H R * R * ((hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val *
            R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val)
        = R₂₁ k H R * (R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) *
            R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by simp only [mul_assoc]
      _ = R₂₁ k H R * R₂₁ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
          rw [hRRinv, mul_one]
      _ = R₂₁ k H (R * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val) := by
          rw [R₂₁, R₂₁, R₂₁, ← map_mul]
      _ = 1 := by rw [hRRinv, R₂₁, map_one]
  have hmul := congr_arg ((uProd⁻¹ : (H ⊗[k] H)ˣ).val * ·) hProd
  simpa [← mul_assoc] using hmul.symm

lemma mul_antipode_rTensor_R21_R12_inv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H
      (((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).unit⁻¹ :
        (H ⊗[k] H)ˣ).val) =
      drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT) := by
  let S := HopfAlgebra.antipode k (A := H)
  rw [R21_R12_inv_eq k H hQT, ← antipode_rTensor_R k H hQT]
  have hstep1 : ∀ A B : H ⊗[k] H,
      LinearMap.mul' k H (S.rTensor H (S.rTensor H A * R₂₁ k H (S.rTensor H B))) =
      LinearMap.mul' k H
        ((LinearMap.mulRight k (LinearMap.mul' k H ((S.comp S).rTensor H A))).rTensor H
          (TensorProduct.map S S (R₂₁ k H B))) := by
    intro A B
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction B using TensorProduct.induction_on with
      | zero => simp [R₂₁]
      | tmul c d =>
        simp only [R₂₁, LinearMap.rTensor_tmul, Algebra.TensorProduct.comm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, TensorProduct.map_tmul,
          LinearMap.mulRight_apply, LinearMap.comp_apply, S,
          HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
      | add b1 b2 hb1 hb2 =>
        have hR21 : R₂₁ k H (b1 + b2) = R₂₁ k H b1 + R₂₁ k H b2 := map_add _ _ _
        have hR21S : R₂₁ k H (S.rTensor H (b1 + b2)) =
            R₂₁ k H (S.rTensor H b1) + R₂₁ k H (S.rTensor H b2) := by
          rw [map_add, R₂₁, map_add]; rfl
        rw [hR21S, mul_add, map_add, map_add, hb1, hb2, hR21, map_add, map_add, map_add]
    | add a1 a2 ha1 ha2 =>
      have hlin : LinearMap.mulRight k
          (LinearMap.mul' k H ((S.comp S).rTensor H (a1 + a2))) =
        LinearMap.mulRight k (LinearMap.mul' k H ((S.comp S).rTensor H a1)) +
          LinearMap.mulRight k (LinearMap.mul' k H ((S.comp S).rTensor H a2)) := by
        ext x; simp [map_add, mul_add]
      rw [map_add, add_mul, map_add, map_add, ha1, ha2, hlin, LinearMap.rTensor_add,
        LinearMap.add_apply, map_add]
  rw [hstep1 R R, ← antipode_w_eq k H hQT]
  have hstep2 : ∀ B : H ⊗[k] H,
      LinearMap.mul' k H
        ((LinearMap.mulRight k (S (drinfeldW k H hQT))).rTensor H
          (TensorProduct.map S S (R₂₁ k H B))) =
      S (drinfeldW k H hQT * LinearMap.mul' k H ((S.comp S).rTensor H B)) := by
    intro B
    induction B using TensorProduct.induction_on with
    | zero => simp [R₂₁]
    | tmul c d =>
      simp only [R₂₁, Algebra.TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul, LinearMap.mulRight_apply, LinearMap.mul'_apply,
        LinearMap.comp_apply]
      rw [← mul_assoc, ← mul_w_eq_w_mul_antipode_sq k H hQT c,
        HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    | add b1 b2 hb1 hb2 =>
      have hR21 : R₂₁ k H (b1 + b2) = R₂₁ k H b1 + R₂₁ k H b2 := map_add _ _ _
      rw [hR21, map_add, map_add, map_add, hb1, hb2, map_add, map_add, mul_add, map_add]
  rw [hstep2 R, ← antipode_w_eq k H hQT, HopfAlgebra.antipode_mul_antidistrib,
    antipode_sq_w k H hQT]

lemma X_mul_u_Su {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT)) *
      (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R)) = 1 := by
  calc (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT)) *
        (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R))
      = drinfeldW k H hQT *
          (HopfAlgebra.antipode k (drinfeldW k H hQT) * drinfeldU (k := k) R) *
          HopfAlgebra.antipode k (drinfeldU (k := k) R) := by simp only [mul_assoc]
    _ = drinfeldW k H hQT *
          (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldW k H hQT)) *
          HopfAlgebra.antipode k (drinfeldU (k := k) R) := by rw [← comm_u_antipode_w k H hQT]
    _ = (drinfeldW k H hQT * drinfeldU (k := k) R) *
          (HopfAlgebra.antipode k (drinfeldW k H hQT) *
            HopfAlgebra.antipode k (drinfeldU (k := k) R)) := by simp only [mul_assoc]
    _ = HopfAlgebra.antipode k (drinfeldU (k := k) R * drinfeldW k H hQT) := by
        rw [w_mul_u k H hQT, one_mul, ← HopfAlgebra.antipode_mul_antidistrib]
    _ = 1 := by rw [u_mul_w k H hQT, HopfAlgebra.antipode_one]

lemma u_Su_mul_X {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R)) *
      (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT)) = 1 := by
  calc (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R)) *
        (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT))
      = drinfeldU (k := k) R *
          (HopfAlgebra.antipode k (drinfeldU (k := k) R) * drinfeldW k H hQT) *
          HopfAlgebra.antipode k (drinfeldW k H hQT) := by simp only [mul_assoc]
    _ = drinfeldU (k := k) R *
          (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldU (k := k) R)) *
          HopfAlgebra.antipode k (drinfeldW k H hQT) := by rw [comm_antipode_u_w k H hQT]
    _ = (drinfeldU (k := k) R * drinfeldW k H hQT) *
          (HopfAlgebra.antipode k (drinfeldU (k := k) R) *
            HopfAlgebra.antipode k (drinfeldW k H hQT)) := by simp only [mul_assoc]
    _ = HopfAlgebra.antipode k (drinfeldW k H hQT * drinfeldU (k := k) R) := by
        rw [u_mul_w k H hQT, one_mul, ← HopfAlgebra.antipode_mul_antidistrib]
    _ = 1 := by rw [w_mul_u k H hQT, HopfAlgebra.antipode_one]

lemma mul_antipode_rTensor_mul_tmul (Y : H ⊗[k] H) (v : H) :
    LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (Y * (v ⊗ₜ[k] v))) =
      HopfAlgebra.antipode k v *
        LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H Y) * v := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
  | add y1 y2 hy1 hy2 => simp [add_mul, mul_add, map_add, hy1, hy2]

lemma master_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R)
    (v : H) (hv_central : ∀ h : H, v * h = h * v) (h2 : Ax2 hQT v) :
    HopfAlgebra.antipode k v * v =
      algebraMap k H (Coalgebra.counit (R := k) v) *
        (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R)) := by
  have h := congr_arg (fun t => LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H t)) h2
  rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, mul_antipode_rTensor_mul_tmul,
    mul_antipode_rTensor_R21_R12_inv k H hQT] at h
  have h' : algebraMap k H (Coalgebra.counit (R := k) v) =
      HopfAlgebra.antipode k v * v *
        (drinfeldW k H hQT * HopfAlgebra.antipode k (drinfeldW k H hQT)) := by
    rw [h, mul_assoc, ← hv_central _, ← mul_assoc]
  have hmul := congr_arg
    (· * (drinfeldU (k := k) R * HopfAlgebra.antipode k (drinfeldU (k := k) R))) h'
  simpa [mul_assoc, X_mul_u_Su k H hQT] using hmul.symm

lemma counit_sq_eq_counit {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R)
    (v : H) (h2 : Ax2 hQT v) :
    Coalgebra.counit (R := k) v =
      Coalgebra.counit (R := k) v * Coalgebra.counit (R := k) v := by
  have h := congr_arg (counitPairAlg k H) h2
  rw [counitPairAlg_comul, map_mul, counitPairAlg_tmul] at h
  set uProd := ((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).unit
  have huProd : counitPairAlg k H uProd.val = 1 := by
    change counitPairAlg k H (R₂₁ k H R * R) = 1
    rw [map_mul, counitPair_R₂₁ k H hQT, counitPair_R k H hQT, mul_one]
  have huInv : counitPairAlg k H (uProd⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
    have hmul : counitPairAlg k H uProd.val * counitPairAlg k H (uProd⁻¹ : (H ⊗[k] H)ˣ).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [huProd, one_mul] at hmul
  rw [huInv, one_mul] at h
  exact h

end Helpers

end OMA.P_mo_391455

theorem OMA.solution : type_of% @OMA.S_mo_391455.main := by
  intro k H _ _ _ R hQT v hv_central
  constructor
  · rintro ⟨h1, h2⟩
    have hε_idem := OMA.P_mo_391455.counit_sq_eq_counit k H hQT v h2
    have hε_sq : Coalgebra.counit (R := k) v * Coalgebra.counit (R := k) v = 1 := by
      have h := congr_arg (Coalgebra.counit (R := k)) h1
      simpa [sq, Bialgebra.counit_mul, OMA.P_mo_391455.counit_drinfeldU k H hQT] using h
    have hε : Coalgebra.counit (R := k) v = 1 := hε_idem.trans hε_sq
    have hm := OMA.P_mo_391455.master_eq k H hQT v hv_central h2
    rw [hε, map_one, one_mul, ← h1, sq] at hm
    have hv_inv : v * (v * (OMA.P_mo_391455.drinfeldW k H hQT *
        HopfAlgebra.antipode k (OMA.P_mo_391455.drinfeldW k H hQT))) = 1 := by
      rw [← mul_assoc, ← sq, h1, OMA.P_mo_391455.u_Su_mul_X k H hQT]
    calc HopfAlgebra.antipode k v
        = HopfAlgebra.antipode k v * 1 := (mul_one _).symm
      _ = HopfAlgebra.antipode k v * (v * (v * (OMA.P_mo_391455.drinfeldW k H hQT *
            HopfAlgebra.antipode k (OMA.P_mo_391455.drinfeldW k H hQT)))) := by rw [hv_inv]
      _ = (HopfAlgebra.antipode k v * v) * (v * (OMA.P_mo_391455.drinfeldW k H hQT *
            HopfAlgebra.antipode k (OMA.P_mo_391455.drinfeldW k H hQT))) := by rw [mul_assoc]
      _ = (v * v) * (v * (OMA.P_mo_391455.drinfeldW k H hQT *
            HopfAlgebra.antipode k (OMA.P_mo_391455.drinfeldW k H hQT))) := by rw [hm]
      _ = v * (v * (v * (OMA.P_mo_391455.drinfeldW k H hQT *
            HopfAlgebra.antipode k (OMA.P_mo_391455.drinfeldW k H hQT)))) := by rw [mul_assoc]
      _ = v := by rw [hv_inv, mul_one]
  · rintro ⟨h2, h3, h4⟩
    have hm := OMA.P_mo_391455.master_eq k H hQT v hv_central h2
    rw [h3, map_one, one_mul, h4, ← sq] at hm
    exact hm
