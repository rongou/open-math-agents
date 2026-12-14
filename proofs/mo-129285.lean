import OMAStatements.S_mo_129285
import Mathlib

open scoped TensorProduct
open OMA.S_mo_129285
open UniversalEnvelopingAlgebra

namespace OMA.P_mo_129285

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

private def eMat : M2 := !![0, 1; 0, 0]
private def fMat : M2 := !![0, 0; 1, 0]

private def diagSubalg : Subalgebra ℚ M2 where
  carrier := { M : M2 | M 0 1 = 0 ∧ M 1 0 = 0 }
  mul_mem' := by
    intro A B hA hB
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
  one_mem' := by simp
  add_mem' := by
    intro A B hA hB
    exact ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := by simp
  algebraMap_mem' := fun r => by
    simp [Algebra.algebraMap_eq_smul_one]

private def upperStrictLie :
    letI : LieRing M2 := LieRing.ofAssociativeRing
    letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
    LieSubalgebra ℚ M2 :=
  letI : LieRing M2 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
  { carrier := { M : M2 | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 }
    add_mem' := fun {A B} hA hB =>
      ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
    zero_mem' := by simp
    smul_mem' := fun r {A} hA =>
      ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩
    lie_mem' := fun {A B} hA hB => by
      change (A * B - B * A) 0 0 = 0 ∧ (A * B - B * A) 1 0 = 0 ∧ (A * B - B * A) 1 1 = 0
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2] }

private def lowerStrictLie :
    letI : LieRing M2 := LieRing.ofAssociativeRing
    letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
    LieSubalgebra ℚ M2 :=
  letI : LieRing M2 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
  { carrier := { M : M2 | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 }
    add_mem' := fun {A B} hA hB =>
      ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
    zero_mem' := by simp
    smul_mem' := fun r {A} hA =>
      ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩
    lie_mem' := fun {A B} hA hB => by
      change (A * B - B * A) 0 0 = 0 ∧ (A * B - B * A) 0 1 = 0 ∧ (A * B - B * A) 1 1 = 0
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2] }

private def diagLie :
    letI : LieRing M2 := LieRing.ofAssociativeRing
    letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
    LieSubalgebra ℚ M2 :=
  letI : LieRing M2 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ M2 := LieAlgebra.ofAssociativeAlgebra
  { carrier := { M : M2 | M 0 1 = 0 ∧ M 1 0 = 0 }
    add_mem' := fun {A B} hA hB =>
      ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
    zero_mem' := by simp
    smul_mem' := fun r {A} hA =>
      ⟨by simp [hA.1], by simp [hA.2]⟩
    lie_mem' := fun {A B} hA hB => by
      change (A * B - B * A) 0 1 = 0 ∧ (A * B - B * A) 1 0 = 0
      refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2] }

private lemma comul_ι {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (x : L) :
    comul k L (ι k x) =
      ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x := by
  unfold comul
  simp

private lemma antipode_one {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] :
    antipode k L 1 = 1 := by
  unfold antipode antipodeAlgHomOp
  simp

private lemma antipode_ι {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (x : L) :
    antipode k L (ι k x) = -ι k x := by
  unfold antipode antipodeAlgHomOp
  simp

private lemma antipode_mul {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (a b : UniversalEnvelopingAlgebra k L) :
    antipode k L (a * b) = antipode k L b * antipode k L a := by
  unfold antipode
  simp [map_mul]

private lemma hopfCommTensor_tmul {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (a₁ a₂ b₁ b₂ : UniversalEnvelopingAlgebra k L) :
    hopfCommTensor k L (a₁ ⊗ₜ[k] a₂) (b₁ ⊗ₜ[k] b₂) =
      a₁ * b₁ * antipode k L a₂ * antipode k L b₂ := by
  unfold hopfCommTensor
  simp

private lemma hopfComm_sq_ι {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (x y : L) :
    hopfComm k L (ι k x ^ 2) (ι k y) =
      ι k x * ι k x *
          ι k y -
        ι k x * ι k y *
          ι k x -
        ι k x * ι k y *
          ι k x +
        ι k y *
          (ι k x * ι k x) := by
  set u := ι k x
  set v := ι k y
  have hcu : comul k L (u ^ 2) =
      (u * u) ⊗ₜ[k] 1 + u ⊗ₜ[k] u + u ⊗ₜ[k] u + 1 ⊗ₜ[k] (u * u) := by
    rw [sq, map_mul, comul_ι, mul_add, add_mul, add_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    abel
  have hcv : comul k L v = v ⊗ₜ[k] 1 + 1 ⊗ₜ[k] v := comul_ι y
  have hs1 : antipode k L 1 = 1 := antipode_one
  have hsu : antipode k L u = -u := antipode_ι x
  have hsv : antipode k L v = -v := antipode_ι y
  have hsuu : antipode k L (u * u) = u * u := by
    rw [antipode_mul, hsu, neg_mul_neg]
  unfold hopfComm
  rw [hcu, hcv]
  simp only [map_add, LinearMap.add_apply, hopfCommTensor_tmul, hs1, hsu, hsv, hsuu,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg]
  abel

end OMA.P_mo_129285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129285.main) := by
  intro hmain
  let _ : LieRing OMA.P_mo_129285.M2 := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ OMA.P_mo_129285.M2 := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (UniversalEnvelopingAlgebra ℚ OMA.P_mo_129285.M2) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (UniversalEnvelopingAlgebra ℚ OMA.P_mo_129285.M2) :=
    LieAlgebra.ofAssociativeAlgebra
  let A : LieSubalgebra ℚ OMA.P_mo_129285.M2 :=
    LieSubalgebra.lieSpan ℚ OMA.P_mo_129285.M2 {OMA.P_mo_129285.eMat}
  let B : LieSubalgebra ℚ OMA.P_mo_129285.M2 :=
    LieSubalgebra.lieSpan ℚ OMA.P_mo_129285.M2 {OMA.P_mo_129285.fMat}
  have hA_le : A ≤ OMA.P_mo_129285.upperStrictLie := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ rfl
    exact ⟨by simp [OMA.P_mo_129285.eMat], by simp [OMA.P_mo_129285.eMat],
      by simp [OMA.P_mo_129285.eMat]⟩
  have hB_le : B ≤ OMA.P_mo_129285.lowerStrictLie := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ rfl
    exact ⟨by simp [OMA.P_mo_129285.fMat], by simp [OMA.P_mo_129285.fMat],
      by simp [OMA.P_mo_129285.fMat]⟩
  have hComm_le : lieComm ℚ A B ≤ OMA.P_mo_129285.diagLie := by
    rw [lieComm, LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' := hA_le ha
    have hb' := hB_le hb
    change (a * b - b * a) 0 1 = 0 ∧ (a * b - b * a) 1 0 = 0
    refine ⟨?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha'.1, ha'.2.1, ha'.2.2, hb'.1, hb'.2.1, hb'.2.2]
  let ev : UniversalEnvelopingAlgebra ℚ OMA.P_mo_129285.M2 →ₐ[ℚ] OMA.P_mo_129285.M2 :=
    lift ℚ LieHom.id
  have hev_comm : ∀ u ∈ ueaSubalg ℚ (lieComm ℚ A B), ev u ∈ OMA.P_mo_129285.diagSubalg := by
    rintro _ ⟨w, rfl⟩
    let _ : LieRing OMA.P_mo_129285.diagSubalg := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ OMA.P_mo_129285.diagSubalg := LieAlgebra.ofAssociativeAlgebra
    let φ : lieComm ℚ A B →ₗ⁅ℚ⁆ OMA.P_mo_129285.diagSubalg :=
      { toFun := fun x => ⟨x.1, hComm_le x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have hfac :
        ev.comp (lift ℚ
            ((ι ℚ).comp (lieComm ℚ A B).incl)) =
          OMA.P_mo_129285.diagSubalg.val.comp (lift ℚ φ) := by
      apply hom_ext
      ext x
      simp [ev, φ]
    have hval := AlgHom.congr_fun hfac w
    simp only [AlgHom.comp_apply] at hval
    change ev ((lift ℚ
      ((ι ℚ).comp (lieComm ℚ A B).incl)) w) ∈ OMA.P_mo_129285.diagSubalg
    rw [hval]
    exact (lift ℚ φ w).2
  have he_mem : ι ℚ OMA.P_mo_129285.eMat ^ 2 ∈ ueaSubalg ℚ A := by
    let eA : A := ⟨OMA.P_mo_129285.eMat, LieSubalgebra.subset_lieSpan (Set.mem_singleton _)⟩
    refine ⟨ι ℚ eA ^ 2, ?_⟩
    simp [eA]
  have hf_mem : ι ℚ OMA.P_mo_129285.fMat ∈ ueaSubalg ℚ B := by
    let fB : B := ⟨OMA.P_mo_129285.fMat, LieSubalgebra.subset_lieSpan (Set.mem_singleton _)⟩
    refine ⟨ι ℚ fB, ?_⟩
    simp [fB]
  let z := hopfComm ℚ OMA.P_mo_129285.M2
    (ι ℚ OMA.P_mo_129285.eMat ^ 2)
    (ι ℚ OMA.P_mo_129285.fMat)
  have hz_gen :
      z ∈ hopfSubalgebraGenerated ℚ
        { x | ∃ a ∈ ueaSubalg ℚ A, ∃ b ∈ ueaSubalg ℚ B, x = hopfComm ℚ OMA.P_mo_129285.M2 a b } := by
    rw [hopfSubalgebraGenerated, Algebra.mem_sInf]
    rintro K ⟨_, hsub⟩
    exact hsub ⟨_, he_mem, _, hf_mem, rfl⟩
  have heq := hmain ℚ OMA.P_mo_129285.M2 A B
  have hz_uea : z ∈ ueaSubalg ℚ (lieComm ℚ A B) := by
    rw [heq]
    exact hz_gen
  have hz_diag : (ev z) 0 1 = 0 := (hev_comm z hz_uea).1
  have hz_val : (ev z) 0 1 = -2 := by
    dsimp only [z]
    rw [OMA.P_mo_129285.hopfComm_sq_ι]
    simp only [map_add, map_sub, map_mul, ev, lift_ι_apply,
      LieHom.id_apply]
    simp [OMA.P_mo_129285.eMat, OMA.P_mo_129285.fMat]
    norm_num
  rw [hz_val] at hz_diag
  norm_num at hz_diag
