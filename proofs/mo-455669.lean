import OMAStatements.S_mo_455669

namespace OMA.P_mo_455669

open OMA.S_mo_455669
open scoped TensorProduct

section JimboYBE

private lemma jimboR12_mul_R13 {k : Type*} [Field k] (q : k)
    (i1 i2 i3 k1 k2 k3 : Fin 2) :
    (jimboR12 k q * jimboR13 k q) (i1, i2, i3) (k1, k2, k3) =
      ∑ a : Fin 2, jimboR k q (i1, i2) (a, k2) * jimboR k q (a, i3) (k1, k3) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, jimboR12, jimboR13]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single k2]
  · rw [Finset.sum_eq_single i3]
    · simp
    · intro c _ hc
      simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ i3) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ k2) h

private lemma jimboR23_mul_R13 {k : Type*} [Field k] (q : k)
    (i1 i2 i3 k1 k2 k3 : Fin 2) :
    (jimboR23 k q * jimboR13 k q) (i1, i2, i3) (k1, k2, k3) =
      ∑ c : Fin 2, jimboR k q (i2, i3) (k2, c) * jimboR k q (i1, c) (k1, k3) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, jimboR23, jimboR13]
  rw [Finset.sum_eq_single i1]
  · rw [Finset.sum_eq_single k2]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ k2) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ i1) h

private lemma jimbo_lhs_apply {k : Type*} [Field k] (q : k)
    (i1 i2 i3 j1 j2 j3 : Fin 2) :
    (jimboR12 k q * jimboR13 k q * jimboR23 k q) (i1, i2, i3) (j1, j2, j3) =
      ∑ b : Fin 2, ∑ c : Fin 2,
        (∑ a : Fin 2, jimboR k q (i1, i2) (a, b) * jimboR k q (a, i3) (j1, c)) *
          jimboR k q (b, c) (j2, j3) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, jimboR23]
  rw [Finset.sum_eq_single j1]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos rfl, jimboR12_mul_R13]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ j1) h

private lemma jimbo_rhs_apply {k : Type*} [Field k] (q : k)
    (i1 i2 i3 j1 j2 j3 : Fin 2) :
    (jimboR23 k q * jimboR13 k q * jimboR12 k q) (i1, i2, i3) (j1, j2, j3) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (∑ c : Fin 2, jimboR k q (i2, i3) (b, c) * jimboR k q (i1, c) (a, j3)) *
          jimboR k q (a, b) (j1, j2) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, jimboR12]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j3]
  · rw [if_pos rfl, jimboR23_mul_R13]
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ j3) h

private lemma jimbo_ybe_0 {k : Type*} [Field k] (q : k) (i2 i3 j1 j2 j3 : Fin 2) :
    (jimboR12 k q * jimboR13 k q * jimboR23 k q) (0, i2, i3) (j1, j2, j3) =
      (jimboR23 k q * jimboR13 k q * jimboR12 k q) (0, i2, i3) (j1, j2, j3) := by
  rw [jimbo_lhs_apply, jimbo_rhs_apply]
  fin_cases i2 <;> fin_cases i3 <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    (simp [Fin.sum_univ_two, jimboR]; try ring)

private lemma jimbo_ybe_1 {k : Type*} [Field k] (q : k) (hq : q ≠ 0) (i2 i3 j1 j2 j3 : Fin 2) :
    (jimboR12 k q * jimboR13 k q * jimboR23 k q) (1, i2, i3) (j1, j2, j3) =
      (jimboR23 k q * jimboR13 k q * jimboR12 k q) (1, i2, i3) (j1, j2, j3) := by
  have hq1 : q ^ 2 * q⁻¹ = q := by rw [sq, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  have hq2 : q * q⁻¹ ^ 2 = q⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [jimbo_lhs_apply, jimbo_rhs_apply]
  fin_cases i2 <;> fin_cases i3 <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    (simp [Fin.sum_univ_two, jimboR]; first | done | ring1 | (ring_nf; rw [hq1, hq2]; ring1))

private lemma jimbo_ybe {k : Type*} [Field k] (q : k) (hq : q ≠ 0) :
    jimboR12 k q * jimboR13 k q * jimboR23 k q =
      jimboR23 k q * jimboR13 k q * jimboR12 k q := by
  ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
  fin_cases i1
  · exact jimbo_ybe_0 q i2 i3 j1 j2 j3
  · exact jimbo_ybe_1 q hq i2 i3 j1 j2 j3

end JimboYBE

section TensorHelpers

private lemma tensorMap_algHom_mul {k A B C D : Type*} [CommSemiring k]
    [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : A →ₐ[k] C) (g : B →ₐ[k] D) (u v : A ⊗[k] B) :
    TensorProduct.map f.toLinearMap g.toLinearMap (u * v) =
      TensorProduct.map f.toLinearMap g.toLinearMap u *
        TensorProduct.map f.toLinearMap g.toLinearMap v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
  | tmul a₁ b₁ =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
    | tmul a₂ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, map_mul]

private lemma tensorAssoc_mul {k A B C : Type*} [CommSemiring k]
    [Semiring A] [Semiring B] [Semiring C] [Algebra k A] [Algebra k B] [Algebra k C]
    (u v : (A ⊗[k] B) ⊗[k] C) :
    TensorProduct.assoc k A B C (u * v) =
      TensorProduct.assoc k A B C u * TensorProduct.assoc k A B C v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
  | tmul ab₁ c₁ =>
    induction ab₁ using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.add_tmul, add_mul, map_add, hx₁, hx₂]
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
      | tmul ab₂ c₂ =>
        induction ab₂ using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.add_tmul, mul_add, map_add, hy₁, hy₂]
        | tmul a₂ b₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.assoc_tmul]

end TensorHelpers

section SLq2Basics

variable {k : Type*} [Field k] (q : k)

private lemma slq_ba : slqB k q * slqA k q = q • (slqA k q * slqB k q) := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.ba (k := k) (q := q))
  simpa only [map_mul, map_smul, slqA, slqB] using h

private lemma slq_ca : slqC k q * slqA k q = q • (slqA k q * slqC k q) := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.ca (k := k) (q := q))
  simpa only [map_mul, map_smul, slqA, slqC] using h

private lemma slq_db : slqD k q * slqB k q = q • (slqB k q * slqD k q) := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.db (k := k) (q := q))
  simpa only [map_mul, map_smul, slqB, slqD] using h

private lemma slq_dc : slqD k q * slqC k q = q • (slqC k q * slqD k q) := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.dc (k := k) (q := q))
  simpa only [map_mul, map_smul, slqC, slqD] using h

private lemma slq_cb : slqC k q * slqB k q = slqB k q * slqC k q := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.cb (k := k) (q := q))
  simpa only [map_mul, slqB, slqC] using h

private lemma slq_ad_da :
    slqA k q * slqD k q - slqD k q * slqA k q = (q⁻¹ - q) • (slqB k q * slqC k q) := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.ad_da (k := k) (q := q))
  simpa only [map_sub, map_mul, map_smul, slqA, slqB, slqC, slqD] using h

private lemma slq_det_q :
    slqA k q * slqD k q - q⁻¹ • (slqB k q * slqC k q) = 1 := by
  have h := RingQuot.mkAlgHom_rel k (SLq2Rel.det_q (k := k) (q := q))
  simpa only [map_sub, map_mul, map_smul, map_one, slqA, slqB, slqC, slqD] using h

private lemma slq_da_det :
    slqD k q * slqA k q - q • (slqB k q * slqC k q) = 1 := by
  have h1 := slq_det_q q
  have h2 := slq_ad_da q
  have h3 : (q⁻¹ - q) • (slqB k q * slqC k q) =
      q⁻¹ • (slqB k q * slqC k q) - q • (slqB k q * slqC k q) :=
    sub_smul q⁻¹ q (slqB k q * slqC k q)
  rw [h3] at h2
  calc slqD k q * slqA k q - q • (slqB k q * slqC k q)
      = (slqA k q * slqD k q - q⁻¹ • (slqB k q * slqC k q)) -
          ((slqA k q * slqD k q - slqD k q * slqA k q) -
            (q⁻¹ • (slqB k q * slqC k q) - q • (slqB k q * slqC k q))) := by abel
    _ = 1 - (0 : SLq2 k q) := by rw [h1, h2, sub_self]
    _ = 1 := sub_zero 1

private lemma slq_ad_eq : slqA k q * slqD k q = 1 + q⁻¹ • (slqB k q * slqC k q) := by
  have h := eq_add_of_sub_eq' (slq_det_q q)
  rw [add_comm] at h
  exact h

private lemma slq_da_eq : slqD k q * slqA k q = 1 + q • (slqB k q * slqC k q) := by
  have h := eq_add_of_sub_eq' (slq_da_det q)
  rw [add_comm] at h
  exact h

private lemma slq_subalgebra_eq_top (S : Subalgebra k (SLq2 k q))
    (ha : slqA k q ∈ S) (hb : slqB k q ∈ S) (hc : slqC k q ∈ S) (hd : slqD k q ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases RingQuot.mkAlgHom_surjective k (SLq2Rel k q) x with ⟨y, rfl⟩
  let f : FreeAlgebra k (Fin 4) →ₐ[k] S :=
    FreeAlgebra.lift k ![⟨slqA k q, ha⟩, ⟨slqB k q, hb⟩, ⟨slqC k q, hc⟩, ⟨slqD k q, hd⟩]
  have hf : S.val.comp f = RingQuot.mkAlgHom k (SLq2Rel k q) := by
    apply FreeAlgebra.hom_ext
    ext i
    fin_cases i
    · simp [f, slqA]
    · simp [f, slqB]
    · simp [f, slqC]
    · simp [f, slqD]
  rw [← AlgHom.congr_fun hf y]
  exact (f y).2

private lemma slq_algHom_ext {A : Type*} [Ring A] [Algebra k A]
    (f g : SLq2 k q →ₐ[k] A)
    (ha : f (slqA k q) = g (slqA k q))
    (hb : f (slqB k q) = g (slqB k q))
    (hc : f (slqC k q) = g (slqC k q))
    (hd : f (slqD k q) = g (slqD k q)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private noncomputable def slqDelta (hq : q ≠ 0) : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      ![slqA k q ⊗ₜ slqA k q + slqB k q ⊗ₜ slqC k q,
        slqA k q ⊗ₜ slqB k q + slqB k q ⊗ₜ slqD k q,
        slqC k q ⊗ₜ slqA k q + slqD k q ⊗ₜ slqC k q,
        slqC k q ⊗ₜ slqB k q + slqD k q ⊗ₜ slqD k q], by
      intro x y hrel
      cases hrel with
      | ba =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ba, slq_dc, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul]
        abel
      | ca =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ca, slq_db, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul]
        abel
      | db =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_one, Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ca, slq_db, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul]
        abel
      | dc =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ba, slq_dc, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul]
        abel
      | cb =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_one, Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ba, slq_ca, slq_db, slq_dc, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        abel
      | ad_da =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ba, slq_ca, slq_db, slq_dc, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
        have h1 : (q⁻¹ - q) * q = 1 - q * q := by rw [sub_mul, inv_mul_cancel₀ hq]
        have hbc_coeff : (q⁻¹ - q) * q⁻¹ + (q⁻¹ - q) * q = q⁻¹ * q⁻¹ - q * q := by
          rw [sub_mul, sub_mul, mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]; ring
        have hpull (c : k) (a b : SLq2 k q) : (c • a) ⊗ₜ[k] b = c • (a ⊗ₜ[k] b) :=
          TensorProduct.smul_tmul' c a b
        simp only [hpull]
        have hcomb1 (z : SLq2 k q ⊗[k] SLq2 k q) :
            ((q⁻¹ - q) * q) • z = z - (q * q) • z := by
          rw [h1, sub_smul (1 : k) (q * q) z, one_smul]
        have hcomb2 (z : SLq2 k q ⊗[k] SLq2 k q) :
            ((q⁻¹ - q) * q⁻¹) • z + ((q⁻¹ - q) * q) • z =
              (q⁻¹ * q⁻¹) • z - (q * q) • z := by
          rw [← add_smul, hbc_coeff, sub_smul (q⁻¹ * q⁻¹) (q * q) z]
        have hcomb3 (z : SLq2 k q ⊗[k] SLq2 k q) :
            (q⁻¹ - q) • z = q⁻¹ • z - q • z := sub_smul q⁻¹ q z
        rw [hcomb1 ((slqA k q * slqC k q) ⊗ₜ[k] (slqA k q * slqB k q)),
          hcomb1 ((slqB k q * slqD k q) ⊗ₜ[k] (slqC k q * slqD k q)),
          hcomb3 ((1 : SLq2 k q) ⊗ₜ[k] (slqB k q * slqC k q)),
          hcomb3 ((slqB k q * slqC k q) ⊗ₜ[k] (1 : SLq2 k q))]
        have hsub :
            (q⁻¹ * q⁻¹) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q)) -
              (q * q) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q)) =
            ((q⁻¹ - q) * q⁻¹) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q)) +
              ((q⁻¹ - q) * q) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q)) :=
          (hcomb2 ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q))).symm
        calc
          _ = ((slqA k q * slqC k q) ⊗ₜ[k] (slqA k q * slqB k q) -
                (q * q) • ((slqA k q * slqC k q) ⊗ₜ[k] (slqA k q * slqB k q))) +
              ((slqB k q * slqD k q) ⊗ₜ[k] (slqC k q * slqD k q) -
                (q * q) • ((slqB k q * slqD k q) ⊗ₜ[k] (slqC k q * slqD k q))) +
              (q⁻¹ • ((1 : SLq2 k q) ⊗ₜ[k] (slqB k q * slqC k q)) -
                q • ((1 : SLq2 k q) ⊗ₜ[k] (slqB k q * slqC k q))) +
              (q⁻¹ • ((slqB k q * slqC k q) ⊗ₜ[k] (1 : SLq2 k q)) -
                q • ((slqB k q * slqC k q) ⊗ₜ[k] (1 : SLq2 k q))) +
              ((q⁻¹ * q⁻¹) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q)) -
                (q * q) • ((slqB k q * slqC k q) ⊗ₜ[k] (slqB k q * slqC k q))) := by abel
          _ = _ := by rw [hsub]; abel
      | det_q =>
        simp only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          slq_ba, slq_dc, slq_cb, slq_ad_eq, slq_da_eq,
          TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul,
          inv_mul_cancel₀ hq, one_smul]
        have h1 : (1 : SLq2 k q ⊗[k] SLq2 k q) = (1 : SLq2 k q) ⊗ₜ[k] (1 : SLq2 k q) := rfl
        rw [h1]
        abel⟩

private lemma slqDelta_a (hq : q ≠ 0) :
    slqDelta q hq (slqA k q) = slqA k q ⊗ₜ slqA k q + slqB k q ⊗ₜ slqC k q := by
  simp [slqDelta, slqA]

private lemma slqDelta_b (hq : q ≠ 0) :
    slqDelta q hq (slqB k q) = slqA k q ⊗ₜ slqB k q + slqB k q ⊗ₜ slqD k q := by
  simp [slqDelta, slqB]

private lemma slqDelta_c (hq : q ≠ 0) :
    slqDelta q hq (slqC k q) = slqC k q ⊗ₜ slqA k q + slqD k q ⊗ₜ slqC k q := by
  simp [slqDelta, slqC]

private lemma slqDelta_d (hq : q ≠ 0) :
    slqDelta q hq (slqD k q) = slqC k q ⊗ₜ slqB k q + slqD k q ⊗ₜ slqD k q := by
  simp [slqDelta, slqD]

private noncomputable def slqEps : SLq2 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k ![(1 : k), 0, 0, 1], by
      intro x y hrel
      cases hrel <;> simp⟩

private lemma slqEps_a : slqEps q (slqA k q) = 1 := by simp [slqEps, slqA]
private lemma slqEps_b : slqEps q (slqB k q) = 0 := by simp [slqEps, slqB]
private lemma slqEps_c : slqEps q (slqC k q) = 0 := by simp [slqEps, slqC]
private lemma slqEps_d : slqEps q (slqD k q) = 1 := by simp [slqEps, slqD]

private lemma slqDelta_coassoc (hq : q ≠ 0) (x : SLq2 k q) :
    TensorProduct.assoc k (SLq2 k q) (SLq2 k q) (SLq2 k q)
        (TensorProduct.map (slqDelta q hq).toLinearMap LinearMap.id (slqDelta q hq x)) =
      TensorProduct.map LinearMap.id (slqDelta q hq).toLinearMap (slqDelta q hq x) := by
  let L : SLq2 k q →ₗ[k] SLq2 k q ⊗[k] (SLq2 k q ⊗[k] SLq2 k q) :=
    (TensorProduct.assoc k (SLq2 k q) (SLq2 k q) (SLq2 k q)).toLinearMap.comp
      ((TensorProduct.map (slqDelta q hq).toLinearMap LinearMap.id).comp
        (slqDelta q hq).toLinearMap)
  let R : SLq2 k q →ₗ[k] SLq2 k q ⊗[k] (SLq2 k q ⊗[k] SLq2 k q) :=
    (TensorProduct.map LinearMap.id (slqDelta q hq).toLinearMap).comp (slqDelta q hq).toLinearMap
  have hL_mul : ∀ u v, L (u * v) = L u * L v := fun u v => by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_mul]
    have hm := tensorMap_algHom_mul (slqDelta q hq) (AlgHom.id k (SLq2 k q))
      (slqDelta q hq u) (slqDelta q hq v)
    change TensorProduct.assoc k _ _ _
        (TensorProduct.map (slqDelta q hq).toLinearMap (AlgHom.id k (SLq2 k q)).toLinearMap
          (slqDelta q hq u * slqDelta q hq v)) = _
    rw [hm, tensorAssoc_mul]
    rfl
  have hR_mul : ∀ u v, R (u * v) = R u * R v := fun u v => by
    simp only [R, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact tensorMap_algHom_mul (AlgHom.id k (SLq2 k q)) (slqDelta q hq)
      (slqDelta q hq u) (slqDelta q hq v)
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | L x = R x}
      mul_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [hL_mul, hR_mul, hu, hv]
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add] at hu hv ⊢
        rw [hu, hv]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul]
        congr 1
        simp only [L, R, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
          map_one]
        change TensorProduct.assoc k _ _ _
            (TensorProduct.map (slqDelta q hq).toLinearMap LinearMap.id ((1 : SLq2 k q) ⊗ₜ 1)) =
          TensorProduct.map LinearMap.id (slqDelta q hq).toLinearMap ((1 : SLq2 k q) ⊗ₜ 1)
        simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, map_one]
        rfl }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S
    (by
      simp only [S, Subalgebra.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
        Subsemigroup.mem_mk, Set.mem_ofPred_eq, L, R, LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, slqDelta_a, slqDelta_b, slqDelta_c,
        map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel)
    (by
      simp only [S, Subalgebra.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
        Subsemigroup.mem_mk, Set.mem_ofPred_eq, L, R, LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, slqDelta_a, slqDelta_b, slqDelta_d,
        map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel)
    (by
      simp only [S, Subalgebra.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
        Subsemigroup.mem_mk, Set.mem_ofPred_eq, L, R, LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, slqDelta_a, slqDelta_c, slqDelta_d,
        map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel)
    (by
      simp only [S, Subalgebra.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
        Subsemigroup.mem_mk, Set.mem_ofPred_eq, L, R, LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, slqDelta_b, slqDelta_c, slqDelta_d,
        map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel)
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

private lemma slqDelta_counit_left (hq : q ≠ 0) (x : SLq2 k q) :
    TensorProduct.lid k (SLq2 k q)
      (TensorProduct.map (slqEps q).toLinearMap LinearMap.id (slqDelta q hq x)) = x := by
  let L : SLq2 k q →ₗ[k] SLq2 k q :=
    (TensorProduct.lid k (SLq2 k q)).toLinearMap.comp
      ((TensorProduct.map (slqEps q).toLinearMap LinearMap.id).comp (slqDelta q hq).toLinearMap)
  have hlid_mul : ∀ u v : k ⊗[k] SLq2 k q,
      TensorProduct.lid k (SLq2 k q) (u * v) =
        TensorProduct.lid k (SLq2 k q) u * TensorProduct.lid k (SLq2 k q) v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
    | tmul c₁ a₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
      | tmul c₂ a₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lid_tmul,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c₁ c₂]
  have hL_mul : ∀ u v, L (u * v) = L u * L v := fun u v => by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_mul]
    rw [show (LinearMap.id : SLq2 k q →ₗ[k] SLq2 k q) = (AlgHom.id k (SLq2 k q)).toLinearMap from rfl,
      tensorMap_algHom_mul (slqEps q) (AlgHom.id k (SLq2 k q)), hlid_mul]
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | L x = x}
      mul_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [hL_mul, hu, hv]
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add] at hu hv ⊢
        rw [hu, hv]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul]
        congr 1
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_one]
        change TensorProduct.lid k (SLq2 k q)
          (TensorProduct.map (slqEps q).toLinearMap LinearMap.id ((1 : SLq2 k q) ⊗ₜ 1)) = 1
        simp [TensorProduct.map_tmul] }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S
    (by simp [S, L, slqDelta_a, slqEps_a, slqEps_b])
    (by simp [S, L, slqDelta_b, slqEps_a, slqEps_b])
    (by simp [S, L, slqDelta_c, slqEps_c, slqEps_d])
    (by simp [S, L, slqDelta_d, slqEps_c, slqEps_d])
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

private lemma slqDelta_counit_right (hq : q ≠ 0) (x : SLq2 k q) :
    TensorProduct.rid k (SLq2 k q)
      (TensorProduct.map LinearMap.id (slqEps q).toLinearMap (slqDelta q hq x)) = x := by
  let R : SLq2 k q →ₗ[k] SLq2 k q :=
    (TensorProduct.rid k (SLq2 k q)).toLinearMap.comp
      ((TensorProduct.map LinearMap.id (slqEps q).toLinearMap).comp (slqDelta q hq).toLinearMap)
  have hrid_mul : ∀ u v : SLq2 k q ⊗[k] k,
      TensorProduct.rid k (SLq2 k q) (u * v) =
        TensorProduct.rid k (SLq2 k q) u * TensorProduct.rid k (SLq2 k q) v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
    | tmul a₁ c₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
      | tmul a₂ c₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.rid_tmul,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c₁ c₂]
  have hR_mul : ∀ u v, R (u * v) = R u * R v := fun u v => by
    simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_mul]
    rw [show (LinearMap.id : SLq2 k q →ₗ[k] SLq2 k q) = (AlgHom.id k (SLq2 k q)).toLinearMap from rfl,
      tensorMap_algHom_mul (AlgHom.id k (SLq2 k q)) (slqEps q), hrid_mul]
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | R x = x}
      mul_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        rw [hR_mul, hu, hv]
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add] at hu hv ⊢
        rw [hu, hv]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul]
        congr 1
        simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, map_one]
        change TensorProduct.rid k (SLq2 k q)
          (TensorProduct.map LinearMap.id (slqEps q).toLinearMap ((1 : SLq2 k q) ⊗ₜ 1)) = 1
        simp [TensorProduct.map_tmul] }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S
    (by simp [S, R, slqDelta_a, slqEps_a, slqEps_c])
    (by simp [S, R, slqDelta_b, slqEps_b, slqEps_d])
    (by simp [S, R, slqDelta_c, slqEps_a, slqEps_c])
    (by simp [S, R, slqDelta_d, slqEps_b, slqEps_d])
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

end SLq2Basics

section Convolution

variable {k : Type*} [Field k] (q : k)

private lemma conv_assoc (hq : q ≠ 0) (f g h : SLq2 k q →ₗ[k] k) :
    convOf k q (slqDelta q hq) (convOf k q (slqDelta q hq) f g) h =
      convOf k q (slqDelta q hq) f (convOf k q (slqDelta q hq) g h) := by
  let L : (SLq2 k q ⊗[k] SLq2 k q) ⊗[k] SLq2 k q →ₗ[k] k :=
    (LinearMap.mul' k k).comp
      (TensorProduct.map ((LinearMap.mul' k k).comp (TensorProduct.map f g)) h)
  let R : SLq2 k q ⊗[k] (SLq2 k q ⊗[k] SLq2 k q) →ₗ[k] k :=
    (LinearMap.mul' k k).comp
      (TensorProduct.map f ((LinearMap.mul' k k).comp (TensorProduct.map g h)))
  have hLR : R.comp (TensorProduct.assoc k (SLq2 k q) (SLq2 k q) (SLq2 k q)).toLinearMap = L := by
    apply TensorProduct.ext'
    intro u z
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply] at hu₁ hu₂ ⊢
      rw [hu₁, hu₂]
    | tmul x y =>
      simp [L, R, mul_assoc]
  ext x
  have hco := slqDelta_coassoc q hq x
  have hL : convOf k q (slqDelta q hq) (convOf k q (slqDelta q hq) f g) h x =
      L (TensorProduct.map (slqDelta q hq).toLinearMap LinearMap.id (slqDelta q hq x)) := by
    change (LinearMap.mul' k k)
      ((TensorProduct.map ((LinearMap.mul' k k).comp ((TensorProduct.map f g).comp
        (slqDelta q hq).toLinearMap)) h) (slqDelta q hq x)) = _
    have hcomp :
        TensorProduct.map ((LinearMap.mul' k k).comp
            ((TensorProduct.map f g).comp (slqDelta q hq).toLinearMap)) h =
          (TensorProduct.map ((LinearMap.mul' k k).comp (TensorProduct.map f g)) h).comp
            (TensorProduct.map (slqDelta q hq).toLinearMap LinearMap.id) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [hcomp]
    rfl
  have hR : convOf k q (slqDelta q hq) f (convOf k q (slqDelta q hq) g h) x =
      R (TensorProduct.map LinearMap.id (slqDelta q hq).toLinearMap (slqDelta q hq x)) := by
    change (LinearMap.mul' k k)
      ((TensorProduct.map f ((LinearMap.mul' k k).comp ((TensorProduct.map g h).comp
        (slqDelta q hq).toLinearMap))) (slqDelta q hq x)) = _
    have hcomp :
        TensorProduct.map f ((LinearMap.mul' k k).comp
            ((TensorProduct.map g h).comp (slqDelta q hq).toLinearMap)) =
          (TensorProduct.map f ((LinearMap.mul' k k).comp (TensorProduct.map g h))).comp
            (TensorProduct.map LinearMap.id (slqDelta q hq).toLinearMap) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [hcomp]
    rfl
  rw [hL, hR, ← hLR]
  exact congrArg R hco

private lemma conv_one_left (hq : q ≠ 0) (f : SLq2 k q →ₗ[k] k) :
    convOf k q (slqDelta q hq) (slqEps q).toLinearMap f = f := by
  let L : k ⊗[k] SLq2 k q →ₗ[k] k :=
    (LinearMap.mul' k k).comp (TensorProduct.map LinearMap.id f)
  have hL : L = f.comp (TensorProduct.lid k (SLq2 k q)).toLinearMap := by
    apply TensorProduct.ext'
    intro c x
    simp [L, map_smul]
  ext x
  have hco := slqDelta_counit_left q hq x
  have hstep :
      convOf k q (slqDelta q hq) (slqEps q).toLinearMap f x =
        L (TensorProduct.map (slqEps q).toLinearMap LinearMap.id (slqDelta q hq x)) := by
    change (LinearMap.mul' k k)
      ((TensorProduct.map (slqEps q).toLinearMap f) (slqDelta q hq x)) = _
    have hcomp :
        TensorProduct.map (slqEps q).toLinearMap f =
          (TensorProduct.map LinearMap.id f).comp
            (TensorProduct.map (slqEps q).toLinearMap LinearMap.id) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [hcomp]
    rfl
  rw [hstep, hL]
  exact congrArg f hco

private lemma conv_one_right (hq : q ≠ 0) (f : SLq2 k q →ₗ[k] k) :
    convOf k q (slqDelta q hq) f (slqEps q).toLinearMap = f := by
  let R : SLq2 k q ⊗[k] k →ₗ[k] k :=
    (LinearMap.mul' k k).comp (TensorProduct.map f LinearMap.id)
  have hR : R = f.comp (TensorProduct.rid k (SLq2 k q)).toLinearMap := by
    apply TensorProduct.ext'
    intro x c
    simp [R, map_smul, mul_comm]
  ext x
  have hco := slqDelta_counit_right q hq x
  have hstep :
      convOf k q (slqDelta q hq) f (slqEps q).toLinearMap x =
        R (TensorProduct.map LinearMap.id (slqEps q).toLinearMap (slqDelta q hq x)) := by
    change (LinearMap.mul' k k)
      ((TensorProduct.map f (slqEps q).toLinearMap) (slqDelta q hq x)) = _
    have hcomp :
        TensorProduct.map f (slqEps q).toLinearMap =
          (TensorProduct.map f LinearMap.id).comp
            (TensorProduct.map LinearMap.id (slqEps q).toLinearMap) := by
      rw [← TensorProduct.map_comp]
      rfl
    rw [hcomp]
    rfl
  rw [hstep, hR]
  exact congrArg f hco

private lemma conv_add_left (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (f₁ f₂ g : SLq2 k q →ₗ[k] k) :
    convOf k q Δ (f₁ + f₂) g = convOf k q Δ f₁ g + convOf k q Δ f₂ g := by
  ext x
  simp only [convOf, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_add_left, map_add]

private lemma conv_add_right (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (f g₁ g₂ : SLq2 k q →ₗ[k] k) :
    convOf k q Δ f (g₁ + g₂) = convOf k q Δ f g₁ + convOf k q Δ f g₂ := by
  ext x
  simp only [convOf, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_add_right, map_add]

private lemma conv_zero_left (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (g : SLq2 k q →ₗ[k] k) :
    convOf k q Δ 0 g = 0 := by
  ext x
  simp [convOf]

private lemma conv_zero_right (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (f : SLq2 k q →ₗ[k] k) :
    convOf k q Δ f 0 = 0 := by
  ext x
  simp [convOf]

private lemma conv_smul_left (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (c : k) (f g : SLq2 k q →ₗ[k] k) :
    convOf k q Δ (c • f) g = c • convOf k q Δ f g := by
  ext x
  simp only [convOf, LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_smul_left,
    map_smul]

private lemma conv_smul_right (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (c : k) (f g : SLq2 k q →ₗ[k] k) :
    convOf k q Δ f (c • g) = c • convOf k q Δ f g := by
  ext x
  simp only [convOf, LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_smul_right,
    map_smul]

private structure ConvAlg (k : Type*) [Field k] (q : k) (hq : q ≠ 0) where
  toFun : SLq2 k q →ₗ[k] k

private lemma ConvAlg.ext {k : Type*} [Field k] {q : k} {hq : q ≠ 0}
    {f g : ConvAlg k q hq} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

private noncomputable instance instRingConvAlg (hq : q ≠ 0) : Ring (ConvAlg k q hq) where
  add f g := ⟨f.toFun + g.toFun⟩
  add_assoc f g h := ConvAlg.ext (add_assoc f.toFun g.toFun h.toFun)
  zero := ⟨0⟩
  zero_add f := ConvAlg.ext (zero_add f.toFun)
  add_zero f := ConvAlg.ext (add_zero f.toFun)
  nsmul n f := ⟨n • f.toFun⟩
  nsmul_zero f := ConvAlg.ext (zero_nsmul f.toFun)
  nsmul_succ n f := ConvAlg.ext (succ_nsmul f.toFun n)
  neg f := ⟨-f.toFun⟩
  sub f g := ⟨f.toFun - g.toFun⟩
  sub_eq_add_neg f g := ConvAlg.ext (sub_eq_add_neg f.toFun g.toFun)
  zsmul n f := ⟨n • f.toFun⟩
  zsmul_zero' f := ConvAlg.ext (zero_zsmul f.toFun)
  zsmul_succ' n f := ConvAlg.ext (by
    change ((n + 1 : ℕ) : ℤ) • f.toFun = (n : ℤ) • f.toFun + f.toFun
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n f := ConvAlg.ext (by
    change (Int.negSucc n) • f.toFun = -(((n + 1 : ℕ) : ℤ) • f.toFun)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel f := ConvAlg.ext (neg_add_cancel f.toFun)
  add_comm f g := ConvAlg.ext (add_comm f.toFun g.toFun)
  mul f g := ⟨convOf k q (slqDelta q hq) f.toFun g.toFun⟩
  left_distrib f g h := ConvAlg.ext (conv_add_right q (slqDelta q hq) f.toFun g.toFun h.toFun)
  right_distrib f g h := ConvAlg.ext (conv_add_left q (slqDelta q hq) f.toFun g.toFun h.toFun)
  zero_mul f := ConvAlg.ext (conv_zero_left q (slqDelta q hq) f.toFun)
  mul_zero f := ConvAlg.ext (conv_zero_right q (slqDelta q hq) f.toFun)
  mul_assoc f g h := ConvAlg.ext (conv_assoc q hq f.toFun g.toFun h.toFun)
  one := ⟨(slqEps q).toLinearMap⟩
  one_mul f := ConvAlg.ext (conv_one_left q hq f.toFun)
  mul_one f := ConvAlg.ext (conv_one_right q hq f.toFun)

private noncomputable instance instAlgebraConvAlg (hq : q ≠ 0) : Algebra k (ConvAlg k q hq) where
  smul c f := ⟨c • f.toFun⟩
  algebraMap :=
    { toFun := fun c => ⟨c • (slqEps q).toLinearMap⟩
      map_one' := ConvAlg.ext (one_smul k (slqEps q).toLinearMap)
      map_mul' := fun a b => ConvAlg.ext (by
        change (a * b) • (slqEps q).toLinearMap =
          convOf k q (slqDelta q hq) (a • (slqEps q).toLinearMap) (b • (slqEps q).toLinearMap)
        rw [conv_smul_left, conv_smul_right, conv_one_left, smul_smul])
      map_zero' := ConvAlg.ext (zero_smul k (slqEps q).toLinearMap)
      map_add' := fun a b => ConvAlg.ext (add_smul a b (slqEps q).toLinearMap) }
  commutes' c f := ConvAlg.ext (by
    change convOf k q (slqDelta q hq) (c • (slqEps q).toLinearMap) f.toFun =
      convOf k q (slqDelta q hq) f.toFun (c • (slqEps q).toLinearMap)
    rw [conv_smul_left, conv_smul_right, conv_one_left, conv_one_right])
  smul_def' c f := ConvAlg.ext (by
    change c • f.toFun = convOf k q (slqDelta q hq) (c • (slqEps q).toLinearMap) f.toFun
    rw [conv_smul_left, conv_one_left])

end Convolution

section QuantumDualGenerators

variable {k : Type*} [Field k] (q : k)

private noncomputable def phiK (hq : q ≠ 0) : SLq2 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k ![q, 0, 0, q⁻¹], by
      intro x y hrel
      cases hrel <;> simp [mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]⟩

private noncomputable def phiKi (hq : q ≠ 0) : SLq2 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k ![q⁻¹, 0, 0, q], by
      intro x y hrel
      cases hrel <;> simp [mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]⟩

private lemma phiK_a (hq : q ≠ 0) : phiK q hq (slqA k q) = q := by simp [phiK, slqA]
private lemma phiK_b (hq : q ≠ 0) : phiK q hq (slqB k q) = 0 := by simp [phiK, slqB]
private lemma phiK_c (hq : q ≠ 0) : phiK q hq (slqC k q) = 0 := by simp [phiK, slqC]
private lemma phiK_d (hq : q ≠ 0) : phiK q hq (slqD k q) = q⁻¹ := by simp [phiK, slqD]

private lemma phiKi_a (hq : q ≠ 0) : phiKi q hq (slqA k q) = q⁻¹ := by simp [phiKi, slqA]
private lemma phiKi_b (hq : q ≠ 0) : phiKi q hq (slqB k q) = 0 := by simp [phiKi, slqB]
private lemma phiKi_c (hq : q ≠ 0) : phiKi q hq (slqC k q) = 0 := by simp [phiKi, slqC]
private lemma phiKi_d (hq : q ≠ 0) : phiKi q hq (slqD k q) = q := by simp [phiKi, slqD]

private def mat2 (x00 x01 x10 x11 : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of ![ ![x00, x01], ![x10, x11] ]

private noncomputable def PhiE (hq : q ≠ 0) : SLq2 k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      ![mat2 1 0 0 q, mat2 0 1 0 0, mat2 0 0 0 0, mat2 1 0 0 q⁻¹], by
      intro x y hrel
      cases hrel <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2, Matrix.mul_apply, Fin.sum_univ_two,
            mul_inv_cancel₀ hq, inv_mul_cancel₀ hq])⟩

private noncomputable def PhiF (hq : q ≠ 0) : SLq2 k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      ![mat2 1 0 0 q⁻¹, mat2 0 0 0 0, mat2 0 0 1 0, mat2 1 0 0 q], by
      intro x y hrel
      cases hrel <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2, Matrix.mul_apply, Fin.sum_univ_two,
            mul_inv_cancel₀ hq, inv_mul_cancel₀ hq])⟩

private lemma PhiE_entries (hq : q ≠ 0) (x : SLq2 k q) :
    PhiE q hq x 0 0 = slqEps q x ∧ PhiE q hq x 1 0 = 0 ∧ PhiE q hq x 1 1 = phiK q hq x := by
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | PhiE q hq x 0 0 = slqEps q x ∧ PhiE q hq x 1 0 = 0 ∧
        PhiE q hq x 1 1 = phiK q hq x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_⟩
        · rw [hx.1, hy.1, hy.2.1]; ring
        · rw [hx.2.1, hy.2.1]; ring
        · rw [hx.2.1, hx.2.2, hy.2.2]; ring
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply]
        exact ⟨by rw [hx.1, hy.1], by rw [hx.2.1, hy.2.1, add_zero], by rw [hx.2.2, hy.2.2]⟩
      algebraMap_mem' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one] }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S
    (by simp [S, PhiE, mat2, slqEps, phiK, slqA])
    (by simp [S, PhiE, mat2, slqEps, phiK, slqB])
    (by simp [S, PhiE, mat2, slqEps, phiK, slqC])
    (by simp [S, PhiE, mat2, slqEps, phiK, slqD])
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

private lemma PhiF_entries (hq : q ≠ 0) (x : SLq2 k q) :
    PhiF q hq x 0 0 = slqEps q x ∧ PhiF q hq x 0 1 = 0 ∧ PhiF q hq x 1 1 = phiKi q hq x := by
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | PhiF q hq x 0 0 = slqEps q x ∧ PhiF q hq x 0 1 = 0 ∧
        PhiF q hq x 1 1 = phiKi q hq x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_⟩
        · rw [hx.1, hx.2.1, hy.1]; ring
        · rw [hx.2.1, hy.2.1]; ring
        · rw [hy.2.1, hx.2.2, hy.2.2]; ring
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add, Matrix.add_apply]
        exact ⟨by rw [hx.1, hy.1], by rw [hx.2.1, hy.2.1, add_zero], by rw [hx.2.2, hy.2.2]⟩
      algebraMap_mem' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one] }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S
    (by simp [S, PhiF, mat2, slqEps, phiKi, slqA])
    (by simp [S, PhiF, mat2, slqEps, phiKi, slqB])
    (by simp [S, PhiF, mat2, slqEps, phiKi, slqC])
    (by simp [S, PhiF, mat2, slqEps, phiKi, slqD])
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

private noncomputable def phiE (hq : q ≠ 0) : SLq2 k q →ₗ[k] k where
  toFun x := PhiE q hq x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def phiF (hq : q ≠ 0) : SLq2 k q →ₗ[k] k where
  toFun x := PhiF q hq x 1 0
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma phiE_a (hq : q ≠ 0) : phiE q hq (slqA k q) = 0 := by simp [phiE, PhiE, mat2, slqA]
private lemma phiE_b (hq : q ≠ 0) : phiE q hq (slqB k q) = 1 := by simp [phiE, PhiE, mat2, slqB]
private lemma phiE_c (hq : q ≠ 0) : phiE q hq (slqC k q) = 0 := by simp [phiE, PhiE, mat2, slqC]
private lemma phiE_d (hq : q ≠ 0) : phiE q hq (slqD k q) = 0 := by simp [phiE, PhiE, mat2, slqD]

private lemma phiF_a (hq : q ≠ 0) : phiF q hq (slqA k q) = 0 := by simp [phiF, PhiF, mat2, slqA]
private lemma phiF_b (hq : q ≠ 0) : phiF q hq (slqB k q) = 0 := by simp [phiF, PhiF, mat2, slqB]
private lemma phiF_c (hq : q ≠ 0) : phiF q hq (slqC k q) = 1 := by simp [phiF, PhiF, mat2, slqC]
private lemma phiF_d (hq : q ≠ 0) : phiF q hq (slqD k q) = 0 := by simp [phiF, PhiF, mat2, slqD]

private lemma phiE_mul (hq : q ≠ 0) (x y : SLq2 k q) :
    phiE q hq (x * y) = slqEps q x * phiE q hq y + phiE q hq x * phiK q hq y := by
  change PhiE q hq (x * y) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (PhiE_entries q hq x).1,
    (PhiE_entries q hq y).2.2]
  rfl

private lemma phiF_mul (hq : q ≠ 0) (x y : SLq2 k q) :
    phiF q hq (x * y) = phiKi q hq x * phiF q hq y + phiF q hq x * slqEps q y := by
  change PhiF q hq (x * y) 1 0 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (PhiF_entries q hq x).2.2,
    (PhiF_entries q hq y).1]
  simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma skewDeriv_one {α β : SLq2 k q →ₐ[k] k} {d : SLq2 k q →ₗ[k] k}
    (hd : ∀ x y, d (x * y) = α x * d y + d x * β y) : d 1 = 0 := by
  have h := hd 1 1
  simp only [mul_one, map_one, one_mul] at h
  have h' : d 1 + 0 = d 1 + d 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma skewDeriv_eq_of_gen {α β : SLq2 k q →ₐ[k] k} {d₁ d₂ : SLq2 k q →ₗ[k] k}
    (h1 : ∀ x y, d₁ (x * y) = α x * d₁ y + d₁ x * β y)
    (h2 : ∀ x y, d₂ (x * y) = α x * d₂ y + d₂ x * β y)
    (ha : d₁ (slqA k q) = d₂ (slqA k q))
    (hb : d₁ (slqB k q) = d₂ (slqB k q))
    (hc : d₁ (slqC k q) = d₂ (slqC k q))
    (hd : d₁ (slqD k q) = d₂ (slqD k q)) : d₁ = d₂ := by
  let S : Subalgebra k (SLq2 k q) :=
    { carrier := {x | d₁ x = d₂ x}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [h1, h2, hx, hy]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        rw [hx, hy]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul,
          skewDeriv_one q h1, skewDeriv_one q h2] }
  have htop : S = ⊤ := slq_subalgebra_eq_top q S ha hb hc hd
  ext x
  have hx : x ∈ S := by rw [htop]; trivial
  exact hx

private noncomputable def convAlgHom (hq : q ≠ 0) (α β : SLq2 k q →ₐ[k] k) :
    SLq2 k q →ₐ[k] k where
  toFun x := convOf k q (slqDelta q hq) α.toLinearMap β.toLinearMap x
  map_one' := by
    simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
    change (LinearMap.mul' k k)
      (TensorProduct.map α.toLinearMap β.toLinearMap ((1 : SLq2 k q) ⊗ₜ 1)) = 1
    simp [TensorProduct.map_tmul]
  map_mul' x y := by
    have hgen : ∀ (u v : SLq2 k q ⊗[k] SLq2 k q),
        (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap β.toLinearMap (u * v)) =
          (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap β.toLinearMap u) *
            (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap β.toLinearMap v) := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
      | tmul a₁ b₁ =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
        | tmul a₂ b₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
            LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul]
          ring
    simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact hgen (slqDelta q hq x) (slqDelta q hq y)
  map_zero' := map_zero _
  map_add' x y := map_add _ x y
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    have h1 : convOf k q (slqDelta q hq) α.toLinearMap β.toLinearMap 1 = 1 := by
      simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
      change (LinearMap.mul' k k)
        (TensorProduct.map α.toLinearMap β.toLinearMap ((1 : SLq2 k q) ⊗ₜ 1)) = 1
      simp [TensorProduct.map_tmul]
    rw [h1, mul_one]

private lemma convAlgHom_toLinearMap (hq : q ≠ 0) (α β : SLq2 k q →ₐ[k] k) :
    (convAlgHom q hq α β).toLinearMap =
      convOf k q (slqDelta q hq) α.toLinearMap β.toLinearMap := rfl

private lemma conv_phiK_phiKi (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiKi q hq).toLinearMap =
      (slqEps q).toLinearMap := by
  rw [← convAlgHom_toLinearMap]
  congr 1
  apply slq_algHom_ext
  · simp [convAlgHom, convOf, slqDelta_a, phiK_a, phiK_b, phiKi_a, phiKi_c,
      slqEps_a, mul_inv_cancel₀ hq]
  · simp [convAlgHom, convOf, slqDelta_b, phiK_a, phiK_b, phiKi_b, phiKi_d, slqEps_b]
  · simp [convAlgHom, convOf, slqDelta_c, phiK_c, phiK_d, phiKi_a, phiKi_c, slqEps_c]
  · simp [convAlgHom, convOf, slqDelta_d, phiK_c, phiK_d, phiKi_b, phiKi_d,
      slqEps_d, inv_mul_cancel₀ hq]

private lemma conv_phiKi_phiK (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiK q hq).toLinearMap =
      (slqEps q).toLinearMap := by
  rw [← convAlgHom_toLinearMap]
  congr 1
  apply slq_algHom_ext
  · simp [convAlgHom, convOf, slqDelta_a, phiK_a, phiK_c, phiKi_a, phiKi_b,
      slqEps_a, inv_mul_cancel₀ hq]
  · simp [convAlgHom, convOf, slqDelta_b, phiK_b, phiK_d, phiKi_a, phiKi_b, slqEps_b]
  · simp [convAlgHom, convOf, slqDelta_c, phiK_a, phiK_c, phiKi_c, phiKi_d, slqEps_c]
  · simp [convAlgHom, convOf, slqDelta_d, phiK_b, phiK_d, phiKi_c, phiKi_d,
      slqEps_d, mul_inv_cancel₀ hq]

private lemma conv_alg_deriv_mul (hq : q ≠ 0)
    (α β₁ β₂ : SLq2 k q →ₐ[k] k) (d : SLq2 k q →ₗ[k] k)
    (hd : ∀ x y, d (x * y) = β₁ x * d y + d x * β₂ y) (x y : SLq2 k q) :
    convOf k q (slqDelta q hq) α.toLinearMap d (x * y) =
      convOf k q (slqDelta q hq) α.toLinearMap β₁.toLinearMap x *
        convOf k q (slqDelta q hq) α.toLinearMap d y +
      convOf k q (slqDelta q hq) α.toLinearMap d x *
        convOf k q (slqDelta q hq) α.toLinearMap β₂.toLinearMap y := by
  have hgen : ∀ (u v : SLq2 k q ⊗[k] SLq2 k q),
      (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap d (u * v)) =
        (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap β₁.toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap d v) +
        (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap d u) *
          (LinearMap.mul' k k) (TensorProduct.map α.toLinearMap β₂.toLinearMap v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add]
      rw [hu₁, hu₂]
      ring
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [mul_add, map_add]
        rw [hv₁, hv₂]
        ring
      | tmul a₂ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul, hd]
        ring
  simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact hgen (slqDelta q hq x) (slqDelta q hq y)

private lemma conv_deriv_alg_mul (hq : q ≠ 0)
    (β₁ β₂ α : SLq2 k q →ₐ[k] k) (d : SLq2 k q →ₗ[k] k)
    (hd : ∀ x y, d (x * y) = β₁ x * d y + d x * β₂ y) (x y : SLq2 k q) :
    convOf k q (slqDelta q hq) d α.toLinearMap (x * y) =
      convOf k q (slqDelta q hq) β₁.toLinearMap α.toLinearMap x *
        convOf k q (slqDelta q hq) d α.toLinearMap y +
      convOf k q (slqDelta q hq) d α.toLinearMap x *
        convOf k q (slqDelta q hq) β₂.toLinearMap α.toLinearMap y := by
  have hgen : ∀ (u v : SLq2 k q ⊗[k] SLq2 k q),
      (LinearMap.mul' k k) (TensorProduct.map d α.toLinearMap (u * v)) =
        (LinearMap.mul' k k) (TensorProduct.map β₁.toLinearMap α.toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map d α.toLinearMap v) +
        (LinearMap.mul' k k) (TensorProduct.map d α.toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map β₂.toLinearMap α.toLinearMap v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add]
      rw [hu₁, hu₂]
      ring
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [mul_add, map_add]
        rw [hv₁, hv₂]
        ring
      | tmul a₂ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul, hd]
        ring
  simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact hgen (slqDelta q hq x) (slqDelta q hq y)

private lemma conv_kek (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq))
        (phiKi q hq).toLinearMap =
      q ^ 2 • phiE q hq := by
  have hKE_mul : ∀ x y,
      convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq) (x * y) =
        phiK q hq x * convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq) y +
        convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq) x *
          convAlgHom q hq (phiK q hq) (phiK q hq) y := by
    intro x y
    have h := conv_alg_deriv_mul q hq (phiK q hq) (slqEps q) (phiK q hq) (phiE q hq)
      (phiE_mul q hq) x y
    rw [conv_one_right q hq] at h
    exact h
  have hKEKi_mul : ∀ x y,
      convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq))
          (phiKi q hq).toLinearMap (x * y) =
        slqEps q x * convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq))
          (phiKi q hq).toLinearMap y +
        convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq))
          (phiKi q hq).toLinearMap x * phiK q hq y := by
    intro x y
    have h := conv_deriv_alg_mul q hq (phiK q hq) (convAlgHom q hq (phiK q hq) (phiK q hq))
      (phiKi q hq) (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiE q hq)) hKE_mul x y
    have hkk : convOf k q (slqDelta q hq) (convAlgHom q hq (phiK q hq) (phiK q hq)).toLinearMap
        (phiKi q hq).toLinearMap = (phiK q hq).toLinearMap := by
      rw [convAlgHom_toLinearMap, conv_assoc q hq, conv_phiK_phiKi q hq, conv_one_right q hq]
    rw [conv_phiK_phiKi q hq, hkk] at h
    exact h
  apply skewDeriv_eq_of_gen q (α := slqEps q) (β := phiK q hq) hKEKi_mul
  · intro x y
    simp only [LinearMap.smul_apply, smul_eq_mul, phiE_mul q hq]
    ring
  · simp [convOf, slqDelta_a, slqDelta_b, phiK_a, phiK_b, phiKi_a, phiKi_c,
      phiE_a, phiE_b, phiE_c]
  · simp [convOf, slqDelta_a, slqDelta_b, phiK_a, phiK_b, phiKi_b, phiKi_d,
      phiE_a, phiE_b, phiE_d, sq]
  · simp [convOf, slqDelta_c, slqDelta_d, phiK_c, phiK_d, phiKi_a, phiKi_c,
      phiE_a, phiE_c, phiE_d]
  · simp [convOf, slqDelta_c, slqDelta_d, phiK_c, phiK_d, phiKi_b, phiKi_d,
      phiE_b, phiE_c, phiE_d]

private lemma conv_kfk (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq))
        (phiKi q hq).toLinearMap =
      (q ^ 2)⁻¹ • phiF q hq := by
  have hKF_mul : ∀ x y,
      convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq) (x * y) =
        slqEps q x * convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq) y +
        convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq) x * phiK q hq y := by
    intro x y
    have h := conv_alg_deriv_mul q hq (phiK q hq) (phiKi q hq) (slqEps q) (phiF q hq)
      (phiF_mul q hq) x y
    rw [conv_phiK_phiKi q hq, conv_one_right q hq] at h
    exact h
  have hKFKi_mul : ∀ x y,
      convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq))
          (phiKi q hq).toLinearMap (x * y) =
        phiKi q hq x * convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq))
          (phiKi q hq).toLinearMap y +
        convOf k q (slqDelta q hq)
          (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq))
          (phiKi q hq).toLinearMap x * slqEps q y := by
    intro x y
    have h := conv_deriv_alg_mul q hq (slqEps q) (phiK q hq) (phiKi q hq)
      (convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq)) hKF_mul x y
    rw [conv_one_left q hq, conv_phiK_phiKi q hq] at h
    exact h
  apply skewDeriv_eq_of_gen q (α := phiKi q hq) (β := slqEps q) hKFKi_mul
  · intro x y
    simp only [LinearMap.smul_apply, smul_eq_mul, phiF_mul q hq]
    ring
  · simp [convOf, slqDelta_a, slqDelta_b, phiK_a, phiK_b, phiKi_a, phiKi_c,
      phiF_a, phiF_b, phiF_c]
  · simp [convOf, slqDelta_a, slqDelta_b, phiK_a, phiK_b, phiKi_b, phiKi_d,
      phiF_a, phiF_b, phiF_d]
  · simp [convOf, slqDelta_c, slqDelta_d, phiK_c, phiK_d, phiKi_a, phiKi_c,
      phiF_a, phiF_c, phiF_d, sq]
  · simp [convOf, slqDelta_c, slqDelta_d, phiK_c, phiK_d, phiKi_b, phiKi_d,
      phiF_b, phiF_c, phiF_d]

private lemma conv_phiE_phiKi (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (phiE q hq) (phiKi q hq).toLinearMap =
      q ^ 2 • convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) := by
  have h := congrArg (convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap) (conv_kek q hq)
  rw [← conv_assoc q hq, ← conv_assoc q hq, conv_phiKi_phiK q hq, conv_one_left q hq,
    conv_smul_right] at h
  exact h

private lemma conv_phiK_phiF (hq : q ≠ 0) :
    convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq) =
      (q ^ 2)⁻¹ • convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap := by
  have h := congrArg (fun f => convOf k q (slqDelta q hq) f (phiK q hq).toLinearMap)
    (conv_kfk q hq)
  rw [conv_assoc q hq, conv_phiKi_phiK q hq, conv_one_right q hq, conv_smul_left] at h
  exact h

private lemma conv_phiE_phiF_mul (hq : q ≠ 0) (x y : SLq2 k q) :
    convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) (x * y) =
      phiKi q hq x * convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) y +
      phiF q hq x * phiE q hq y +
      convOf k q (slqDelta q hq) (phiE q hq) (phiKi q hq).toLinearMap x *
        convOf k q (slqDelta q hq) (phiK q hq).toLinearMap (phiF q hq) y +
      convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) x * phiK q hq y := by
  have hgen : ∀ (u v : SLq2 k q ⊗[k] SLq2 k q),
      (LinearMap.mul' k k) (TensorProduct.map (phiE q hq) (phiF q hq) (u * v)) =
        (LinearMap.mul' k k) (TensorProduct.map (slqEps q).toLinearMap (phiKi q hq).toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiE q hq) (phiF q hq) v) +
        (LinearMap.mul' k k) (TensorProduct.map (slqEps q).toLinearMap (phiF q hq) u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiE q hq) (slqEps q).toLinearMap v) +
        (LinearMap.mul' k k) (TensorProduct.map (phiE q hq) (phiKi q hq).toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiK q hq).toLinearMap (phiF q hq) v) +
        (LinearMap.mul' k k) (TensorProduct.map (phiE q hq) (phiF q hq) u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiK q hq).toLinearMap (slqEps q).toLinearMap v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add]
      rw [hu₁, hu₂]
      ring
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [mul_add, map_add]
        rw [hv₁, hv₂]
        ring
      | tmul a₂ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, phiE_mul q hq, phiF_mul q hq]
        ring
  have h := hgen (slqDelta q hq x) (slqDelta q hq y)
  have h1 := LinearMap.congr_fun (conv_one_left q hq (phiKi q hq).toLinearMap) x
  have h2 := LinearMap.congr_fun (conv_one_left q hq (phiF q hq)) x
  have h3 := LinearMap.congr_fun (conv_one_right q hq (phiE q hq)) y
  have h4 := LinearMap.congr_fun (conv_one_right q hq (phiK q hq).toLinearMap) y
  simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul] at h1 h2 h3 h4 ⊢
  rw [h, h1, h2, h3, h4]

private lemma conv_phiF_phiE_mul (hq : q ≠ 0) (x y : SLq2 k q) :
    convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq) (x * y) =
      phiKi q hq x * convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq) y +
      convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) x *
        convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap y +
      phiF q hq x * phiE q hq y +
      convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq) x * phiK q hq y := by
  have hgen : ∀ (u v : SLq2 k q ⊗[k] SLq2 k q),
      (LinearMap.mul' k k) (TensorProduct.map (phiF q hq) (phiE q hq) (u * v)) =
        (LinearMap.mul' k k) (TensorProduct.map (phiKi q hq).toLinearMap (slqEps q).toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiF q hq) (phiE q hq) v) +
        (LinearMap.mul' k k) (TensorProduct.map (phiKi q hq).toLinearMap (phiE q hq) u) *
          (LinearMap.mul' k k) (TensorProduct.map (phiF q hq) (phiK q hq).toLinearMap v) +
        (LinearMap.mul' k k) (TensorProduct.map (phiF q hq) (slqEps q).toLinearMap u) *
          (LinearMap.mul' k k) (TensorProduct.map (slqEps q).toLinearMap (phiE q hq) v) +
        (LinearMap.mul' k k) (TensorProduct.map (phiF q hq) (phiE q hq) u) *
          (LinearMap.mul' k k) (TensorProduct.map (slqEps q).toLinearMap (phiK q hq).toLinearMap v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add]
      rw [hu₁, hu₂]
      ring
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [mul_add, map_add]
        rw [hv₁, hv₂]
        ring
      | tmul a₂ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, phiE_mul q hq, phiF_mul q hq]
        ring
  have h := hgen (slqDelta q hq x) (slqDelta q hq y)
  have h1 := LinearMap.congr_fun (conv_one_right q hq (phiKi q hq).toLinearMap) x
  have h2 := LinearMap.congr_fun (conv_one_right q hq (phiF q hq)) x
  have h3 := LinearMap.congr_fun (conv_one_left q hq (phiE q hq)) y
  have h4 := LinearMap.congr_fun (conv_one_left q hq (phiK q hq).toLinearMap) y
  simp only [convOf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul] at h1 h2 h3 h4 ⊢
  rw [h, h1, h2, h3, h4]

private lemma conv_ef (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) -
        convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq) =
      (q - q⁻¹)⁻¹ • ((phiK q hq).toLinearMap - (phiKi q hq).toLinearMap) := by
  have hqsub : q - q⁻¹ ≠ 0 := by
    intro h
    apply hq2
    have h' : q = q⁻¹ := sub_eq_zero.mp h
    calc q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [← h']
      _ = 1 := mul_inv_cancel₀ hq
  have hq2ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hlhs_mul : ∀ x y,
      (convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) -
          convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq)) (x * y) =
        phiKi q hq x *
          (convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) -
            convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq)) y +
        (convOf k q (slqDelta q hq) (phiE q hq) (phiF q hq) -
            convOf k q (slqDelta q hq) (phiF q hq) (phiE q hq)) x * phiK q hq y := by
    intro x y
    simp only [LinearMap.sub_apply]
    rw [conv_phiE_phiF_mul q hq, conv_phiF_phiE_mul q hq, conv_phiE_phiKi q hq,
      conv_phiK_phiF q hq]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hcancel :
        q ^ 2 * convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) x *
          ((q ^ 2)⁻¹ * convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap y) =
        convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) x *
          convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap y := by
      calc q ^ 2 * convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) x *
            ((q ^ 2)⁻¹ * convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap y)
          = (q ^ 2 * (q ^ 2)⁻¹) *
              (convOf k q (slqDelta q hq) (phiKi q hq).toLinearMap (phiE q hq) x *
                convOf k q (slqDelta q hq) (phiF q hq) (phiK q hq).toLinearMap y) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hq2ne, one_mul]
    rw [hcancel]
    ring
  have hrhs_mul : ∀ x y,
      ((q - q⁻¹)⁻¹ • ((phiK q hq).toLinearMap - (phiKi q hq).toLinearMap)) (x * y) =
        phiKi q hq x *
          ((q - q⁻¹)⁻¹ • ((phiK q hq).toLinearMap - (phiKi q hq).toLinearMap)) y +
        ((q - q⁻¹)⁻¹ • ((phiK q hq).toLinearMap - (phiKi q hq).toLinearMap)) x * phiK q hq y := by
    intro x y
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_mul]
    ring
  apply skewDeriv_eq_of_gen q (α := phiKi q hq) (β := phiK q hq) hlhs_mul hrhs_mul
  · simp [convOf, slqDelta_a, phiE_a, phiE_b, phiE_c, phiF_a, phiF_b, phiF_c, phiK_a, phiKi_a,
      inv_mul_cancel₀ hqsub]
  · simp [convOf, slqDelta_b, phiE_a, phiE_b, phiE_d, phiF_a, phiF_b, phiF_d, phiK_b, phiKi_b]
  · simp [convOf, slqDelta_c, phiE_a, phiE_c, phiE_d, phiF_a, phiF_c, phiF_d, phiK_c, phiKi_c]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, convOf, LinearMap.comp_apply, slqDelta_d, map_add, TensorProduct.map_tmul,
      LinearMap.mul'_apply, phiE_b, phiE_c, phiE_d, phiF_b, phiF_c, phiF_d, phiK_d, phiKi_d]
    have hneg : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by
      have h1 : q⁻¹ - q = -(q - q⁻¹) := by ring
      rw [h1, mul_neg, inv_mul_cancel₀ hqsub]
    rw [hneg]
    ring

private noncomputable def pairingAlgHom (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    UqSL2 k q →ₐ[k] ConvAlg k q hq :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      ![⟨phiE q hq⟩, ⟨phiF q hq⟩, ⟨(phiK q hq).toLinearMap⟩, ⟨(phiKi q hq).toLinearMap⟩], by
      intro x y hrel
      cases hrel with
      | kk_inv =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Matrix.cons_val]
        exact ConvAlg.ext (conv_phiK_phiKi q hq)
      | k_inv_k =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Matrix.cons_val]
        exact ConvAlg.ext (conv_phiKi_phiK q hq)
      | kek =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
          Matrix.cons_val]
        exact ConvAlg.ext (conv_kek q hq)
      | kfk =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Matrix.cons_val_one,
          Matrix.cons_val]
        exact ConvAlg.ext (conv_kfk q hq)
      | ef =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ConvAlg.ext (conv_ef q hq hq2)⟩

private noncomputable def pairingLin (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    UqSL2 k q →ₗ[k] (SLq2 k q →ₗ[k] k) where
  toFun u := (pairingAlgHom q hq hq2 u).toFun
  map_add' u v := by simp [map_add]; rfl
  map_smul' c u := by simp [map_smul]; rfl

end QuantumDualGenerators

end OMA.P_mo_455669

theorem OMA.solution : type_of% @OMA.S_mo_455669.main := by
  intro k _ q hq hq2
  open OMA.S_mo_455669 OMA.P_mo_455669 in
  refine ⟨jimbo_ybe q hq, slqDelta q hq, slqEps q,
    slqDelta_a q hq, slqDelta_b q hq, slqDelta_c q hq, slqDelta_d q hq,
    slqEps_a q, slqEps_b q, slqEps_c q, slqEps_d q,
    conv_assoc q hq, fun f => ⟨conv_one_left q hq f, conv_one_right q hq f⟩,
    pairingLin q hq hq2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · change (pairingAlgHom q hq hq2 1).toFun = (slqEps q).toLinearMap
    rw [map_one]
    rfl
  · intro u v
    change (pairingAlgHom q hq hq2 (u * v)).toFun = _
    rw [map_mul]
    rfl
  · simp [pairingLin, pairingAlgHom, uqK, phiK_a]
  · simp [pairingLin, pairingAlgHom, uqK, phiK_b]
  · simp [pairingLin, pairingAlgHom, uqK, phiK_c]
  · simp [pairingLin, pairingAlgHom, uqK, phiK_d]
  · simp [pairingLin, pairingAlgHom, uqKi, phiKi_a]
  · simp [pairingLin, pairingAlgHom, uqKi, phiKi_b]
  · simp [pairingLin, pairingAlgHom, uqKi, phiKi_c]
  · simp [pairingLin, pairingAlgHom, uqKi, phiKi_d]
  · simp [pairingLin, pairingAlgHom, uqE, phiE_a]
  · simp [pairingLin, pairingAlgHom, uqE, phiE_b]
  · simp [pairingLin, pairingAlgHom, uqE, phiE_c]
  · simp [pairingLin, pairingAlgHom, uqE, phiE_d]
  · simp [pairingLin, pairingAlgHom, uqF, phiF_a]
  · simp [pairingLin, pairingAlgHom, uqF, phiF_b]
  · simp [pairingLin, pairingAlgHom, uqF, phiF_c]
  · simp [pairingLin, pairingAlgHom, uqF, phiF_d]
  · intro h
    have h1 := LinearMap.congr_fun h (slqB k q)
    simp [pairingLin, pairingAlgHom, uqE, phiE_b] at h1
  · intro h
    have h1 := LinearMap.congr_fun h (slqC k q)
    simp [pairingLin, pairingAlgHom, uqF, phiF_c] at h1
  · intro h
    have h1 := LinearMap.congr_fun h (slqA k q)
    simp only [pairingLin, LinearMap.coe_mk, AddHom.coe_mk, pairingAlgHom, uqK, uqKi,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Matrix.cons_val,
      AlgHom.toLinearMap_apply, phiK_a, phiKi_a] at h1
    apply hq2
    calc q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hq
