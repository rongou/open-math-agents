import OMAStatements.S_mo_447876

open OMA.S_mo_447876

namespace OMA.P_mo_447876

theorem reidx (X Y z τ : ℂ) (e : ℤ × ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ × ℤ)
    (h : ∀ k, summand X Y k = summand z τ (e k)) : theta X Y = theta z τ := by
  unfold theta
  rw [← e.tsum_eq (summand z τ)]
  exact tsum_congr h

end OMA.P_mo_447876

theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  intro z τ hz hτ
  have hz0 : z.im ≠ 0 := hz.ne'
  have hτ0 : τ.im ≠ 0 := hτ.ne'
  have hzN : z.re * z.re + z.im * z.im ≠ 0 := by nlinarith [mul_self_nonneg z.re, mul_pos hz hz]
  have hτN : τ.re * τ.re + τ.im * τ.im ≠ 0 := by nlinarith [mul_self_nonneg τ.re, mul_pos hτ hτ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (k.1, k.2.2.1, k.2.1, k.2.2.2)
        invFun := fun k => (k.1, k.2.2.1, k.2.1, k.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
        invFun := fun k => (-k.1, -k.2.1, k.2.2.1, k.2.2.2)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (-k.1, k.2.1, -k.2.2.1, k.2.2.2)
        invFun := fun k => (-k.1, k.2.1, -k.2.2.1, k.2.2.2)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (k.1, k.2.1, k.1 + k.2.2.1, k.2.1 + k.2.2.2)
        invFun := fun k => (k.1, k.2.1, k.2.2.1 - k.1, k.2.2.2 - k.2.1)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub, map_add, map_one]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (k.1, k.1 + k.2.1, k.2.2.1, k.2.2.1 + k.2.2.2)
        invFun := fun k => (k.1, k.2.1 - k.1, k.2.2.1, k.2.2.2 - k.2.2.1)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (k.2.2.1, k.2.2.2, -k.1, -k.2.1)
        invFun := fun k => (-k.2.2.1, -k.2.2.2, k.1, k.2.1)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  · refine OMA.P_mo_447876.reidx _ _ _ _
      { toFun := fun k => (k.2.1, -k.1, k.2.2.2, -k.2.2.1)
        invFun := fun k => (-k.2.1, k.1, -k.2.2.2, k.2.2.1)
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp } ?_
    rintro ⟨a, b, c, d⟩
    simp only [summand, Equiv.coe_fn_mk]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Int.cast_neg, Int.cast_add, Int.cast_sub]
    field_simp
    ring
