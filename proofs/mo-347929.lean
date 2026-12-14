import OMAStatements.S_mo_347929

open OMA.S_mo_347929

namespace OMA.P_mo_347929

lemma one_le_constants {A B : Type} [MetricSpace A] [MetricSpace B] [Nontrivial A]
    (e : A ≃ B) {K L : NNReal} (he : LipschitzWith K e)
    (hi : LipschitzWith L e.symm) : 1 ≤ (K : ℝ) * (L : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have h := hi.dist_le_mul (e x) (e y)
  simp only [Equiv.symm_apply_apply] at h
  apply le_of_mul_le_mul_right _ (dist_pos.mpr hxy)
  rw [one_mul]
  calc
    dist x y ≤ (L : ℝ) * dist (e x) (e y) := h
    _ ≤ (L : ℝ) * ((K : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (he.dist_le_mul x y) L.2
    _ = ((K : ℝ) * (L : ℝ)) * dist x y := by ac_rfl

lemma one_le_max_of_one_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1 ≤ a * b) : 1 ≤ max a b := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left a b)
  by_contra! hh
  have hle := mul_le_mul (le_max_left a b) (le_max_right a b) hb hm
  have hlt := mul_self_lt_mul_self hm hh
  rw [mul_one] at hlt
  exact (not_lt_of_ge (h.trans hle)) hlt

end OMA.P_mo_347929

open OMA.P_mo_347929

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g Kf Kfi Kg Kgi hf hfi hg hgi
  letI : Nontrivial Y := f.symm.nontrivial
  have hF := one_le_constants f hf hfi
  have hG := one_le_constants g hg hgi
  have hMF := one_le_max_of_one_le_mul Kf.2 Kfi.2 hF
  have hMG := one_le_max_of_one_le_mul Kg.2 Kgi.2 hG
  refine ⟨hF, Real.log_nonneg hMF, hg.comp hf, hfi.comp hgi, ?_⟩
  refine le_trans (b := Real.log (max (Kf : ℝ) (Kfi : ℝ) * max (Kg : ℝ) (Kgi : ℝ))) ?_ ?_
  · apply Real.log_le_log
    · have pf := pos_of_mul_pos_left (zero_lt_one.trans_le hF) Kfi.2
      have pg := pos_of_mul_pos_left (zero_lt_one.trans_le hG) Kgi.2
      exact (mul_pos pg pf).trans_le (le_max_left _ _)
    · simp only [NNReal.coe_mul]
      apply max_le
      · rw [mul_comm (Kg : ℝ) (Kf : ℝ)]
        exact mul_le_mul (le_max_left _ _) (le_max_left _ _) Kg.2
          (Kf.2.trans (le_max_left _ _))
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) Kgi.2
          (Kf.2.trans (le_max_left _ _))
  · exact le_of_eq (Real.log_mul (ne_of_gt (zero_lt_one.trans_le hMF))
      (ne_of_gt (zero_lt_one.trans_le hMG)))
