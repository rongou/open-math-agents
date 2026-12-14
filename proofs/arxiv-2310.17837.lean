import OMAStatements.S_arxiv_2310_17837

open OMA.S_arxiv_2310_17837

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837.main := by
  intro F _ _ ψ A B x r hψ hr0 hr1 hx hA hB
  set S := ∑ i, A i.rev * B i with hSdef
  have hri : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hS : ‖S‖ ≤ r⁻¹ * r⁻¹ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hri hri)
    intro i _
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) hri
  have hr2 : r ^ 2 < 1 := by nlinarith
  have h1x : ‖1 - x‖ ≤ r ^ 2 := by rw [norm_sub_rev]; exact hx
  have hxn : 1 ≤ ‖x‖ := by
    have h := IsUltrametricDist.norm_add_le_max x (1 - x)
    rw [add_sub_cancel, norm_one] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hxn; linarith
  have hd : ‖S * (1 - x) / x‖ ≤ 1 := by
    rw [norm_div, norm_mul, div_le_one (by linarith)]
    calc ‖S‖ * ‖1 - x‖ ≤ (r⁻¹ * r⁻¹) * r ^ 2 :=
          mul_le_mul hS h1x (norm_nonneg _) (mul_nonneg hri hri)
      _ = 1 := by field_simp
      _ ≤ ‖x‖ := hxn
  have heq : S / x = S + S * (1 - x) / x := by
    field_simp
    ring
  rw [heq, AddChar.map_add_eq_mul, hψ _ hd, mul_one]
