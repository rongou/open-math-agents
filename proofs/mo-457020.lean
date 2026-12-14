import OMAStatements.S_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · have h1 : (fun r : ℝ => -(1 + r) / r ^ (2 * k + 1)) =O[nhdsWithin (1:ℝ) {1}ᶜ] (fun _ => (1:ℝ)) := by
      have : ContinuousAt (fun r : ℝ => -(1 + r) / r ^ (2 * k + 1)) 1 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop); simp
      exact (this.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    have h2 := h1.mul (Asymptotics.isBigO_refl (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2)) (nhdsWithin (1:ℝ) {1}ᶜ))
    refine h2.congr' ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r hr hr0
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
    have hr2 : 1 + r ≠ 0 := by linarith
    have hrp : r ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
    have hr3 : 1 - r ^ 2 ≠ 0 := by
      have : 1 - r ^ 2 = -((r - 1) * (1 + r)) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hr1 hr2)
    field_simp
    ring
  · norm_num
  · rw [Set.mem_uIcc]; left; constructor <;> norm_num
