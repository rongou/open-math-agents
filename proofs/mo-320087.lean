import OMAStatements.S_mo_320087

open OMA.S_mo_320087

theorem OMA.solution : type_of% @OMA.S_mo_320087.main := by
  intro c hc
  refine ⟨max 1 (4 * c + 1), le_max_left 1 _, ?_, ?_⟩
  · intro φ hφ1 hφ2
    set a := max 1 (4 * c + 1)
    have ha : 1 ≤ a := le_max_left 1 _
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hcos_nonneg : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨hφ1, hφ2⟩
    have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hden_pos : 0 < a + a⁻¹ * Real.cos φ := by positivity
    unfold gaussCurv kappa1 kappa2
    constructor
    · positivity
    · rw [mul_div_assoc', div_le_iff₀ hden_pos]
      have h1 : a * Real.cos φ ≤ a := mul_le_of_le_one_right (le_of_lt ha_pos) hcos_le
      have h2 : 0 ≤ a⁻¹ * Real.cos φ := by positivity
      linarith
  · set a := max 1 (4 * c + 1)
    have ha : 1 ≤ a := le_max_left 1 _
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have ha_gt : 4 * c < a := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have hinv_le : a⁻¹ ≤ 2 := by
      have h1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      linarith
    rw [max_eq_left hinv_le]
    unfold meanCurv kappa1 kappa2
    rw [Real.cos_zero]
    have hpos : 0 < 1 / (a + a⁻¹ * 1) := by positivity
    linarith
