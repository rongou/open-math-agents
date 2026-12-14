import OMAStatements.S_mo_283673

open OMA.S_mo_283673

theorem OMA.solution : type_of% @OMA.S_mo_283673.main := by
  intro X _ _ Λ
  constructor
  · rintro ⟨ε, hε, h⟩
    by_cases hs : Λ.support.Nonempty
    · obtain ⟨x0, hx0⟩ := hs
      have hpos : ∀ r : ℝ, 0 < r →
          0 < Λ (Metric.ball x0 r) ∧ Λ (Metric.ball x0 r) < ⊤ := by
        intro r hr
        have := h r hr x0 hx0 x0 hx0
        constructor
        · exact lt_of_le_of_lt zero_le this
        · by_contra hc
          rw [not_lt, top_le_iff] at hc
          rw [hc, ENNReal.mul_top hε.ne'] at this
          exact lt_irrefl _ this
      have hεtop : ε ≠ ⊤ := by
        rintro rfl
        have := h 1 one_pos x0 hx0 x0 hx0
        rw [ENNReal.top_mul (hpos 1 one_pos).1.ne'] at this
        exact not_top_lt this
      refine ⟨fun r => Λ (Metric.ball x0 r), ?_, ?_, max 1 ε⁻¹, le_max_left _ _, ?_, ?_⟩
      · intro r s hrs
        exact MeasureTheory.measure_mono (Metric.ball_subset_ball hrs)
      · intro r
        exact hpos r r.2
      · exact max_lt ENNReal.one_lt_top (ENNReal.inv_lt_top.mpr hε)
      · intro r x hx
        have h1 := h r r.2 x hx x0 hx0
        have h2 := h r r.2 x0 hx0 x hx
        constructor
        · have hk : (max 1 ε⁻¹)⁻¹ ≤ ε := ENNReal.inv_le_iff_inv_le.mpr (le_max_right _ _)
          calc (max 1 ε⁻¹)⁻¹ * Λ (Metric.ball x0 r) ≤ ε * Λ (Metric.ball x0 r) := by
                gcongr
            _ ≤ Λ (Metric.ball x r) := h1.le
        · calc Λ (Metric.ball x r) = ε⁻¹ * (ε * Λ (Metric.ball x r)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hε.ne' hεtop, one_mul]
            _ ≤ max 1 ε⁻¹ * Λ (Metric.ball x0 r) := by
                exact mul_le_mul' (le_max_right _ _) h2.le
    · refine ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => ⟨one_pos, ENNReal.one_lt_top⟩, 1, le_rfl,
        ENNReal.one_lt_top, ?_⟩
      intro r x hx
      exact absurd ⟨x, hx⟩ hs
  · rintro ⟨V, hV, hVb, K, hK1, hKt, hb⟩
    have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos hK1).ne'
    have hKi0 : K⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hKt.ne
    have hKit : K⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hK0
    have hKK : K⁻¹ * K = 1 := ENNReal.inv_mul_cancel hK0 hKt.ne
    refine ⟨K⁻¹ * K⁻¹ / 2, ?_, ?_⟩
    · exact ENNReal.div_pos (mul_ne_zero hKi0 hKi0) (by norm_num)
    · intro r hr x hx y hy
      obtain ⟨hv0, hvt⟩ := hVb ⟨r, hr⟩
      obtain ⟨hx1, _⟩ := hb ⟨r, hr⟩ x hx
      obtain ⟨_, hy2⟩ := hb ⟨r, hr⟩ y hy
      have hne0 : K⁻¹ * V ⟨r, hr⟩ ≠ 0 := mul_ne_zero hKi0 hv0.ne'
      have hnet : K⁻¹ * V ⟨r, hr⟩ ≠ ⊤ := ENNReal.mul_ne_top hKit hvt.ne
      calc K⁻¹ * K⁻¹ / 2 * Λ (Metric.ball y r) ≤ K⁻¹ * K⁻¹ / 2 * (K * V ⟨r, hr⟩) := by
            exact mul_le_mul' le_rfl hy2
        _ = K⁻¹ * V ⟨r, hr⟩ / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            calc K⁻¹ * K⁻¹ * 2⁻¹ * (K * V ⟨r, hr⟩) = K⁻¹ * V ⟨r, hr⟩ * 2⁻¹ * (K⁻¹ * K) := by ring
              _ = K⁻¹ * V ⟨r, hr⟩ * 2⁻¹ := by rw [hKK, mul_one]
        _ < K⁻¹ * V ⟨r, hr⟩ := ENNReal.half_lt_self hne0 hnet
        _ ≤ Λ (Metric.ball x r) := hx1
