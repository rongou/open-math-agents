import OMAStatements.S_mo_100261

open OMA.S_mo_100261
open Set MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hBc hBconv hμ hv0 hv1
  intro t
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hnR : (0:ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t < 1 := Real.rpow_lt_one hv0.le hv1 (by positivity)
  have h1t : (1 - t) ≠ 0 := by linarith
  have htn : t ^ (Module.finrank ℝ E) = v := by
    show (v ^ (1 / (Module.finrank ℝ E : ℝ))) ^ (Module.finrank ℝ E) = v
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hv0.le hn.ne'
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hμ
  · intro c hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sample
      exact (hBc.smul t).vadd _
    · unfold sample
      exact (hBconv.smul t).vadd _
    · intro x hx
      simp only [sample, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add] at hx
      obtain ⟨y, ⟨b, hb, rfl⟩, rfl⟩ := hx
      exact hBconv hc hb (by linarith) ht0.le (by ring)
    · unfold sample
      rw [measure_vadd, Measure.addHaar_smul, hμ, mul_one, htn, abs_of_pos hv0]
  · intro p hp
    rw [Measure.restrict_apply' hBc.measurableSet]
    congr 1
    ext c
    simp only [sample, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, Set.mem_vadd_set,
      Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨y, ⟨b, hb, rfl⟩, rfl⟩, hc⟩
      refine ⟨hc, b, hb, ?_⟩
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]
    · rintro ⟨hc, b, hb, rfl⟩
      refine ⟨⟨t • b, ⟨b, hb, rfl⟩, ?_⟩, hc⟩
      rw [smul_smul, mul_inv_cancel₀ h1t, one_smul, sub_add_cancel]
