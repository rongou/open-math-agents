import OMAStatements.S_mo_389711

open OMA.S_mo_389711

theorem OMA.solution : type_of% @OMA.S_mo_389711.main := by
  intro p ⟨f, _, _, hf⟩
  have h1 := hf (Metric.ball 0 1) measurableSet_ball subset_rfl
  have hle : MeasureTheory.volume (f '' Metric.ball 0 1) ≤ 1 := by
    calc MeasureTheory.volume (f '' Metric.ball 0 1)
        ≤ MeasureTheory.volume (Set.univ : Set Torus) := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := by
        rw [MeasureTheory.Measure.volume_eq_prod, ← Set.univ_prod_univ,
          MeasureTheory.Measure.prod_prod, AddCircle.measure_univ]
        simp
  rw [h1, EuclideanSpace.volume_ball_fin_two] at hle
  have hpi : (1 : ENNReal) < ENNReal.ofReal 1 ^ 2 * ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  exact absurd hle (not_le.2 hpi)
