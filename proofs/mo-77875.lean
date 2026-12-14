import OMAStatements.S_mo_77875
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_77875.main := by
  intro n hn
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let a : S → S := fun x => ⟨-x.1, by simp [S]⟩
  have ha : Isometry a := fun x y => isometry_neg x.1 y.1
  have hs : a.Surjective := fun y => ⟨a y, Subtype.ext (neg_neg _)⟩
  refine ⟨id, continuous_id, ?_, ?_⟩
  · have := integral_map (μ := μH[(n:ℝ) - 1]) ha.continuous.measurable.aemeasurable continuous_subtype_val.aestronglyMeasurable
    rw [ha.map_hausdorffMeasure (.inr hs), hs.range_eq, Measure.restrict_univ, integral_neg] at this
    simpa [eq_neg_iff_add_eq_zero, ← two_smul ℝ] using this
  · rintro ⟨u, hu⟩
    let x : S := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [S]⟩
    have := congrArg (inner ℝ · x.1) (hu x)
    simp [x, OMA.S_mo_77875.surfaceGradient, inner_sub_left, real_inner_smul_left] at this
