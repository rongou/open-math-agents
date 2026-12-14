import OMAStatements.S_mo_140594

open MeasureTheory Set Metric Bornology OMA.S_mo_140594
open scoped ENNReal

private theorem finiteOnCompacts_add {n : ℕ} (a b : Measure (Space n))
    [IsFiniteMeasureOnCompacts a] [IsFiniteMeasureOnCompacts b] :
    IsFiniteMeasureOnCompacts (a + b) := by
  constructor
  intro K hK
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩

private theorem localize_restrict {n : ℕ} (d : RadonDifference n)
    {A B : Set (Space n)} (hA : IsBounded A) (hB : IsBounded B)
    (hAm : MeasurableSet A) (hAB : A ⊆ B) :
    (d.localize hB).restrict A = d.localize hA := by
  simp only [RadonDifference.localize, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hAm, Measure.restrict_restrict_of_subset hAB]

theorem OMA.solution : type_of% @OMA.S_mo_140594.main := by
  intro n p _ μ ν hμ hν
  have := μ.pos_finite
  have := μ.neg_finite
  have := ν.pos_finite
  have := ν.neg_finite
  let σ : RadonDifference n :=
    ⟨μ.pos + ν.pos, μ.neg + ν.neg, finiteOnCompacts_add _ _, finiteOnCompacts_add _ _⟩
  have hlocal (B : Set (Space n)) (hB : IsBounded B) :
      σ.localize hB = μ.localize hB + ν.localize hB := by
    have := finiteRestriction μ.pos hB
    have := finiteRestriction μ.neg hB
    have := finiteRestriction ν.pos hB
    have := finiteRestriction ν.neg hB
    simp only [RadonDifference.localize, σ, Measure.restrict_add, Measure.toSignedMeasure_add,
      add_sub_add_comm]
  have hnorm : morreyNorm p σ ≤ morreyNorm p μ + morreyNorm p ν := by
    refine iSup_le fun x => iSup_le fun r => ?_
    rw [hlocal]
    have hvariation := Measure.le_iff'.mp
      (VectorMeasure.variation_add_le
        (μ := μ.localize (isBounded_ball (x := x) (r := r)))
        (ν := ν.localize (isBounded_ball (x := x) (r := r)))) (ball x r)
    rw [Measure.add_apply] at hvariation
    calc
      _ ≤ _ := mul_le_mul' le_rfl hvariation
      _ = _ := mul_add _ _ _
      _ ≤ _ := by
        apply add_le_add <;> apply le_iSup_of_le x <;> apply le_iSup_of_le r <;> exact le_rfl
  exact ⟨σ, hlocal, fun _ _ hA hB => localize_restrict σ hA hB, hnorm,
    hnorm.trans_lt (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩)⟩
