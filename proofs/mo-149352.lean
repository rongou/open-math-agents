import OMAStatements.S_mo_149352

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_149352.main := by
  intro n hn p hp
  refine ⟨fun _ => (1 : ℝ), locallyIntegrable_const 1, ?_, ?_⟩
  · have h0 : ∀ x : Fin n → ℝ, OMA.S_mo_149352.sharpMaximal (fun _ => (1 : ℝ)) x = 0 := by
      intro x
      unfold OMA.S_mo_149352.sharpMaximal
      refine le_antisymm (iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun _ => ?_) zero_le
      have := isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volume) (x := c) (r := r)).ne
      have : NeZero (volume.restrict (Metric.ball c r)) :=
        ⟨by simp [Measure.restrict_eq_zero, hr]⟩
      simp [average_const]
    simp only [h0]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [memLp_const_iff (by simp; linarith) ENNReal.ofReal_ne_top]
    simp [volume_pi]
