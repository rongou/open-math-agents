import OMAStatements.S_mo_332357

open OMA.S_mo_332357
open MeasureTheory Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_332357.main := by
  intro V E _ _ _ _ _ _ _ _ μ _ T hT
  let A : Set V := {x | ‖T x‖ < 1}
  let H := homeomorphUnitSphereProd V
  let B : Set (sphere (0 : V) 1 × Ioi (0 : ℝ)) :=
    {p | ‖T (H.symm p : V)‖ < 1}
  have hB : MeasurableSet B := by
    apply IsOpen.measurableSet
    exact isOpen_lt (T.continuous.comp (continuous_subtype_val.comp H.symm.continuous)).norm
      continuous_const
  have hpre : H ⁻¹' B = (Subtype.val : ({0}ᶜ : Set V) → V) ⁻¹' A := by
    ext x
    simp [A, B]
  have himage : (Subtype.val : ({0}ᶜ : Set V) → V) ''
      (H ⁻¹' B) = A \ {0} := by
    rw [hpre, image_preimage_eq_inter_range, Subtype.range_coe, sdiff_eq]
  have hn : 0 < Module.finrank ℝ V := Module.finrank_pos
  calc
    μ A = μ (A \ {0}) := (measure_sdiff_null (measure_singleton (0 : V))).symm
    _ = (μ.comap (Subtype.val : ({0}ᶜ : Set V) → V)) (H ⁻¹' B) := by
      rw [comap_subtype_coe_apply (measurableSet_singleton _).compl, himage]
    _ = (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) B :=
      μ.measurePreserving_homeomorphUnitSphereProd.measure_preimage hB.nullMeasurableSet
    _ = _ := by
      rw [Measure.prod_apply hB]
      apply lintegral_congr
      intro u
      have hu : (u : V) ≠ 0 := ne_zero_of_mem_sphere (show (1 : ℝ) ≠ 0 by norm_num) u
      have hp : 0 < ‖T (u : V)‖ := norm_pos_iff.mpr (fun h => hu (hT (h.trans T.map_zero.symm)))
      let r : Ioi (0 : ℝ) := ⟨‖T (u : V)‖⁻¹, inv_pos.mpr hp⟩
      have hf : Prod.mk u ⁻¹' B = Iio r := by
        ext y
        change ‖T (H.symm (u, y) : V)‖ < 1 ↔ (y : ℝ) < ‖T (u : V)‖⁻¹
        simp only [H, homeomorphUnitSphereProd_symm_apply_coe, T.map_smul, norm_smul,
          Real.norm_eq_abs, abs_of_pos (show 0 < (y : ℝ) from y.property)]
        rw [inv_eq_one_div, lt_div_iff₀ hp]
      rw [hf, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn, Nat.cast_pred hn]
      simp [r]
