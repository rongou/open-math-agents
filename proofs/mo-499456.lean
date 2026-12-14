import OMAStatements.S_mo_499456
import Mathlib
-- Credit: @pankajarm

theorem OMA.aux_499456 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (G : ℝ → ℝ → A) (hG : Continuous (Function.uncurry G)) :
    Filter.Tendsto
      (fun ε : ℝ => (ε ^ 2)⁻¹ • ∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, G s t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hc := (hG.tendsto (0, 0))
  rw [Metric.tendsto_nhds_nhds] at hc
  obtain ⟨δ, hδ, hδG⟩ := hc (η / 2) (by positivity)
  refine ⟨δ, hδ, fun ε hε hεd => ?_⟩
  have hε0 : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεd
  set c := G 0 0
  have hint : ∀ s, IntervalIntegrable (fun t => G s t) MeasureTheory.volume 0 ε := by
    intro s
    exact (hG.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
  have hF : Continuous (fun s => ∫ t in (0 : ℝ)..ε, G s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 ε
  have hsplit : (∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, G s t)
      = (∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (G s t - c)) + (ε ^ 2) • c := by
    have h1 : ∀ s, (∫ t in (0 : ℝ)..ε, (G s t - c)) = (∫ t in (0 : ℝ)..ε, G s t) - ε • c := by
      intro s
      rw [intervalIntegral.integral_sub (hint s) intervalIntegrable_const]
      simp
    simp_rw [h1]
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const]
    simp [smul_smul, pow_two]
  have hbound : ‖∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (G s t - c)‖ ≤ (η / 2) * ε * ε := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := ε) (C := (η / 2) * ε)
      (f := fun s => ∫ t in (0 : ℝ)..ε, (G s t - c)) ?_
    · simpa [abs_of_pos hε0] using this
    intro s hs
    rw [Set.uIoc_of_le hε0.le] at hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := ε) (C := η / 2) (f := fun t => G s t - c) ?_
    · simpa [abs_of_pos hε0] using this
    intro t ht
    rw [Set.uIoc_of_le hε0.le] at ht
    rw [← dist_eq_norm]
    have hd : dist (s, t) ((0 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos hs.1, abs_of_pos ht.1]
      exact max_lt (lt_of_le_of_lt hs.2 hεd) (lt_of_le_of_lt ht.2 hεd)
    exact (hδG hd).le
  rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, dist_eq_norm,
    add_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  calc (ε ^ 2)⁻¹ * ‖∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (G s t - c)‖
      ≤ (ε ^ 2)⁻¹ * ((η / 2) * ε * ε) := by gcongr
    _ = η / 2 := by field_simp
    _ < η := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_499456.main := by
  intro A _ _ _ πInv Ω πHat h1 h2 h3 h4 h5
  have hG : Continuous (Function.uncurry (fun s t => πInv s t * Ω s t * πHat s t)) :=
    (h1.mul h2).mul h3
  have := OMA.aux_499456 (fun s t => πInv s t * Ω s t * πHat s t) hG
  simpa [h4, h5] using this
