import OMAStatements.S_mo_460606

open OMA.S_mo_460606

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_460606.main := by
  intro d k N hN sites W hW h0 hfin i ν μ estimate
  have hCm : MeasurableSet (cell sites i) := by
    have : cell sites i = ⋂ j, {x | dist x (sites i) ≤ dist x (sites j)} := by
      ext x; simp [cell]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have hνc : ν = volume[|W] := rfl
  haveI : IsProbabilityMeasure ν := by
    rw [hνc]; exact cond_isProbabilityMeasure_of_finite h0 hfin
  have hμc : μ = Measure.pi (fun _ : Fin N ↦ ν) := rfl
  haveI : IsProbabilityMeasure μ := by rw [hμc]; infer_instance
  set f : EuclideanSpace ℝ (Fin d) → ℝ := (cell sites i).indicator (fun _ => (1:ℝ)) with hf
  have hfm : Measurable f := measurable_const.indicator hCm
  have hbd : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0:ℝ) 1 := ae_of_all _ fun x => by
    simp only [hf, Set.indicator]; split_ifs <;> simp
  have hfL : MemLp f 2 ν := memLp_of_bounded hbd hfm.aestronglyMeasurable 2
  have hfint : ∫ x, f x ∂ν = ν.real (cell sites i) := integral_indicator_one hCm
  have hνC : ν.real (cell sites i) = (volume.real W)⁻¹ * volume.real (W ∩ cell sites i) := by
    rw [hνc, measureReal_def, cond_apply hW, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  have hVpos : 0 < volume.real W := ENNReal.toReal_pos h0 hfin
  have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hest : estimate = fun x => (volume.real W / N) *
      (∑ j : Fin N, (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => f (ω j))) x := by
    funext x; simp only [estimate, Finset.sum_apply, hf]; ring
  have hXL : ∀ j : Fin N, MemLp (fun ω : Fin N → EuclideanSpace ℝ (Fin d) => f (ω j)) 2 μ :=
    fun j => hfL.comp_measurePreserving (measurePreserving_eval _ j)
  have hmean : ∫ x, estimate x ∂μ = volume.real (W ∩ cell sites i) := by
    rw [hest, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (hXL j).integrable one_le_two)]
    have : ∀ j : Fin N, ∫ x, f (x j) ∂μ = ν.real (cell sites i) := fun j => by
      rw [hμc, integral_comp_eval (μ := fun _ : Fin N => ν) (i := j) hfm.aestronglyMeasurable, hfint]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hνC]
    field_simp
  refine ⟨hmean, fun ε hε => ?_⟩
  have hL : MemLp estimate 2 μ := by
    rw [hest]
    exact (memLp_finset_sum' _ fun j _ => hXL j).const_mul _
  have hvar : variance estimate μ ≤ (volume.real W) ^ 2 / (4 * N) := by
    rw [hest, variance_const_mul, hμc, variance_sum_pi (fun _ => hfL)]
    have h1 : variance f ν ≤ ((1 - 0) / 2) ^ 2 := variance_le_sq_of_bounded hbd hfm.aemeasurable
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (volume.real W / N) ^ 2 * (N * variance f ν)
        ≤ (volume.real W / N) ^ 2 * (N * ((1 - 0) / 2) ^ 2) := by gcongr
      _ = (volume.real W) ^ 2 / (4 * N) := by field_simp; ring
  have hcheb := meas_ge_le_variance_div_sq hL hε
  rw [hmean] at hcheb
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  have : (volume.real W) ^ 2 / (4 * N) / ε ^ 2 = (volume.real W) ^ 2 / (4 * N * ε ^ 2) := by
    rw [div_div]
  rw [← this]
  exact div_le_div_of_nonneg_right hvar (by positivity)
