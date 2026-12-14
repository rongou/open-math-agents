import OMAStatements.S_mo_160264

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_160264

private theorem mean_false : membershipMean false = 1/2 := by
  norm_num [membershipMean, expectation, observed, payoff]

private theorem mean_true : membershipMean true = 1 := by
  norm_num [membershipMean, expectation, observed, payoff]

private theorem hit_value (t : ℝ) :
    hit {x | t < membershipMean x} =
      (if t < 1/2 then 1/2 else 0) + (if t < 1 then 1/2 else 0) := by
  have H : (∃ x ∈ observed false, x ∈ {x | t < membershipMean x}) ↔ t < 1/2 := by
    simp [observed, mean_false]
  have J : (∃ x ∈ observed true, x ∈ {x | t < membershipMean x}) ↔ t < 1 := by
    constructor
    · rintro ⟨x, _, hx⟩
      cases x
      · change t < membershipMean false at hx
        rw [mean_false] at hx
        linarith
      · simpa only [Set.mem_setOf_eq, mean_true] using hx
    · intro h
      exact ⟨true, by simp [observed], by simpa only [Set.mem_setOf_eq,mean_true]⟩
  simp only [hit, expectation, H, J]
  split_ifs <;> norm_num

private theorem interval_indicator_integrable (c : ℝ) :
    Integrable ((Ioo (0:ℝ) c).indicator (fun _ ↦ (1/2:ℝ))) volume := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (ne_of_lt (by simp [Real.volume_Ioo]))

private theorem interval_indicator_integral (c : ℝ) (hc : 0 ≤ c) :
    (∫ t, (Ioo (0:ℝ) c).indicator (fun _ ↦ (1/2:ℝ)) t) = c/2 := by
  rw [integral_indicator measurableSet_Ioo, integral_const, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hc, smul_eq_mul]
  ring

private theorem choquet_value : choquet membershipMean = 3/4 := by
  unfold choquet
  rw [← integral_indicator measurableSet_Ioi]
  have H : (Ioi (0:ℝ)).indicator (fun t ↦ hit {x | t < membershipMean x}) =
      (Ioo (0:ℝ) (1/2)).indicator (fun _ ↦ (1/2:ℝ)) +
        (Ioo (0:ℝ) 1).indicator (fun _ ↦ (1/2:ℝ)) := by
    funext t
    by_cases h : 0 < t
    · simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h, hit_value]
    · simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h]
  rw [H]
  change (∫ t, (Ioo (0:ℝ) (1/2)).indicator (fun _ ↦ (1/2:ℝ)) t +
    (Ioo (0:ℝ) 1).indicator (fun _ ↦ (1/2:ℝ)) t) = _
  rw [integral_add (interval_indicator_integrable _) (interval_indicator_integrable _),
    interval_indicator_integral _ (by norm_num), interval_indicator_integral _ (by norm_num)]
  norm_num

private theorem selector_identity {Ω E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (Z : Ω → E)
    (hY : Integrable Y μ) (hZ : Measurable Z) :
    ∃ g : E → ℝ, Measurable g ∧ Integrable g (Measure.map Z μ) ∧
      (fun ω ↦ g (Z ω)) = μ[Y | mE.comap Z] ∧
      (∀ A : Set E, MeasurableSet A →
        (∫ x in A, g x ∂(Measure.map Z μ)) = ∫ ω in Z ⁻¹' A, Y ω ∂μ) ∧
      (∫ x, g x ∂(Measure.map Z μ)) = ∫ ω, Y ω ∂μ := by
  have hC : StronglyMeasurable[mE.comap Z] (μ[Y | mE.comap Z]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,hgC⟩ := hC.exists_eq_measurable_comp
  have hGI : Integrable g (Measure.map Z μ) := by
    apply (integrable_map_measure hg.aestronglyMeasurable hZ.aemeasurable).2
    rw [← hgC]
    exact integrable_condExp
  refine ⟨g,hg.measurable,hGI,hgC.symm,(and_iff_left_of_imp fun h => by simpa using h _ .univ).2 ?_⟩
  intro A hA
  rw [setIntegral_map hA hg.aestronglyMeasurable hZ.aemeasurable]
  have h := setIntegral_condExp hZ.comap_le hY ⟨A,hA,rfl⟩
  rw [hgC] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_160264.main := by
  have hp : expectation payoff = 1/2 := by norm_num [expectation,payoff]
  refine ⟨⟨hp,mean_false,mean_true,choquet_value,?_⟩, selector_identity⟩
  rintro ⟨g,hg,h⟩
  rw [show g = membershipMean from funext hg, choquet_value, hp] at h
  norm_num at h
