import OMAStatements.S_mo_41855

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_41855.Helpers

private lemma isProbabilityMeasure_stationaryLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ) (hqi : Integrable q μ) (hqpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) :
    IsProbabilityMeasure (stationaryLaw μ q) := by
  refine ⟨?_⟩
  rw [stationaryLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[μ] fun x => q x / normalizer μ q :=
    hqpos.mono fun x hx => div_nonneg hx.le hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hqi.div_const _) hnn, integral_div]
  change ENNReal.ofReal (normalizer μ q / normalizer μ q) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

private lemma integrable_div_stationaryLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ) (hqm : Measurable q) (hqpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) (f : α → ℝ) (hfi : Integrable f μ) :
    Integrable (fun x => f x / q x) (stationaryLaw μ q) := by
  have hwm : Measurable (fun x => ENNReal.ofReal (q x / normalizer μ q)) :=
    (hqm.div_const _).ennreal_ofReal
  have hwlt : ∀ᵐ x ∂μ, ENNReal.ofReal (q x / normalizer μ q) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [stationaryLaw, integrable_withDensity_iff_integrable_smul' hwm hwlt]
  refine (hfi.div_const (normalizer μ q)).congr ?_
  filter_upwards [hqpos] with x hx
  have hnn : 0 ≤ q x / normalizer μ q := div_nonneg hx.le hZ.le
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
  field_simp [hx.ne', hZ.ne']

private lemma integral_div_stationaryLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (q : α → ℝ) (hqm : Measurable q) (hqpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) (f : α → ℝ) :
    (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q := by
  have hwm : Measurable (fun x => ENNReal.ofReal (q x / normalizer μ q)) :=
    (hqm.div_const _).ennreal_ofReal
  have hwlt : ∀ᵐ x ∂μ, ENNReal.ofReal (q x / normalizer μ q) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [stationaryLaw, integral_withDensity_eq_integral_toReal_smul hwm hwlt]
  have hcongr : (fun x => (ENNReal.ofReal (q x / normalizer μ q)).toReal • (f x / q x)) =ᵐ[μ]
      fun x => f x / normalizer μ q := by
    filter_upwards [hqpos] with x hx
    have hnn : 0 ≤ q x / normalizer μ q := div_nonneg hx.le hZ.le
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    field_simp [hx.ne', hZ.ne']
  rw [integral_congr_ae hcongr, integral_div]

private lemma uniform_equiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμpos : 0 < μ.real univ)
    (π : Measure α) [IsProbabilityMeasure π] (v : ℝ) :
    (∀ f : α → ℝ, Integrable f μ → (∫ x, f x ∂μ) = v * (∫ x, f x ∂π)) ↔
      v = μ.real univ ∧ π = stationaryLaw μ (fun _ => 1) := by
  have hnorm : normalizer μ (fun _ => 1) = μ.real univ := by
    simp [normalizer]
  have hsl : stationaryLaw μ (fun _ => 1) = ENNReal.ofReal (1 / μ.real univ) • μ := by
    rw [stationaryLaw, hnorm, withDensity_const]
  constructor
  · intro h
    have hv : v = μ.real univ := by
      have h1 := h (fun _ => 1) (integrable_const 1)
      simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
      linarith
    refine ⟨hv, ?_⟩
    ext s hs
    have hind := h (s.indicator (fun _ => (1 : ℝ))) ((integrable_const (1 : ℝ)).indicator hs)
    simp only [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at hind
    rw [hv] at hind
    have hπs : π.real s = μ.real s / μ.real univ := by
      field_simp [hμpos.ne']
      linarith
    rw [hsl, Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := π) (s := s),
      ← ofReal_measureReal (μ := μ) (s := s), hπs,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hμpos.le)]
    congr 1
    ring
  · rintro ⟨rfl, rfl⟩ f _
    rw [hsl, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hμpos.le)]
    field_simp [hμpos.ne']

end OMA.S_mo_41855.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  constructor
  · intro μ q hqm hqi hqpos hZ
    refine ⟨OMA.S_mo_41855.Helpers.isProbabilityMeasure_stationaryLaw μ q hqi hqpos hZ, ?_⟩
    intro f hfi
    have hint : Integrable (fun x => f x / q x) (OMA.S_mo_41855.stationaryLaw μ q) :=
      OMA.S_mo_41855.Helpers.integrable_div_stationaryLaw μ q hqm hqpos hZ f hfi
    have hval : (∫ x, f x / q x ∂ OMA.S_mo_41855.stationaryLaw μ q) =
        (∫ x, f x ∂μ) / OMA.S_mo_41855.normalizer μ q :=
      OMA.S_mo_41855.Helpers.integral_div_stationaryLaw μ q hqm hqpos hZ f
    refine ⟨hint, hval, ?_, hint.const_mul _, ?_, ?_⟩
    · filter_upwards [hqpos] with x hx
      field_simp [hx.ne', hZ.ne']
    · rw [integral_const_mul, hval]
      field_simp [hZ.ne']
    · intro sample hlimf
      refine ⟨?_, ?_⟩
      · have hmul := hlimf.const_mul (OMA.S_mo_41855.normalizer μ q)
        rw [hval, mul_div_cancel₀ _ hZ.ne'] at hmul
        exact hmul
      · intro r hri hrint hlimr
        have hrval : (∫ x, r x / q x ∂ OMA.S_mo_41855.stationaryLaw μ q) =
            1 / OMA.S_mo_41855.normalizer μ q := by
          rw [OMA.S_mo_41855.Helpers.integral_div_stationaryLaw μ q hqm hqpos hZ r, hrint]
        have hrpos : 0 < ∫ x, r x / q x ∂ OMA.S_mo_41855.stationaryLaw μ q := by
          rw [hrval]
          exact one_div_pos.mpr hZ
        refine ⟨hlimr.eventually (eventually_gt_nhds hrpos), ?_⟩
        have hdiv := hlimf.div hlimr hrpos.ne'
        have key : (∫ x, f x ∂μ) / OMA.S_mo_41855.normalizer μ q /
            (1 / OMA.S_mo_41855.normalizer μ q) = ∫ x, f x ∂μ := by
          field_simp [hZ.ne']
        rw [hval, hrval, key] at hdiv
        exact hdiv
  · intro μ _ hμpos π _ v
    exact OMA.S_mo_41855.Helpers.uniform_equiv μ hμpos π v
