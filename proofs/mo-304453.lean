import OMAStatements.S_mo_304453

open OMA.S_mo_304453

namespace OMA.P_mo_304453

open MeasureTheory
open scoped ENNReal

lemma dom_trans {X : Type*} [MeasurableSpace X] {a b c : Measure X}
    (h1 : Dominated a b) (h2 : Dominated b c) : Dominated a c := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  refine ⟨C * D, ?_⟩
  rw [Measure.le_iff] at hC hD ⊢
  intro s hs
  have h1 := hC s hs
  have h2 := hD s hs
  simp only [Measure.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc a s ≤ (C : ℝ≥0∞) * b s := h1
    _ ≤ (C : ℝ≥0∞) * ((D : ℝ≥0∞) * c s) := by gcongr
    _ = ((C * D : NNReal) : ℝ≥0∞) * c s := by push_cast; ring

lemma dom_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) {a b : Measure X} (h : Dominated a b) :
    Dominated (a.map f) (b.map f) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  rw [Measure.le_iff] at hC ⊢
  intro s hs
  have := hC _ (hf hs)
  simp only [Measure.smul_apply, smul_eq_mul] at this ⊢
  rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact this

lemma bd_iff {Y : Type*} [MeasurableSpace Y] (ν ρ : Measure Y) [SigmaFinite ρ]
    [SigmaFinite ν] (h : ν ≪ ρ) : BoundedDerivative ν ρ ↔ Dominated ν ρ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [Measure.le_iff]
    intro s hs
    rw [← Measure.setLIntegral_rnDeriv h s, Measure.smul_apply, smul_eq_mul,
      ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae hC)
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    have := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := ρ)
      (f := ν.rnDeriv ρ) (g := fun _ => (C : ℝ≥0∞)) (Measure.measurable_rnDeriv ν ρ)
      (by
        intro s hs _
        rw [Measure.setLIntegral_rnDeriv h s, setLIntegral_const]
        have := (Measure.le_iff.mp hC) s hs
        simpa [Measure.smul_apply, smul_eq_mul] using this)
    exact this

end OMA.P_mo_304453

open OMA.P_mo_304453 in
theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' h1 h2 h3 h4
  have e1 := bd_iff ν (μ.map f) hν
  have e2 := bd_iff ν' (μ'.map f) hν'
  refine ⟨e1, ?_⟩
  rw [e1, e2]
  constructor
  · intro h
    exact dom_trans h4 (dom_trans h (dom_map hf h1))
  · intro h
    exact dom_trans h3 (dom_trans h (dom_map hf h2))
