import OMAStatements.S_mo_48971

namespace OMA.P_mo_48971

open MeasureTheory

private lemma bind_add_smul {X : Type} [MeasurableSpace X]
    (P : X → Measure X) (hP : Measurable P) (c₁ c₂ : ENNReal) (μ₁ μ₂ : Measure X) :
    (c₁ • μ₁ + c₂ • μ₂).bind P = c₁ • μ₁.bind P + c₂ • μ₂.bind P := by
  ext s hs
  rw [Measure.bind_apply hs hP.aemeasurable]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    Measure.bind_apply hs hP.aemeasurable, Measure.bind_apply hs hP.aemeasurable]
  simp only [smul_eq_mul]

end OMA.P_mo_48971

theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP hPa hPb
  refine ⟨?_, ?_⟩
  · intro p hp0 hp1
    have hprob : MeasureTheory.IsProbabilityMeasure (OMA.S_mo_48971.boundaryMix a b p) := by
      refine ⟨?_⟩
      simp only [OMA.S_mo_48971.boundaryMix, MeasureTheory.Measure.add_apply,
        MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]
      simp
    have hinv : (OMA.S_mo_48971.boundaryMix a b p).bind P = OMA.S_mo_48971.boundaryMix a b p := by
      unfold OMA.S_mo_48971.boundaryMix
      rw [OMA.P_mo_48971.bind_add_smul P hP,
        MeasureTheory.Measure.dirac_bind hP a,
        MeasureTheory.Measure.dirac_bind hP b,
        hPa, hPb]
    exact ⟨hprob, hinv⟩
  · intro p q hp0 _ hq0 _ heq
    have hval := congrArg (fun μ : MeasureTheory.Measure X => μ {a}) heq
    simp only [OMA.S_mo_48971.boundaryMix, MeasureTheory.Measure.add_apply,
      MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton a),
      Set.indicator_of_mem (Set.mem_singleton a),
      Set.indicator_of_notMem (by simpa using hab.symm : b ∉ ({a} : Set X)),
      Pi.one_apply, mul_one, mul_zero, add_zero] at hval
    exact (ENNReal.ofReal_eq_ofReal_iff hp0 hq0).1 hval
