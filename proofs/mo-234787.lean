import OMAStatements.S_mo_234787
import Mathlib

namespace OMA.W278

open MeasureTheory ProbabilityTheory OMA.S_mo_234787

theorem PS (q : Ω → Prop) [DecidablePred q] :
    P {ω | q ω} = ((Finset.univ.filter q).card : ENNReal) * (36 : ENNReal)⁻¹ := by
  rw [show {ω | q ω} = ((Finset.univ.filter q : Finset Ω) : Set Ω) by ext; simp, P, PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  congr 2

theorem Pprob : IsProbabilityMeasure P := by
  rw [P]; infer_instance

theorem arith (A B C : ℕ) (h : A * 36 = B * C) :
    (A : ENNReal) * (36 : ENNReal)⁻¹ = ((B : ENNReal) * (36 : ENNReal)⁻¹) * ((C : ENNReal) * (36 : ENNReal)⁻¹) := by
  have hc : (A : ENNReal) * 36 = B * C := by exact_mod_cast h
  rw [mul_mul_mul_comm, ← hc, mul_assoc (A : ENNReal), ← mul_assoc 36, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem indep_of_count {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
    (f : Ω → β) (g : Ω → γ)
    (h : ∀ b c, (Finset.univ.filter (fun ω => f ω = b ∧ g ω = c)).card * 36 =
      (Finset.univ.filter (fun ω => f ω = b)).card * (Finset.univ.filter (fun ω => g ω = c)).card) :
    IndepFun f g P := by
  have := Pprob
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  apply Measure.ext_of_singleton
  rintro ⟨b, c⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply (hf.prodMk hg) ((measurableSet_singleton b).prod (measurableSet_singleton c)),
    Measure.map_apply hf (measurableSet_singleton _), Measure.map_apply hg (measurableSet_singleton _)]
  change P {ω | f ω = b ∧ g ω = c} = P {ω | f ω = b} * P {ω | g ω = c}
  rw [PS, PS, PS]
  exact arith _ _ _ (h b c)

end OMA.W278

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234787.main := by
  refine ⟨OMA.W278.Pprob, ?_, ?_, ?_, ?_⟩
  · apply OMA.W278.indep_of_count
    decide
  · intro s _
    exact ⟨OMA.S_mo_234787.Y ⁻¹' s, (Set.toFinite _).measurableSet, rfl⟩
  · apply OMA.W278.indep_of_count
    decide
  · intro h
    obtain ⟨t, _, ht⟩ := h (measurableSet_singleton true)
    have h1 := Set.ext_iff.mp ht ((0 : Fin 6), (0 : Fin 6))
    have h2 := Set.ext_iff.mp ht ((0 : Fin 6), (1 : Fin 6))
    simp [OMA.S_mo_234787.X₁, OMA.S_mo_234787.Y] at h1 h2
    tauto
