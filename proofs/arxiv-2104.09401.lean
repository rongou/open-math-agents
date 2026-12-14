import OMAStatements.S_arxiv_2104_09401
import Mathlib

open MeasureTheory Set

lemma OMA.P2104.one (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (a b : ℝ) :
    ∫ x in Ioc a b, G.real (Iic b) - G.real (Iic x) ∂F =
      (F.prod G).real {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} := by
  have hS : MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  rw [measureReal_def (F.prod G), Measure.prod_apply hS]
  have hsec : ∫⁻ x, G (Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b}) ∂F =
      ∫⁻ x in Ioc a b, G (Ioc x b) ∂F := by
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hax : a < x
    · by_cases hxb : x ≤ b
      · rw [indicator_of_mem (show x ∈ Ioc a b from ⟨hax, hxb⟩)]
        congr 1
        ext y
        simp [hax]
      · rw [indicator_of_notMem (fun h => hxb h.2)]
        have : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
          ext y
          simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and,
            not_le]
          intro _ hxy
          linarith [not_le.mp hxb]
        rw [this, measure_empty]
    · rw [indicator_of_notMem (fun h => hax h.1)]
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
        ext y
        simp [hax]
      rw [this, measure_empty]
  rw [hsec]
  have hmeas : Measurable fun x : ℝ => G (Ioc x b) := by
    apply Antitone.measurable
    intro x y hxy
    exact measure_mono (Ioc_subset_Ioc_left hxy)
  rw [← integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall fun x => measure_lt_top _ _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only
  have e : Ioc x b = Iic b \ Iic x := by
    ext z
    simp [and_comm, not_le]
  rw [e, ← measureReal_def, measureReal_diff (Iic_subset_Iic.2 hx.2) measurableSet_Iic]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  exact OMA.P2104.one (F i) (G i) (a i) (b i)
