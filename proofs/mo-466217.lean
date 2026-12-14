import OMAStatements.S_mo_466217

open OMA.S_mo_466217
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_466217.main := by
  classical
  intro K _ _ v μf μArch μ _ _ hsig _ _ _ S hc he hmap g gArch G hg hgArch hG hfac
  letI : MeasurableSpace (FinitePart K) := borel _
  letI : MeasurableSpace (Arch K) := borel _
  letI (w : Prime K) : MeasurableSpace (Local K w) := borel _
  letI : MeasurableSpace (Arch K ⧸ zPlus K) :=
    MeasurableSpace.map QuotientGroup.mk inferInstance
  letI : MeasurableSpace ((FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
    MeasurableSpace.map QuotientGroup.mk inferInstance
  have hq : Measurable (QuotientGroup.mk : FinitePart K × Arch K →
      (FinitePart K × Arch K) ⧸ zPlusAdelic K) :=
    Measurable.of_le_map le_rfl
  have hqa : Measurable (QuotientGroup.mk : Arch K → Arch K ⧸ zPlus K) :=
    Measurable.of_le_map le_rfl
  have hp : Measurable (fun x : (w : S) → Local K w => ∏ w : S, g w (x w)) :=
    Finset.measurable_fun_prod _ (fun w _ => (hg w).comp (measurable_pi_apply w))
  have hfinite : (∫ a, finiteTest K S g a ∂μf) = ∏ w : S, ∫ x, g w x ∂μ w := by
    unfold finiteTest
    rw [integral_indicator hc]
    calc
      _ = ∫ x : (w : S) → Local K w, ∏ w : S, g w (x w)
          ∂((μf.restrict (cylinder K S)).map (fun a => fun w : S => evalFinite K w a)) := by
        symm
        exact integral_map he.aemeasurable hp.aestronglyMeasurable
      _ = _ := by
        rw [hmap]
        exact integral_fintype_prod_eq_prod (fun w : S => g w)
  unfold adelicQuotientMeasure archQuotientMeasure
  rw [integral_map hq.aemeasurable hG.aestronglyMeasurable,
    integral_map hqa.aemeasurable hgArch.aestronglyMeasurable]
  calc
    _ = ∫ p : FinitePart K × Arch K,
        finiteTest K S g p.1 * gArch (QuotientGroup.mk p.2)
        ∂((μf.prod μArch).restrict (Set.univ ×ˢ strip K v)) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rcases p with ⟨a,b⟩
      exact hfac a b
    _ = _ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [integral_prod_mul (μ := μf) (ν := μArch.restrict (strip K v))
        (finiteTest K S g) (fun b : Arch K => gArch (QuotientGroup.mk b)), hfinite]
