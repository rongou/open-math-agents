import OMAStatements.S_mo_389620
import Mathlib
open MeasureTheory Set OMA.S_mo_389620
private theorem expandH {n r} (H : V n →ₗ[ℝ] V r) (x : V n) (j : Fin r) : H x j = ∑ i, H (Pi.single i 1) j * x i := by
  have e : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp [Finset.sum_apply, mul_comm]
private theorem intBound {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {f : α → ℝ} (hm : AEStronglyMeasurable f P) (hb : ∀ᵐ s ∂P, f s ∈ Icc 0 1) : Integrable f P := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) hm
  filter_upwards [hb] with s hs
  simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2

theorem OMA.solution : type_of% @OMA.S_mo_389620.main := by
  classical
  intro n r hr H hH P inst a ha
  constructor
  · rintro ⟨f, hm, hf, he⟩
    let μ := fun i => P.withDensity (fun s => ENNReal.ofReal (f s i))
    have hb (i : Fin n) (s : Z H) : f s i ∈ Icc 0 1 := ⟨(hf s).1.1 i, (hf s).1.2 i⟩
    have hi i := intBound (hm i) (Filter.Eventually.of_forall (hb i))
    have eqm i (B : Set (Z H)) (hB : MeasurableSet B) : (μ i B).toReal = ∫ s in B, f s i ∂P := by
      rw [show μ i B = _ from withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (Filter.Eventually.of_forall fun s => (hb i s).1), ENNReal.toReal_ofReal (integral_nonneg fun s => (hb i s).1)]
    refine ⟨μ, ?_, fun i => by simpa [he] using eqm i univ MeasurableSet.univ, ?_⟩
    · intro i
      apply Measure.le_iff.mpr
      intro B hB
      rw [show μ i B = _ from withDensity_apply _ hB]
      calc
        _ ≤ ∫⁻ _ in B, (1 : ENNReal) ∂P := lintegral_mono fun s => by simpa using ENNReal.ofReal_le_ofReal (hb i s).2
        _ = _ := by simp
    · intro B hB j
      simp_rw [eqm _ B hB, ← integral_const_mul]
      rw [← integral_finsetSum]
      · apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s => by
          change (∑ i, H (Pi.single i 1) j * f s i) = s.val j
          rw [← expandH, (hf s).2]
      · intro i _
        exact (hi i).integrableOn.const_mul _
  · rintro ⟨μ, hle, hmass, hbal⟩
    haveI (i : Fin n) : IsFiniteMeasure (μ i) := isFiniteMeasure_of_le P (hle i)
    let g := fun (s : Z H) i => ((μ i).rnDeriv P s).toReal
    have hm i : Measurable (fun s => g s i) := ((μ i).measurable_rnDeriv P).ennreal_toReal
    have hb i : ∀ᵐ s ∂P, g s i ∈ Icc 0 1 := by
      filter_upwards [Measure.rnDeriv_le_one_of_le (hle i)] with s hs
      exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs⟩
    have hi i := intBound (hm i).aestronglyMeasurable (hb i)
    have eqm i (B : Set (Z H)) (hB : MeasurableSet B) : ∫ s in B, g s i ∂P = (μ i B).toReal := by
      have e := congrArg (fun m : Measure (Z H) => m B) (Measure.withDensity_rnDeriv_eq (μ i) P (Measure.absolutelyContinuous_of_le (hle i)))
      simp only [withDensity_apply _ hB] at e
      rw [← e, ← integral_toReal]
      · exact ((μ i).measurable_rnDeriv P).aemeasurable
      · exact ae_restrict_of_ae (Measure.rnDeriv_lt_top (μ i) P)
    have hlin (j : Fin r) : Integrable (fun s => ∑ i, H (Pi.single i 1) j * g s i) P := integrable_finsetSum _ fun i _ => (hi i).const_mul _
    have hj (j : Fin r) : (fun s => H (g s) j) =ᵐ[P] fun s => s.val j := by
      have heq : (fun s => H (g s) j) = (fun s => ∑ i, H (Pi.single i 1) j * g s i) := by
        funext s
        exact expandH H (g s) j
      rw [heq]
      apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hlin j)
      · have hc : IsCompact (H '' cube n) := isCompact_Icc.image H.continuous_of_finiteDimensional
        haveI : CompactSpace (Z H) := isCompact_iff_compactSpace.mp hc
        apply Continuous.integrable_of_hasCompactSupport
        · exact (continuous_apply j).comp continuous_subtype_val
        · exact HasCompactSupport.of_compactSpace _
      · intro B hB _
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul, eqm _ B hB]
          exact hbal B hB j
        · intro i _
          exact (hi i).integrableOn.const_mul _
    have hgood : ∀ᵐ s ∂P, g s ∈ cube n ∧ H (g s) = s.val := by
      filter_upwards [ae_all_iff.mpr hb, ae_all_iff.mpr hj] with s hs ht
      exact ⟨⟨fun i => (hs i).1, fun i => (hs i).2⟩, funext ht⟩
    choose k hk using fun s : Z H => s.property
    let f := fun s => if g s ∈ cube n ∧ H (g s) = s.val then g s else k s
    have ef : f =ᵐ[P] g := hgood.mono fun s hs => if_pos hs
    refine ⟨f, fun i => (hm i).aestronglyMeasurable.congr (ef.mono fun s hs => congrFun hs.symm i), ?_, ?_⟩
    · intro s
      dsimp [f]
      split <;> rename_i h
      · exact h
      · exact hk s
    · intro i
      rw [integral_congr_ae (ef.mono fun s hs => congrFun hs i)]
      simpa using (eqm i univ MeasurableSet.univ).trans (hmass i)
