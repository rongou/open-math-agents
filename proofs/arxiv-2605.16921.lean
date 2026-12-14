import OMAStatements.S_arxiv_2605_16921

open OMA.S_arxiv_2605_16921
open MeasureTheory Set Filter
open scoped ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_16921.main) := by
  intro h
  let E : Configuration 1 := ⟨∅⟩
  let f := Configuration.count (univ : Set (Point 1))
  have hf : Measurable f := by
    apply Measurable.of_comap_le
    exact le_iSup (fun B : {B : Set (Point 1) // MeasurableSet B} =>
      MeasurableSpace.comap (Configuration.count B.val) inferInstance)
      ⟨univ, MeasurableSet.univ⟩
  have hz (S : Configuration 1) : f S = 0 ↔ S = E := by
    change (S.points ∩ univ).encard.toENNReal = 0 ↔ S = E
    cases S
    simp [E]
  have hs : MeasurableSet {S : Configuration 1 | S = E} := by
    have he : {S : Configuration 1 | S = E} = f ⁻¹' {0} := by
      ext S
      exact (hz S).symm
    rw [he]
    exact hf (measurableSet_singleton 0)
  have hae : ∀ᵐ S ∂Measure.dirac E, S = E := (ae_dirac_iff hs).2 rfl
  have hloc : ∀ᵐ S ∂Measure.dirac E, S.locallyFinite := by
    filter_upwards [hae] with S hS
    subst S
    intro K _
    simp [E]
  have hinv : Invariant (Measure.dirac E) := by
    intro A b _
    have heq : Configuration.affine A b =ᵐ[Measure.dirac E] (fun _ => E) := by
      filter_upwards [hae] with S hS
      subst S
      simp [Configuration.affine, E]
    rw [Measure.map_congr heq, Measure.map_const]
    simp
  rcases h 1 (by decide) (Measure.dirac E) inferInstance hloc hinv with hp | hc
  · obtain ⟨η, hη, hi, _⟩ := hp
    have hh := hi univ MeasurableSet.univ
    change (∫⁻ S, f S ∂Measure.dirac E) = (η : ℝ≥0∞) * volume (univ : Set (Point 1)) at hh
    rw [lintegral_dirac' E hf, (hz E).2 rfl] at hh
    have hv : 0 < volume (univ : Set (Point 1)) :=
      isOpen_univ.measure_pos volume univ_nonempty
    exact (mul_ne_zero (by exact_mod_cast (ne_of_gt hη)) (ne_of_gt hv)) hh.symm
  · obtain ⟨ν, _, _, _, γ, hγ, hfst, _, _, hmeet⟩ := hc
    letI := hγ
    have hh : ∀ᵐ S ∂γ.map Prod.fst, S = E := by rw [hfst]; exact hae
    have hzero := (ae_map_iff measurable_fst.aemeasurable hs).1 hh
    have hfalse : ∀ᵐ z ∂γ, False := by
      filter_upwards [hzero, hmeet] with z hZ hM
      simp [hZ, E] at hM
    exact (eventually_const.mp hfalse)
