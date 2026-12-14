import OMAStatements.S_mo_307806
import Mathlib

namespace OMAsol307806
open MeasureTheory Cardinal NNReal

theorem exists_nonmeas : ∃ S : Set ℝ≥0, ¬ MeasurableSet S := by
  by_contra h
  push_neg at h
  obtain ⟨b, hbc, hb⟩ : ∃ b : Set (Set ℝ≥0), b.Countable ∧
      (inferInstance : MeasurableSpace ℝ≥0) = MeasurableSpace.generateFrom b := by
    first
    | exact MeasurableSpace.CountablyGenerated.isCountablyGenerated
    | exact ⟨_, TopologicalSpace.countable_countableBasis ℝ≥0,
        by rw [NNReal.measurableSpace.eq_1]; exact (TopologicalSpace.isBasis_countableBasis ℝ≥0).borel_eq_generateFrom⟩
  have hb' : Cardinal.mk b ≤ Cardinal.continuum := hbc.le_aleph0.trans aleph0_le_continuum
  have h1 : Cardinal.mk {t : Set ℝ≥0 | @MeasurableSet ℝ≥0 (MeasurableSpace.generateFrom b) t} ≤ Cardinal.continuum := by
    first
    | exact MeasurableSpace.cardinal_measurableSet_le_continuum hb'
    | exact (MeasurableSpace.cardinal_measurableSet_le b).trans
        (by rw [Cardinal.two_power_aleph0]; exact max_le hb' le_rfl)
  rw [← hb] at h1
  have h2 : Cardinal.mk (Set NNReal) ≤ Cardinal.continuum := by
    refine le_trans ?_ h1
    exact Cardinal.mk_le_of_injective (f := fun s => (⟨s, h s⟩ : {t : Set NNReal | MeasurableSet t}))
      (fun a b hab => by simpa using hab)
  have h3 : Cardinal.continuum ≤ Cardinal.mk NNReal := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun x : ℝ => Real.toNNReal (Real.exp x))
      (fun a b hab => by
        have := congrArg (fun y : ℝ≥0 => (y : ℝ)) hab
        simp [Real.coe_toNNReal _ (Real.exp_pos _).le] at this
        exact this)
  rw [Cardinal.mk_set] at h2
  have := Cardinal.cantor Cardinal.continuum
  have h4 : (2:Cardinal) ^ Cardinal.continuum ≤ 2 ^ Cardinal.mk NNReal := Cardinal.power_le_power_left two_ne_zero h3
  exact absurd (h4.trans h2) (not_le.mpr this)

end OMAsol307806

open MeasureTheory NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_307806.main := by
  intro H
  obtain ⟨S, hS⟩ := OMAsol307806.exists_nonmeas
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
    ⟨fun _ => ⊤, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  let X : ℝ≥0 → Bool → ℝ := fun t ω => if ω then 0 else S.indicator 1 t
  have hP := H Bool ⊤ (Measure.dirac true) ℱ X ?_ ?_ ?_
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ MeasurableSet (S ∩ Set.Iic (n : ℝ≥0)) := by
      by_contra hc
      push_neg at hc
      apply hS
      have : S = ⋃ n : ℕ, S ∩ Set.Iic (n : ℝ≥0) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_ge x
          exact ⟨n, hx, hn⟩
        · rintro ⟨n, hx, _⟩; exact hx
      rw [this]
      exact MeasurableSet.iUnion hc
    apply hn
    have hg : Measurable (fun s : Set.Iic (n : ℝ≥0) => ((s, false) : Set.Iic (n : ℝ≥0) × Bool)) :=
      measurable_id.prodMk measurable_const
    have hc := Measurable.comp (hP (n : ℝ≥0)) hg
    have hpre : MeasurableSet ((fun s : Set.Iic (n : ℝ≥0) => X s.1 false) ⁻¹' {1}) :=
      hc (measurableSet_singleton 1)
    have heq : Subtype.val '' ((fun s : Set.Iic (n : ℝ≥0) => X s.1 false) ⁻¹' {1})
        = S ∩ Set.Iic (n : ℝ≥0) := by
      ext x
      simp only [X, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨?_, s.2⟩
        by_contra hx
        simp [Set.indicator_of_notMem hx] at hs
      · rintro ⟨hx, hx2⟩
        exact ⟨⟨x, hx2⟩, by simp [Set.indicator_of_mem hx], rfl⟩
    rw [← heq]
    exact MeasurableSet.subtype_image measurableSet_Iic hpre
  · refine ⟨fun _ _ => MeasurableSpace.measurableSet_top, ?_⟩
    first
    | exact ⟨fun _ => le_top⟩
    | exact ⟨le_of_eq (by ext; simp)⟩
    | (constructor; intro t; exact le_top)
  · intro t
    exact (@measurable_from_top Bool ℝ _ (X t))
  · rw [ae_dirac_iff (MeasurableSpace.measurableSet_top)]
    intro t
    simp only [X, if_true]
    exact ⟨continuousWithinAt_const, ⟨0, tendsto_const_nhds⟩⟩
