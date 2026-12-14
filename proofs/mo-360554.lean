import OMAStatements.S_mo_360554

open MeasureTheory
open scoped NNReal

namespace OMA.ScanWindow

open OMA.S_mo_360554

private def candidate {k : ℕ} (τ : ℝ) (x : Fin k → ℝ) :
    Option (Fin k ⊕ Fin k) → ℝ
  | none => 0
  | some (Sum.inl i) => x i
  | some (Sum.inr i) => x i - τ

private theorem window_iff_candidate (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) :
    window T τ n k x ↔ ∃ j : Option (Fin k ⊕ Fin k),
      0 ≤ candidate τ x j ∧ candidate τ x j + τ ≤ T ∧
        (Finset.univ.filter (fun i : Fin k =>
          candidate τ x j < x i ∧ x i ≤ candidate τ x j + τ)).card = n := by
  classical
  constructor
  · rintro ⟨t, ht₀, htT, hc⟩
    -- The last breakpoint at or before t preserves both endpoint tests.
    let s := (Finset.univ.image (candidate τ x)).filter (· ≤ t)
    have mem_s (j : Option (Fin k ⊕ Fin k)) (hj : candidate τ x j ≤ t) :
        candidate τ x j ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
    have hzero : 0 ∈ s := mem_s none ht₀
    let u := s.max' ⟨0, hzero⟩
    have hu : u ∈ s := Finset.max'_mem _ _
    have hu₀ : 0 ≤ u := Finset.le_max' _ _ hzero
    obtain ⟨hm, hut⟩ := Finset.mem_filter.mp hu
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hleft (i : Fin k) : u < x i ↔ t < x i := by
      refine ⟨?_, fun hi => lt_of_le_of_lt hut hi⟩
      intro hi
      by_contra! h
      exact (not_le_of_gt hi) (Finset.le_max' _ _ (mem_s (some (Sum.inl i)) h))
    have hright (i : Fin k) : x i ≤ u + τ ↔ x i ≤ t + τ := by
      refine ⟨fun hi => by linarith, fun hi => ?_⟩
      have h : x i - τ ≤ t := by linarith
      have h' : x i - τ ≤ u := Finset.le_max' _ _ (mem_s (some (Sum.inr i)) h)
      linarith
    have heq : (Finset.univ.filter (fun i : Fin k => u < x i ∧ x i ≤ u + τ)) =
        Finset.univ.filter (fun i : Fin k => t < x i ∧ x i ≤ t + τ) := by
      ext i
      simp only [Finset.mem_filter, hleft i, hright i]
    refine ⟨j, ?_⟩
    rw [hj]
    exact ⟨hu₀, by linarith, by rwa [heq]⟩
  · rintro ⟨j, hj⟩
    exact ⟨candidate τ x j, hj⟩

private theorem measurable_window (T τ : ℝ) (n k : ℕ) :
    MeasurableSet {x | window T τ n k x} := by
  apply measurableSet_setOfPred.mpr
  change Measurable (fun x : Fin k → ℝ => window T τ n k x)
  simp_rw [window_iff_candidate]
  apply Measurable.exists
  intro j
  have hf : Measurable (fun x : Fin k → ℝ => candidate τ x j) := by
    rcases j with _ | (i | i)
    · exact measurable_const
    · exact measurable_pi_apply i
    · exact (measurable_pi_apply i).sub measurable_const
  have hg : Measurable (fun x : Fin k → ℝ => candidate τ x j + τ) :=
    hf.add measurable_const
  have hfilter : Measurable (fun x : Fin k → ℝ =>
      Finset.univ.filter (fun i : Fin k =>
        candidate τ x j < x i ∧ x i ≤ candidate τ x j + τ)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (measurableSet_lt hf (measurable_pi_apply i)).mem.and
      (measurableSet_le (measurable_pi_apply i) hg).mem
  exact (measurableSet_le measurable_const hf).mem.and
    ((measurableSet_le hg measurable_const).mem.and
      ((MeasurableSet.mem (measurableSet_singleton n)).comp
        ((measurable_of_countable Finset.card).comp hfilter)))

private theorem measurable_scanEvent (T τ : ℝ) (n : ℕ) :
    MeasurableSet (scanEvent T τ n) := by
  change @MeasurableSet Config (⨅ k : ℕ, MeasurableSpace.map
    (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) inferInstance) _
  exact MeasurableSpace.measurableSet_iInf.mpr (fun k => measurable_window T τ n k)

private theorem measurable_config (k : ℕ) :
    Measurable (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) := by
  intro s hs
  change @MeasurableSet Config (⨅ j : ℕ, MeasurableSpace.map
    (fun x : Fin j → ℝ => (⟨j, x⟩ : Config)) inferInstance) s at hs
  exact MeasurableSpace.measurableSet_iInf.mp hs k

end OMA.ScanWindow

open OMA.S_mo_360554 OMA.ScanWindow in
theorem OMA.solution : type_of% @OMA.S_mo_360554.main := by
  intro r T τ n _ _
  have hs := measurable_scanEvent T τ n
  rw [scanMeasure, Measure.sum_apply _ hs]
  congr 1
  funext k
  rw [Measure.smul_apply, Measure.map_apply (measurable_config k) hs]
  rfl
