import OMAStatements.S_mo_260297

open OMA.S_mo_260297

namespace OMA.P_mo_260297

open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

lemma iso (x : ℝ) : Isometry (fun y : ℝ => ((x, y) : ℝ × ℝ)) := by
  refine isometry_iff_dist_eq.2 ?_
  intro a b
  simp [Prod.dist_eq]

lemma part1 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (α : ℝ≥0) (K : Set X) (C : ℝ≥0) (m : ℕ → ℕ) (r : ℕ → ℝ≥0∞)
      (U : ∀ n, Fin (m n) → Set X)
      (hr : Tendsto r atTop (𝓝 0))
      (hd : ∀ n i, Metric.ediam (U n i) ≤ r n)
      (hc : ∀ n, K ⊆ ⋃ i, U n i)
      (hC : ∀ n, (m n : ℝ≥0∞) * r n ^ (α : ℝ) ≤ C) :
        hausdorffMeasure (α : ℝ) K ≤ C := by
  refine (hausdorffMeasure_le_liminf_sum (α : ℝ) K r hr U
    (Eventually.of_forall hd) (Eventually.of_forall hc)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  refine le_trans ?_ (hC n)
  calc ∑ i, Metric.ediam (U n i) ^ (α : ℝ) ≤ ∑ _i : Fin (m n), r n ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hd n i) α.2
    _ = (m n : ℝ≥0∞) * r n ^ (α : ℝ) := by simp

lemma part2 : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ dimH K = 1 ∧ hausdorffMeasure 1 K = ⊤ := by
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hf
  set S : Set ℝ := insert 0 (range f) with hS
  have hfinj : Function.Injective f := by
    intro a b h
    simp only [hf, one_div] at h
    have := inv_injective h
    exact_mod_cast add_right_cancel this
  have hScpt : IsCompact S := (tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range
  have hScount : S.Countable := (countable_range f).insert 0
  have hKeq : S ×ˢ Icc (0 : ℝ) 1 = ⋃ x ∈ S, (fun y : ℝ => ((x, y) : ℝ × ℝ)) '' Icc 0 1 := by
    ext ⟨a, b⟩
    simp only [mem_prod, mem_iUnion, mem_image, Prod.mk.injEq, exists_prop]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl, rfl⟩
      exact ⟨hx, hy⟩
  have hone : ∀ x : ℝ, hausdorffMeasure 1 ((fun y : ℝ => ((x, y) : ℝ × ℝ)) '' Icc 0 1) = 1 := by
    intro x
    rw [(iso x).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
    simp
  have htop : hausdorffMeasure 1 (S ×ˢ Icc (0 : ℝ) 1) = ⊤ := by
    have hsub : (⋃ n, (fun y : ℝ => ((f n, y) : ℝ × ℝ)) '' Icc 0 1) ⊆ S ×ˢ Icc (0 : ℝ) 1 := by
      rintro p hp
      simp only [mem_iUnion, mem_image] at hp
      obtain ⟨n, y, hy, rfl⟩ := hp
      exact ⟨Or.inr ⟨n, rfl⟩, hy⟩
    refine eq_top_iff.2 (le_trans ?_ (measure_mono hsub))
    rw [measure_iUnion]
    · simp [hone]
    · intro a b hab
      refine Set.disjoint_left.2 ?_
      rintro p ⟨y, -, rfl⟩ ⟨z, -, h⟩
      exact hab (hfinj (Prod.mk.injEq _ _ _ _ ▸ h).1).symm
    · intro n
      have : (fun y : ℝ => ((f n, y) : ℝ × ℝ)) '' Icc 0 1 = {f n} ×ˢ Icc 0 1 := by
        ext ⟨a, b⟩
        simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨y, hy, rfl, rfl⟩
          exact ⟨rfl, hy⟩
        · rintro ⟨rfl, hb⟩
          exact ⟨b, hb, rfl, rfl⟩
      rw [this]
      exact (measurableSet_singleton _).prod measurableSet_Icc
  refine ⟨S ×ˢ Icc (0 : ℝ) 1, hScpt.prod isCompact_Icc, le_antisymm ?_ ?_, htop⟩
  · rw [hKeq, dimH_bUnion hScount]
    refine iSup₂_le fun x _ => ?_
    rw [(iso x).dimH_image]
    exact (dimH_mono (subset_univ _)).trans Real.dimH_univ.le
  · have h : hausdorffMeasure ((1 : ℝ≥0) : ℝ) (S ×ˢ Icc (0 : ℝ) 1) ≠ 0 := by
      rw [NNReal.coe_one, htop]; exact ENNReal.top_ne_zero
    simpa using le_dimH_of_hausdorffMeasure_ne_zero h

end OMA.P_mo_260297

theorem OMA.solution : type_of% @OMA.S_mo_260297.main := by
  exact ⟨fun α K C m r U hr hd hc hC => OMA.P_mo_260297.part1 α K C m r U hr hd hc hC,
    OMA.P_mo_260297.part2⟩
