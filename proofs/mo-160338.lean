import OMAStatements.S_mo_160338

open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160338.main) := fun h => by
  let μ : Measure ℕ := Measure.count.withDensity fun n => 1 + (n : ENNReal)⁻¹
  have hs (n : ℕ) : μ {n} = 1 + (n : ENNReal)⁻¹ := by simp [μ]
  obtain ⟨A, -, hA⟩ := (h ℕ μ).closure_subset (mem_closure_of_tendsto
    (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.const_add 1)
    (.of_forall fun n => ⟨{n}, measurableSet_singleton n, hs n⟩))
  rcases A.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · simp at hA
  · have := measure_mono (μ := μ) (Set.singleton_subset_iff.2 hn)
    rw [hs, hA] at this
    exact this.not_gt (ENNReal.lt_add_right ENNReal.one_ne_top (by simp))
