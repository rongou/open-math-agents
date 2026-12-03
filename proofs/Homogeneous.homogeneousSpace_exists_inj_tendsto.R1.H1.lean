import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1
-- Credit: @LordMike (first proof)

/-!
The case with a point of countable character: by homogeneity every point has a countable
neighbourhood basis, an infinite compact space has a non-isolated point, a sequence in its
punctured neighbourhood filter converges to it, and an injective subsequence is extracted.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1.H1 := by
  intro X t hX h3 h4 h5 ⟨x, hx⟩
  obtain ⟨a, ha⟩ : ∃ a : X, ¬IsOpen ({a} : Set X) := by
    by_contra! h
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr h
    exact hX (Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete)
  obtain ⟨f, hf⟩ := h5.exists_equiv x a
  have : (𝓝 a).IsCountablyGenerated := by
    rw [← hf, ← f.map_nhds_eq]
    infer_instance
  have : (𝓝[≠] a).NeBot := ⟨mt (isOpen_singleton_iff_punctured_nhds a).2 ha⟩
  obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[≠] a)
  have hfreq : ∃ᶠ k in atTop, ∀ j < k, s j ≠ s k := by
    refine frequently_atTop.2 fun N => ?_
    by_contra! hN
    have hmem : ∀ n, s n ∈ s '' Set.Iio N := fun n => by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < N
        · exact ⟨n, hn, rfl⟩
        · obtain ⟨j, hj, hjn⟩ := hN n (by omega)
          exact hjn ▸ ih j hj
    obtain ⟨n, hn⟩ := ((hs.mono_right (nhdsNE_le_cofinite a)).eventually
      ((Set.finite_Iio N).image s).compl_mem_cofinite).exists
    exact hn (hmem n)
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨s ∘ φ, fun m n hmn => ?_, a, (hs.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hP n (φ m) (hφ h) hmn
  · exact hP m (φ n) (hφ h) hmn.symm
