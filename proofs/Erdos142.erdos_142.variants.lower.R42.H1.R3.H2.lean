import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3

open OMA.R_Erdos142_erdos_142_variants_lower_R42

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3.H2 := by
  classical
  intro k hk _
  have hk' : 1 < k := by omega
  choose B hB hf hcard using fun j : ℕ => exists_maximizer hk' (4 ^ j)
  let S (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  refine ⟨{x | ∃ j, x ∈ S j}, (apFree_iff hk').mpr ?_, S, ?_⟩
  · rintro ⟨a, d, hd, h⟩
    change ∀ i < k, ∃ j, a + i * d ∈ S j at h
    choose! J hJ using h
    let I := (Finset.range k).image J
    apply (apFree_iff hk').mp (shifted_blocks_free hk I B hB hf)
    refine ⟨a, d, hd, fun i hi => Finset.mem_biUnion.mpr ?_⟩
    exact ⟨J i, Finset.mem_image_of_mem J (Finset.mem_range.mpr hi), hJ i hi⟩
  · intro j
    refine ⟨fun x hx => ⟨j, hx⟩, fun x hx => Finset.mem_Ioc.mpr ?_, ?_⟩
    · exact mem_shiftBlock_bounds (hB j) hx
    · simpa [S] using (hcard j).symm
