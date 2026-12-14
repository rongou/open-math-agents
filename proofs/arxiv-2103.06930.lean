import OMAStatements.S_arxiv_2103_06930

open OMA.S_arxiv_2103_06930 (classOf)

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ hU
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (show (↑(K ⊓ U) : Set G) ⊆ ↑K from inf_le_left))
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨n, hn, _, hpowU⟩ := U.exists_pow_mem_of_index_ne_zero hU.index_ne_zero g
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    apply (Submodule.smul_mem_iff _ hnq).mp
    have hclass : classOf (g ^ n) = (n : ℚ) • classOf g := by
      simp only [classOf, map_pow, ofMul_pow, Nat.cast_smul_eq_nsmul]
      simpa only [TensorProduct.mk_apply] using
        map_nsmul (TensorProduct.mk ℤ ℚ (Additive (Abelianization G)) 1) n
          (Additive.ofMul (Abelianization.of g))
    rw [← hclass]
    exact Submodule.subset_span ⟨g ^ n, ⟨K.pow_mem hg n, hpowU⟩, rfl⟩
