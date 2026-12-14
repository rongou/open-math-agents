import OMAStatements.S_arxiv_2309_16582

open OMA.S_arxiv_2309_16582

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16582.main := by
  intro D B _ _ _ F L R leftAdj rightAdj _ _ _ _ t E k
  have hl : ∀ (C : (nullObjects F).FullSubcategory),
      leftAdj.homEquiv E C 0 = 0 := by
    intro C
    rw [Adjunction.homEquiv_unit]
    exact Limits.comp_zero
  have hr : ∀ (C : (nullObjects F).FullSubcategory),
      (rightAdj.homEquiv C E).symm 0 = 0 := by
    intro C
    rw [Adjunction.homEquiv_counit]
    exact Limits.zero_comp
  constructor
  · rw [t.isLE_iff_orthogonal k (k + 1) rfl]
    constructor
    · intro h C hC f
      have := h C ((leftAdj.homEquiv E C).symm f) hC
      rw [← (leftAdj.homEquiv E C).apply_symm_apply f, this, hl]
    · intro h Y g hY
      apply (leftAdj.homEquiv E Y).injective
      rw [hl]
      exact h Y hY _
  · rw [t.isGE_iff_orthogonal (k - 1) k (by omega)]
    constructor
    · intro h C hC f
      have := h C (rightAdj.homEquiv C E f) hC
      rw [← (rightAdj.homEquiv C E).symm_apply_apply f, this, hr]
    · intro h Y g hY
      apply (rightAdj.homEquiv Y E).symm.injective
      rw [hr]
      exact h Y hY _
