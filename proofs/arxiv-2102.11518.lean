import OMAStatements.S_arxiv_2102_11518

open OMA.S_arxiv_2102_11518

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_11518.main := by
  intro E L _ _ _ _ _ _ c Φ n q hc hΦ hq hn
  rw [← IsGalois.fixedField_fixingSubgroup
    (IntermediateField.fixedField (embeddingStabilizer (reducedSignature Φ q)) ⊔
      IntermediateField.fixedField (embeddingStabilizer (fun τ => τ ∈ Φ)))]
  apply IntermediateField.fixedField_le
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_fixedField]
  rintro σ ⟨h1, h2⟩
  have h1' : ∀ τ, reducedSignature Φ q (σ.toAlgHom.comp τ) = reducedSignature Φ q τ := h1
  have h2' : ∀ τ, (σ.toAlgHom.comp τ ∈ Φ) = (τ ∈ Φ) := h2
  show ∀ τ, signature Φ n q (σ.toAlgHom.comp τ) = signature Φ n q τ
  intro τ
  have key : q (σ.toAlgHom.comp τ) = q τ := by
    by_cases hτ : τ ∈ Φ
    · have hs : σ.toAlgHom.comp τ ∈ Φ := by rw [h2']; exact hτ
      have := h1' τ
      simp only [reducedSignature, hτ, hs, if_true] at this
      exact this
    · have hτc : τ.comp c.toAlgHom ∈ Φ := by
        by_contra h
        exact hτ ((hΦ τ).2 h)
      have hs : σ.toAlgHom.comp (τ.comp c.toAlgHom) ∈ Φ := by rw [h2']; exact hτc
      have := h1' (τ.comp c.toAlgHom)
      simp only [reducedSignature, hτc, hs, if_true] at this
      rw [← AlgHom.comp_assoc, hq, hq] at this
      exact this
  have hmem : (σ.toAlgHom.comp τ ∈ Φ) ↔ (τ ∈ Φ) := by rw [h2']
  unfold signature
  by_cases hτ : τ ∈ Φ
  · rw [if_pos (hmem.2 hτ), if_pos hτ, key]
  · rw [if_neg (fun h => hτ (hmem.1 h)), if_neg hτ, key]
