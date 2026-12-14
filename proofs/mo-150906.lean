import OMAStatements.S_mo_150906

open OMA.S_mo_150906 Equiv

theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨1, by norm_num, fun N G _ => ?_⟩
  have hcard : ∀ σ : Perm (Fin N), localMaximaCard G σ ≤ N := by
    intro σ
    unfold localMaximaCard localMaximaValues
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hsum : ∑ σ : Perm (Fin N), (localMaximaCard G σ : ℝ) ≤
      (Fintype.card (Perm (Fin N)) : ℝ) * (N : ℝ) := by
    simpa [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset (Perm (Fin N)))
        (fun σ => (localMaximaCard G σ : ℝ)) (N : ℝ) (fun σ _ => Nat.cast_le.mpr (hcard σ))
  rw [expectedLocalMaxima,
    div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩))]
  exact hsum.trans_eq (by ring)
