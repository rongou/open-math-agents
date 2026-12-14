import OMAStatements.S_mo_372490

theorem OMA.solution : type_of% @OMA.S_mo_372490.main := by
  intro C₀ C₁ C₂ _ _ _ _ _ _ inc₀₁ inc₁₂ _ _ D₁ D₂ hsupp₁ hsupp₂ hdiamond
  have hsum : ∀ ρ σ,
      (D₁ * D₂) ρ σ =
        ∑ τ ∈ Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ), D₁ ρ τ * D₂ τ σ := by
    intro ρ σ
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ)]
    have hzero :
        ∑ τ ∈ Finset.univ.filter (fun τ => ¬ (inc₀₁ ρ τ ∧ inc₁₂ τ σ)), D₁ ρ τ * D₂ τ σ = 0 := by
      apply Finset.sum_eq_zero
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      by_cases h1 : inc₀₁ ρ τ
      · have h2 : ¬ inc₁₂ τ σ := fun h2 => hτ.2 ⟨h1, h2⟩
        rw [hsupp₂ τ σ h2, mul_zero]
      · rw [hsupp₁ ρ τ h1, zero_mul]
    rw [hzero, add_zero]
  constructor
  · intro hmul ρ σ τ₁ τ₂ hne h01 h12 h02 h22
    let S := Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ)
    have hmem₁ : τ₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12⟩
    have hmem₂ : τ₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02, h22⟩
    have hcard : S.card = 2 := by
      rcases hdiamond ρ σ with h0 | h2
      · exfalso
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨τ₁, hmem₁⟩
        exact absurd h0 (ne_of_gt hpos)
      · exact h2
    have hS : S = {τ₁, τ₂} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmem₁
        · rw [Finset.mem_singleton.mp hx]
          exact hmem₂
      · rw [hcard, Finset.card_pair hne]
    have h0 : (D₁ * D₂) ρ σ = 0 := by
      rw [hmul]
      rfl
    rw [hsum ρ σ] at h0
    change ∑ τ ∈ S, D₁ ρ τ * D₂ τ σ = 0 at h0
    rw [hS, Finset.sum_pair hne] at h0
    exact h0
  · intro hbal
    ext ρ σ
    rw [hsum ρ σ]
    change ∑ τ ∈ Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ), D₁ ρ τ * D₂ τ σ = 0
    rcases hdiamond ρ σ with h0 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    · obtain ⟨τ₁, τ₂, hne, hS⟩ := Finset.card_eq_two.mp h2
      have hmem₁ : τ₁ ∈ Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ) := by
        rw [hS]
        simp
      have hmem₂ : τ₂ ∈ Finset.univ.filter (fun τ => inc₀₁ ρ τ ∧ inc₁₂ τ σ) := by
        rw [hS]
        simp
      rw [Finset.mem_filter] at hmem₁ hmem₂
      rw [hS, Finset.sum_pair hne]
      exact hbal ρ σ τ₁ τ₂ hne hmem₁.2.1 hmem₁.2.2 hmem₂.2.1 hmem₂.2.2
