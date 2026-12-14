import OMAStatements.S_mo_263082
import Mathlib.Tactic

open OMA.S_mo_263082

theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  refine ⟨?_, ?_⟩
  · intro M E supp A Ω Ω' c hΩ hc hne hlow
    have hsub : {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ω'ᶜ ∧ e = E μ₁ μ₂} ⊆
        {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ωᶜ ∧ e = E μ₁ μ₂} := by
      rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩
      exact ⟨μ₁, μ₂, h1, h2.trans (Set.compl_subset_compl.2 hΩ), rfl⟩
    have hbdd : BddBelow {e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ωᶜ ∧ e = E μ₁ μ₂} := by
      refine ⟨c, ?_⟩
      rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩
      exact hlow μ₁ μ₂ h1 h2
    have hne' : ({e : ℝ | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ Ω'ᶜ ∧ e = E μ₁ μ₂}).Nonempty := by
      obtain ⟨μ₁, μ₂, h1, h2⟩ := hne
      exact ⟨E μ₁ μ₂, μ₁, μ₂, h1, h2, rfl⟩
    have h1 : condenserEnergy E supp A Ωᶜ ≤ condenserEnergy E supp A Ω'ᶜ :=
      csInf_le_csInf hbdd hne' hsub
    have h0 : c ≤ condenserEnergy E supp A Ωᶜ :=
      le_csInf (hne'.mono hsub) (by rintro e ⟨μ₁, μ₂, h1, h2, rfl⟩; exact hlow μ₁ μ₂ h1 h2)
    have hpos : 0 < condenserEnergy E supp A Ωᶜ := lt_of_lt_of_le hc h0
    have h2 : condenserCap E supp A Ω'ᶜ ≤ condenserCap E supp A Ωᶜ := inv_anti₀ hpos h1
    refine ⟨h1, h2, ?_⟩
    apply Real.exp_le_exp.2
    simp only [condenserCap, div_inv_eq_mul, neg_one_mul]
    linarith
  · intro n a b f z w M_A m_Ω M_f δ hA hm hmw hf hδ hδw
    rw [norm_mul, norm_div, norm_div]
    have hMA : 0 ≤ M_A := le_trans (norm_nonneg _) hA
    have hMf : 0 ≤ M_f := le_trans (norm_nonneg _) hf
    have e1 : ‖nodalRat a b z‖ / ‖nodalRat a b w‖ ≤ M_A / m_Ω := div_le_div₀ hMA hA hm hmw
    have e2 : ‖f w‖ / ‖w - z‖ ≤ M_f / δ := div_le_div₀ hMf hf hδ hδw
    calc ‖nodalRat a b z‖ / ‖nodalRat a b w‖ * (‖f w‖ / ‖w - z‖) ≤ (M_A / m_Ω) * (M_f / δ) :=
          mul_le_mul e1 e2 (by positivity) (div_nonneg hMA hm.le)
      _ = (M_f / δ) * (M_A / m_Ω) := mul_comm _ _
