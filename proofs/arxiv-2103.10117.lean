import OMAStatements.S_arxiv_2103_10117

open OMA.S_arxiv_2103_10117

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_10117.main := by
  intro R inst e₁ e₂ v₁₂ v₂₁ w₁₂ w₂₁ g₁ g₂ g₂inv h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have ha : w₁₂ * g₂ = v₁₂ := by
    rw [h₆, mul_assoc, h₃, h₁]
  have hb : g₂ * w₂₁ = v₂₁ := by
    rw [h₇, ← mul_assoc, h₄, h₂]
  have hc : w₁₂ * g₂ * w₂₁ = e₁ - g₁ := by
    rw [h₈, sub_sub_cancel]
  have hd : v₂₁ * v₁₂ = g₂ - e₂ := by
    rw [h₅, add_sub_cancel_left]
  refine ⟨hc, ?_, ?_, hd, ?_, ?_⟩
  · rw [← ha, hc]
  · rw [← hb, ← mul_assoc, hc]
  · rw [hb, hd]
  · rw [mul_assoc, ha, hd]
