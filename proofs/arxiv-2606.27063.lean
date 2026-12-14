import OMAStatements.S_arxiv_2606_27063

open OMA.S_arxiv_2606_27063

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_27063.main := by
  intro k _ r hr
  constructor
  · intro l f₁ f₂ f₃ h
    have h₂ : f₂ = f₁ := by
      simpa [X] using h.1 l
    have h₃ : f₃ = f₂ := by
      simpa [X] using h.2 l
    have hc : f₁ = (f₁ 1) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      calc
        f₁ x = f₁ (x • (1 : k)) := by simp
        _ = x • f₁ 1 := by rw [map_smul]
        _ = ((f₁ 1) • LinearMap.id) x := by simp [smul_eq_mul, mul_comm]
    exact ⟨f₁ 1, hc, h₂.trans hc, h₃.trans (h₂.trans hc)⟩
  · intro l m hlm f₁ f₂ f₃ h
    have h₁ : f₁ = 0 := by
      have hh := h.1 m
      simpa [X, Ne.symm hlm] using hh.symm
    have h₂ : f₂ = 0 := by
      simpa [X, hlm] using h.1 l
    have h₃ : f₃ = 0 := by
      simpa [X, hlm] using h.2 l
    exact ⟨h₁, h₂, h₃⟩
