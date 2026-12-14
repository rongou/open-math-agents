import OMAStatements.S_mo_347833

-- `φ₂(-ε) = 0` gives `φ₁(-ε) = 1`, and `φ₁(ε) = 0`; the Lipschitz bound between `-ε` and `ε`
-- gives `1 ≤ K · 2ε`.

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum h1 h2 hL
  have hm : -ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 : φ₁ (-ε) = 1 := by
    have := hsum _ hm
    rw [h2 _ hm le_rfl] at this
    linarith
  have e2 : φ₁ ε = 0 := h1 _ hp le_rfl
  have hd := hL.dist_le_mul ε hp (-ε) hm
  rw [e1, e2, Real.dist_eq, Real.dist_eq] at hd
  have : |ε - -ε| = 2 * ε := by rw [abs_of_pos (by linarith)]; ring
  rw [this] at hd
  norm_num at hd
  rw [div_le_iff₀ (by positivity)]
  linarith
