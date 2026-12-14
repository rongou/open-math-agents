import OMAStatements.S_arxiv_2610_02604

open OMA.S_arxiv_2610_02604

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02604.main := by
  intro K _ _ a s t; have h2i : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  refine ⟨by rcases a with ⟨_, _, _, _⟩; simp [flow, euler],
    by dsimp [flow, euler]; rw [State.mk.injEq]; exact ⟨by simp only [div_eq_mul_inv]; linear_combination -(s * t * a.a₂ ^ 2 * a.a₃) * h2i, by ring, rfl, rfl⟩,
    fun ha3 => ?_, by simp [discreteInvariant], by dsimp [flow]; ring⟩
  have h2ai : (2 * a.a₃) * (2 * a.a₃)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero ha3)
  refine ⟨?_, ?_⟩ <;> dsimp [discreteInvariant, invariant, flow, euler] <;> simp only [div_eq_mul_inv] <;> linear_combination -(t * a.a₁ * a.a₂ + t ^ 2 * 2⁻¹ * a.a₂ ^ 2 * a.a₃) * h2ai + (t ^ 2 * a.a₂ ^ 2 * a.a₃ ^ 2 * (2 * a.a₃)⁻¹) * h2i

