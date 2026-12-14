import OMAStatements.S_mo_225730

-- Disproof of mo-225730: F ≥ |G| fails under the stated conditions.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- n = 4, rho = Bᵀ B for the columns e1, e2, e3 and (3/5) e3 + (4/5) e4: the identity except
-- rho_34 = rho_43 = 3/5, a correlation matrix. With s = (1, 1, -1/4, -1/4) the terms with both s
-- negative are removed by Psi and every other off-diagonal term has rho = 0, so the sum is 2 ≥ 0,
-- the pair (3, 4) has s_3, s_4 < 0 and rho_34 > 0, but F = √2 < 3/2 = |G|.

namespace OMA.P_mo_225730

open OMA.S_mo_225730

/-- Columns `e₁, e₂, e₃` and `(3/5) e₃ + (4/5) e₄`. -/
noncomputable def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3 / 5; 0, 0, 0, 4 / 5]

/-- The Gram matrix of those columns: the identity except `ρ₃₄ = ρ₄₃ = 3/5`. -/
noncomputable def ρ : Matrix (Fin 4) (Fin 4) ℝ := B.conjTranspose * B

noncomputable def s : Fin 4 → ℝ := ![1, 1, -1 / 4, -1 / 4]

theorem ρ_eq : ρ = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 3 / 5; 0, 0, 3 / 5, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ρ, B, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem corr : IsCorrelation ρ := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self B, ?_, ?_⟩
  · intro i
    rw [ρ_eq]
    fin_cases i <;> simp
  · intro i j hij
    rw [ρ_eq]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

theorem quad : quadPsi ρ s = 2 := by
  rw [quadPsi, ρ_eq]
  simp [s, Fin.sum_univ_four]
  norm_num

theorem disproof : ¬ (∀ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
    IsCorrelation ρ → 0 ≤ quadPsi ρ s →
    (∃ i j, i ≠ j ∧ s i < 0 ∧ s j < 0 ∧ 0 < ρ i j) →
    |∑ i, s i| ≤ F ρ s) := by
  intro h
  have hbad := h 4 ρ s corr (by rw [quad]; norm_num) ⟨2, 3, by decide, by simp [s]; norm_num, by simp [s]; norm_num, by rw [ρ_eq]; simp⟩
  have hG : |∑ i, s i| = 3 / 2 := by
    simp [s, Fin.sum_univ_four]
    norm_num [abs_of_pos]
  have hF : F ρ s < 3 / 2 := by
    rw [F, quad, max_eq_left (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hG] at hbad
  linarith

end OMA.P_mo_225730

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225730.main) := OMA.P_mo_225730.disproof
