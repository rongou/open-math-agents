import OMAStatements.S_mo_236606
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQ1 hQ2 _ _ hl
  dsimp only
  set U : Matrix (Fin m ⊕ Fin r) (Fin r) ℝ :=
    fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) with hU
  set l : Fin m ⊕ Fin r → ℝ := fun i => t - d₁ - a i with hldef
  set c : ℝ := d₂ - d₁ with hc
  set L : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ := Q * diagonal l * Qᵀ with hL
  set Li : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ := Q * diagonal (fun i => (l i)⁻¹) * Qᵀ
    with hLi
  have hUU : U * Uᵀ = fromBlocks 0 0 0 1 := by
    ext (i|i) (j|j) <;> simp [hU, Matrix.mul_apply, Matrix.one_apply]
  have hD : fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) = d₁ • 1 + c • (U * Uᵀ) := by
    rw [hUU]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply, hc] <;> split_ifs <;> ring
  have hLeq : L = (t - d₁) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ)
      - Q * diagonal a * Qᵀ := by
    have : diagonal l = (t - d₁) • (1 : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℝ)
        - diagonal a := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hldef]
      · simp [h]
    rw [hL, this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQ2]
  have hmain : scalar (Fin m ⊕ Fin r) t - (Q * diagonal a * Qᵀ +
      fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))) = L + U * ((-c) • Uᵀ) := by
    rw [hD, hLeq, Matrix.mul_smul, scalar_apply, ← smul_one_eq_diagonal]
    rw [neg_smul]
    module
  have hLL : L * Li = 1 := by
    rw [hL, hLi]
    calc Q * diagonal l * Qᵀ * (Q * diagonal (fun i => (l i)⁻¹) * Qᵀ)
        = Q * (diagonal l * (Qᵀ * Q) * diagonal (fun i => (l i)⁻¹)) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hQ1, Matrix.mul_one, diagonal_mul_diagonal]
          have : (fun i => l i * (l i)⁻¹) = fun _ => (1 : ℝ) := by
            funext i; exact mul_inv_cancel₀ (hl i)
          rw [this, diagonal_one, Matrix.mul_one, hQ2]
  have hdetL : L.det = ∏ i, l i := by
    rw [hL, det_mul, det_mul, det_diagonal]
    have : Q.det * Qᵀ.det = 1 := by rw [← det_mul, hQ2, det_one]
    linear_combination (∏ i, l i) * this
  have hunit : IsUnit L.det := by
    rw [hdetL]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hl i)
  have hinv : L⁻¹ = Li := Matrix.inv_eq_right_inv hLL
  rw [eval_charpoly, hmain, det_add_mul _ _ hunit, hinv, hdetL]
  congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.smul_mul,
    neg_smul, ← sub_eq_add_neg, hLi]
  simp only [Matrix.mul_assoc]
  rfl
