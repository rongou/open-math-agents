import OMAStatements.S_mo_316034
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

open OMA.S_mo_316034

namespace OMA_Helpers

private lemma lorentz_comm (u v : Fin 3 → ℝ) : lorentz u v = lorentz v u := by
  unfold lorentz
  ring

private lemma lorentz_smul (c d : ℝ) (u v : Fin 3 → ℝ) :
    lorentz (c • u) (d • v) = (c * d) * lorentz u v := by
  unfold lorentz
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma lambdaLen_smul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (u v : Fin 3 → ℝ) :
    lambdaLen (c • u) (d • v) = (Real.sqrt c * Real.sqrt d) * lambdaLen u v := by
  unfold lambdaLen
  rw [lorentz_smul, Real.sqrt_mul (mul_nonneg hc.le hd.le), Real.sqrt_mul hc.le]

private lemma crossRatio_scale (k₁ k₂ k₃ k₄ : Fin 3 → ℝ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) :
    crossRatio (c₁ • k₁) (c₂ • k₂) (c₃ • k₃) (c₄ • k₄) = crossRatio k₁ k₂ k₃ k₄ := by
  unfold crossRatio
  rw [lambdaLen_smul hc₁ hc₂, lambdaLen_smul hc₃ hc₄,
    lambdaLen_smul hc₁ hc₄, lambdaLen_smul hc₂ hc₃]
  set s := Real.sqrt c₁ * Real.sqrt c₂ * Real.sqrt c₃ * Real.sqrt c₄
  have hs : s ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact ne_of_gt (Real.sqrt_pos.mpr ‹_›)
  have hnum : (Real.sqrt c₁ * Real.sqrt c₂ * lambdaLen k₁ k₂) *
      (Real.sqrt c₃ * Real.sqrt c₄ * lambdaLen k₃ k₄) =
      s * (lambdaLen k₁ k₂ * lambdaLen k₃ k₄) := by
    simp only [s]; ring
  have hden : (Real.sqrt c₁ * Real.sqrt c₄ * lambdaLen k₁ k₄) *
      (Real.sqrt c₂ * Real.sqrt c₃ * lambdaLen k₂ k₃) =
      s * (lambdaLen k₁ k₄ * lambdaLen k₂ k₃) := by
    simp only [s]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hs]

private lemma ptolemy_sq (k₁ k₂ k₃ k₄ : Fin 3 → ℝ)
    (h1 : isLightlike k₁) (h2 : isLightlike k₂)
    (h3 : isLightlike k₃) (h4 : isLightlike k₄) :
    (lorentz k₁ k₂ * lorentz k₃ k₄ + lorentz k₁ k₄ * lorentz k₂ k₃ -
      lorentz k₁ k₃ * lorentz k₂ k₄) ^ 2 =
      4 * lorentz k₁ k₂ * lorentz k₃ k₄ * lorentz k₁ k₄ * lorentz k₂ k₃ := by
  let k : Fin 4 → Fin 3 → ℝ := ![k₁, k₂, k₃, k₄]
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => if h : j.val < 3 then k i ⟨j.val, h⟩ else 0
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, 0]
  let G : Matrix (Fin 4) (Fin 4) ℝ := K * (J * K.transpose)
  have hG_entry : ∀ i j : Fin 4, G i j = lorentz (k i) (k j) := by
    intro i j
    have hJK : ∀ m j : Fin 4, (J * K.transpose) m j =
        (![(1 : ℝ), -1, -1, 0] m) * K j m := by
      intro m j
      rw [Matrix.diagonal_mul]
      rfl
    change (K * (J * K.transpose)) i j = lorentz (k i) (k j)
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [hJK, K, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h0 : (0 : ℕ) < 3 := by omega
    have h1' : (1 : ℕ) < 3 := by omega
    have h2' : (2 : ℕ) < 3 := by omega
    have h3' : ¬((3 : Fin 4).val < 3) := by decide
    simp only [h0, h1', h2', h3', ↓reduceDIte]
    have hf0 : (⟨0, h0⟩ : Fin 3) = 0 := rfl
    have hf1 : (⟨1, h1'⟩ : Fin 3) = 1 := rfl
    have hf2 : (⟨2, h2'⟩ : Fin 3) = 2 := rfl
    rw [hf0, hf1, hf2]
    unfold lorentz
    ring
  have hJ_det : J.det = 0 := by
    simp [J, Matrix.det_diagonal, Fin.prod_univ_four]
  have hG_det_zero : G.det = 0 := by
    simp only [G, Matrix.det_mul, hJ_det, zero_mul, mul_zero]
  have hG_det_expand : G.det =
      (lorentz k₁ k₂ * lorentz k₃ k₄ + lorentz k₁ k₄ * lorentz k₂ k₃ -
        lorentz k₁ k₃ * lorentz k₂ k₄) ^ 2 -
      4 * lorentz k₁ k₂ * lorentz k₃ k₄ * lorentz k₁ k₄ * lorentz k₂ k₃ := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hG_entry]
    have h1' : lorentz k₁ k₁ = 0 := h1
    have h2' : lorentz k₂ k₂ = 0 := h2
    have h3' : lorentz k₃ k₃ = 0 := h3
    have h4' : lorentz k₄ k₄ = 0 := h4
    have hk0 : k 0 = k₁ := rfl
    have hk1 : k 1 = k₂ := rfl
    have hk2 : k 2 = k₃ := rfl
    have hk3 : k 3 = k₄ := rfl
    have hsucc : ∀ (i : Fin 4) (j : Fin 3),
        (Fin.succAbove i j : Fin 4) =
          if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩ := by
      intro i j
      ext
      simp [Fin.succAbove, Fin.lt_def]
      split_ifs <;> rfl
    have hfin0 : ∀ h : 0 < 4, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
    have hfin1 : ∀ h : 1 < 4, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
    have hfin2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
    have hfin3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
    have hsucc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2, hsucc]
    norm_num [hfin0, hfin1, hfin2, hfin3, hk0, hk1, hk2, hk3, h1', h2', h3', h4',
      lorentz_comm k₂ k₁, lorentz_comm k₃ k₁, lorentz_comm k₄ k₁,
      lorentz_comm k₃ k₂, lorentz_comm k₄ k₂, lorentz_comm k₄ k₃]
    ring
  exact sub_eq_zero.mp (hG_det_expand.symm.trans hG_det_zero)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ k₃ k₄ c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄
    exact OMA_Helpers.crossRatio_scale k₁ k₂ k₃ k₄ hc₁ hc₂ hc₃ hc₄
  · intro k₁ k₂ k₃ k₄ h1 h2 h3 h4
    exact OMA_Helpers.ptolemy_sq k₁ k₂ k₃ k₄ h1 h2 h3 h4
  · intro k₁ k₂ k₃ k₄ h1 h2 h3 h4 h12 h34 h14 h23 h13 h24
    set x := lambdaLen k₁ k₂ * lambdaLen k₃ k₄
    set y := lambdaLen k₁ k₄ * lambdaLen k₂ k₃
    set z := lambdaLen k₁ k₃ * lambdaLen k₂ k₄
    have hx : x ^ 2 = lorentz k₁ k₂ * lorentz k₃ k₄ := by
      simp only [x, lambdaLen, mul_pow, Real.sq_sqrt h12, Real.sq_sqrt h34]
    have hy : y ^ 2 = lorentz k₁ k₄ * lorentz k₂ k₃ := by
      simp only [y, lambdaLen, mul_pow, Real.sq_sqrt h14, Real.sq_sqrt h23]
    have hz : z ^ 2 = lorentz k₁ k₃ * lorentz k₂ k₄ := by
      simp only [z, lambdaLen, mul_pow, Real.sq_sqrt h13, Real.sq_sqrt h24]
    have hpt := OMA_Helpers.ptolemy_sq k₁ k₂ k₃ k₄ h1 h2 h3 h4
    have hfac : (x + y - z) * (x - y + z) * (-x + y + z) * (x + y + z) =
        4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 := by ring
    rw [neg_mul, hfac, hx, hy, hz, hpt]
    ring
