import OMAStatements.S_arxiv_2109_09042
import Mathlib

open scoped ENNReal
open OMA.S_arxiv_2109_09042

private lemma scale_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) (c : ℝ≥0∞) (p : ℝ) (hp : 0 < p) (h : ∀ i, a i ≤ c * b i) :
    (∑ i ∈ s, a i ^ p) ^ p⁻¹ ≤ c * (∑ i ∈ s, b i ^ p) ^ p⁻¹ := by
  calc
    _ ≤ (∑ i ∈ s, (c * b i) ^ p) ^ p⁻¹ := ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (h i) hp.le) (inv_nonneg.mpr hp.le)
    _ = _ := by simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private lemma normalize_image {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (x : X) (hx : ‖x‖ ≤ 1) : ∃ y : Y, ‖y‖ ≤ 1 ∧ T x = (‖T‖ : ℂ) • y := by
  by_cases h : ‖T‖ = 0
  · have ht : T = 0 := norm_eq_zero.mp h
    subst T
    exact ⟨0, by simp, by simp⟩
  · refine ⟨((‖T‖ : ℂ)⁻¹) • T x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)]
      calc
        _ ≤ ‖T‖⁻¹ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (by positivity)
        _ ≤ 1 := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]; exact hx
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h : (‖T‖ : ℂ) ≠ 0), one_smul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  suffices h : variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ by
    exact ⟨lt_of_le_of_lt h (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (hV P hP)) (by simp)), h⟩
  apply iSup_le
  intro x
  obtain ⟨y, hy, he⟩ := normalize_image T x.val x.property
  apply iSup_le
  intro tr
  let c : ℝ≥0∞ := ↑(‖S‖₊ * ‖T‖₊)
  let b := fun l => (↑‖V (branch tr l P) y‖₊ : ℝ≥0∞)
  calc
    _ ≤ c * (∑ l ∈ terminal tr, b l ^ p) ^ p⁻¹ := by
      apply scale_sum _ _ _ _ _ (by linarith)
      intro l
      dsimp [b,c]
      rw [hU, he, map_smul, map_smul, ← ENNReal.coe_mul]
      apply ENNReal.coe_le_coe.mpr
      change ‖(‖T‖ : ℂ) • S (V (branch tr l P) y)‖ ≤ (‖S‖ * ‖T‖) * ‖V (branch tr l P) y‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)]
      calc
        _ ≤ ‖T‖ * (‖S‖ * ‖V (branch tr l P) y‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg T)
        _ = _ := by ring
    _ ≤ c * variation p V P := by
      apply mul_le_mul_right
      exact le_iSup_of_le (⟨y, hy⟩ : {z : Y // ‖z‖ ≤ 1}) (le_iSup_of_le tr le_rfl)
    _ = _ := by simp [c, mul_right_comm]
