import OMAStatements.S_arxiv_2303_02564
import Mathlib

namespace OMA.X230302564

theorem key (α x : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x ^ α / α := by
  have h1 : (1 + x) ^ α ≤ 1 ^ α + x ^ α := Real.rpow_add_le_add_rpow (by norm_num) hx hα0.le hα1
  rw [Real.one_rpow] at h1
  have h2 : Real.log ((1 + x) ^ α) ≤ (1 + x) ^ α - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow (by linarith)] at h2
  rw [le_div_iff₀ hα0]
  linarith

end OMA.X230302564

open OMA.S_arxiv_2303_02564 OMA.X230302564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  set g : ℝ := grading with hg
  have hg0 : 0 < g := by rw [hg, grading]; norm_num
  refine ⟨g * (2 : ℝ) ^ α / (α * β), by positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hN0 : (0 : ℝ) < N := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hε1 : ε < 1 := by
    have : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    linarith
  set x : ℝ := 2 * (1 - ε) / (N * ε) with hx
  have hx0 : 0 ≤ x := by rw [hx]; apply div_nonneg <;> nlinarith
  have e1 : 1 - 2 * (1 - ε) * (1 / 2) = ε := by ring
  have e2 : 1 - 2 * (1 - ε) * (1 / 2 - (N : ℝ)⁻¹) = ε * (1 + x) := by
    rw [hx]; field_simp; ring
  have hL : xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹) =
      g * ε / β * Real.log (1 + x) := by
    unfold xLayer
    rw [e1, e2, Real.log_mul hε.ne' (by linarith)]
    rw [← hg]; ring
  rw [hL]
  have hk := key α x hα0 hα1 hx0
  have hxle : x ^ α ≤ (2 / (N * ε)) ^ α := by
    apply Real.rpow_le_rpow hx0 _ hα0.le
    rw [hx]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hpos : 0 < g * ε / β := by positivity
  calc g * ε / β * Real.log (1 + x) ≤ g * ε / β * ((2 / (N * ε)) ^ α / α) := by
        apply mul_le_mul_of_nonneg_left _ hpos.le
        exact hk.trans (div_le_div_of_nonneg_right hxle hα0.le)
    _ = g * (2 : ℝ) ^ α / (α * β) * ε ^ (1 - α) * (N : ℝ) ^ (-α) := by
        rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow hN0.le hε.le,
          Real.rpow_neg hN0.le, Real.rpow_sub hε, Real.rpow_one]
        have : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN0 α
        have : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
        field_simp
