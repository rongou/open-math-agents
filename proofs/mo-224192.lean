import OMAStatements.S_mo_224192
import Mathlib
open Real
open scoped Real

namespace OMA.P_mo_224192

open OMA.S_mo_224192

lemma half_not_int : ∀ n : ℤ, (1/2 : ℝ) ≠ (n : ℝ) := by
  intro n hn
  have h1 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h2 : 2 * n = 1 := by exact_mod_cast h1
  omega

lemma integral_zero : ∫ x in (0:ℝ)..(1/2), Int.fract x * (⌊x⌋ : ℝ) = 0 := by
  have h : ∀ x ∈ Set.uIcc (0:ℝ) (1/2), Int.fract x * (⌊x⌋ : ℝ) = (fun _ => (0:ℝ)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hf : ⌊x⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · simpa using hx.1
      · have := hx.2
        norm_num
        linarith
    simp [hf]
  rw [intervalIntegral.integral_congr h]
  simp

lemma sin1 (j : ℕ) : sin (2*index j*π*(1/2)) = 0 := by
  have : 2*index j*π*(1/2) = ((j+1 : ℕ) : ℝ) * π := by
    unfold index; push_cast; ring
  rw [this, sin_nat_mul_pi]

lemma sin2 (j : ℕ) : sin (4*π*index j*(1/2)) = 0 := by
  have : 4*π*index j*(1/2) = ((2*(j+1) : ℕ) : ℝ) * π := by
    unfold index; push_cast; ring
  rw [this, sin_nat_mul_pi]

lemma pair0 (p : ℕ × ℕ) : pairTerm (1/2) (index p.1 + index p.2) (index p.1) = 0 := by
  unfold pairTerm
  have e1 : 2*π*(index p.1 + index p.2 - index p.1)*(1/2)
      = ((p.2+1 : ℕ) : ℝ) * π := by
    unfold index; push_cast; ring
  have e2 : 2*π*(index p.1 + index p.2 + index p.1)*(1/2)
      = ((2*p.1+p.2+3 : ℕ) : ℝ) * π := by
    unfold index; push_cast; ring
  rw [e1, e2, sin_nat_mul_pi, sin_nat_mul_pi]
  simp

lemma summZ : Summable (fun j : ℕ => 1/(index j)^2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine h.congr ?_
  intro j
  unfold index
  push_cast
  rfl

lemma summC : Summable (fun j : ℕ => cos (2*index j*π*(1/2))/(index j)^2) := by
  refine Summable.of_norm_bounded summZ ?_
  intro j
  rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg (index j))]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (sq_nonneg _)

lemma displayed_half_neg : displayed (1/2) < 0 := by
  unfold displayed
  simp only [sin1, sin2, pair0, zero_div, tsum_zero, mul_zero, sub_zero, add_zero]
  have hsum : 0 ≤ (∑' j : ℕ, cos (2*index j*π*(1/2))/(index j)^2)
      + ∑' j : ℕ, 1/(index j)^2 := by
    rw [← summC.tsum_add summZ]
    apply tsum_nonneg
    intro j
    rw [← add_div]
    apply div_nonneg _ (sq_nonneg _)
    linarith [neg_one_le_cos (2*index j*π*(1/2))]
  set C := ∑' j : ℕ, cos (2*index j*π*(1/2))/(index j)^2
  set Z := ∑' j : ℕ, 1/(index j)^2
  have hpi : 0 < π ^ 2 := by positivity
  have key : ((1/2:ℝ) - 1)/(2*π^2) * C - (1/2)/(2*π^2) * Z
      = -((C + Z) / (4*π^2)) := by
    field_simp
    ring
  have : 0 ≤ (C + Z) / (4*π^2) := div_nonneg hsum (by positivity)
  nlinarith

end OMA.P_mo_224192

theorem OMA.solution : type_of% @OMA.S_mo_224192.main := by
  intro h
  have h1 := h (1/2) OMA.P_mo_224192.half_not_int
  rw [OMA.P_mo_224192.integral_zero] at h1
  have := OMA.P_mo_224192.displayed_half_neg
  linarith

