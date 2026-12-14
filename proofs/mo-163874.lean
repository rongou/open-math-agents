import OMAStatements.S_mo_163874
import Mathlib

/-!
Integrate the pointwise bound after splitting off the square. Combine the
remaining real powers and integrate the resulting negative power explicitly.
-/

open MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_163874.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ f p B hp hB hf h2 hi
    have hp0 : 0 < p := by linarith
    have hsub : 0 ≤ p - 2 := by linarith
    have hle : (∫ x, |f x| ^ p ∂μ) ≤ (∫ x, |f x| ^ 2 ∂μ) * B ^ (p-2) := by
      rw [← integral_mul_const]
      apply integral_mono hi (h2.mul_const _)
      intro x
      change |f x| ^ p ≤ |f x| ^ 2 * B ^ (p-2)
      calc
        _ = |f x| ^ 2 * |f x| ^ (p-2) := by
          rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) hsub,
            show (2 : ℝ) + (p-2) = p by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hf x) hsub)
          (sq_nonneg _)
    have hn : 0 ≤ ∫ x, |f x| ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle
      (by positivity : 0 ≤ 1/p)).trans_eq ?_
    rw [Real.mul_rpow hn (by positivity), ← Real.rpow_mul hB, ← Real.rpow_mul hn,
      show (p-2)*(1/p) = 1-2/p by field_simp,
      show (1/2 : ℝ)*(2/p) = 1/p by ring]
  · intro M C t _ hC ht
    have ht0 : 0 ≤ t := by linarith
    constructor <;>
      rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul ht0, ← mul_assoc] <;> norm_num
  · have h (R : ℝ) (hR : 1 ≤ R) :
        (∫ t in (1 : ℝ)..R, (t ^ (-(3 / 4 : ℝ))) ^ 2) = 2 - 2 * R ^ (-(1 / 2 : ℝ)) := by
      calc
        _ = ∫ t in (1 : ℝ)..R, t ^ (-(3/2 : ℝ)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hR] at ht
          have ht0 : 0 ≤ t := zero_le_one.trans ht.1
          dsimp only
          rw [← Real.rpow_mul_natCast ht0]
          norm_num
        _ = _ := by
          rw [integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hR]; simp⟩),
            show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num, Real.one_rpow]
          ring
    refine ⟨h, ?_⟩
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul 2)
    rw [mul_zero, sub_zero] at ht
    exact ht.congr' ((eventually_ge_atTop 1).mono fun R hR => (h R hR).symm)
