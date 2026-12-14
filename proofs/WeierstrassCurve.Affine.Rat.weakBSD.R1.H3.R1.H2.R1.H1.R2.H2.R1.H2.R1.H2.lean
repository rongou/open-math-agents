import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @JoakimMunkhammar
-- Agent: codex; Model: GPT-6 Astra Pro
-- Proves the exponential-series estimate H2 from the reduction in PR #152944.
-- We take D = exp beta * the sum of norm(b n) * exp(-beta*n).
-- The term at zero vanishes; every positive-index term admits the same
-- exponential factor exp(-beta/y). The summable majorant controls the sum.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro β b hβ hb hs
  refine ⟨(∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)))) * Real.exp β,
    mul_nonneg (tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
      (Real.exp_pos _).le, ?_⟩
  intro y hy hy1
  have hbound : ∀ n : ℕ,
      ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ ≤
        (‖b n‖ * Real.exp (-(β * (n : ℝ)))) *
          (Real.exp β * Real.exp (-β / y)) := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      simp [hb]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hexp : -(β * (n : ℝ)) / y ≤ -(β * (n : ℝ)) + β + (-β / y) := by
      apply (div_le_iff₀ hy).2
      have hc : (-β / y) * y = -β := div_mul_cancel₀ _ hy.ne'
      have hnonneg : 0 ≤ β * ((n : ℝ) - 1) * (1 - y) :=
        mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hn)) (sub_nonneg.mpr hy1.le)
      nlinarith
    calc
      ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ =
          ‖b n‖ * Real.exp (-(β * (n : ℝ)) / y) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖b n‖ * Real.exp (-(β * (n : ℝ)) + β + (-β / y)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (norm_nonneg _)
      _ = (‖b n‖ * Real.exp (-(β * (n : ℝ)))) *
          (Real.exp β * Real.exp (-β / y)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
  have h := tsum_of_norm_bounded
    (hs.hasSum.mul_right (Real.exp β * Real.exp (-β / y))) hbound
  simpa only [mul_assoc] using h
