import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# ERH, step R1.H2.R2.H2.R1.H2.R1.H1: the closed disk lies in the collar

Write `v = x + i y` with `x = j / D`, `y = k / D` and `s = ‖v‖`. Dividing the integer
expression by `D ^ 2` gives `(q + 1) + (q - 2) x - (2 q - 1) s ^ 2`. Since `x ≥ -s`,
`q ≥ 2` and `(2 q - 1) s ≤ q + 1`, this equals the sum of the nonnegative terms
`(q - 2) (x + s)`, `s ((q + 1) - (2 q - 1) s)` and `(q + 1) - (2 q - 1) s`.
-/

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro q D j k hq hD v hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set x : ℝ := (j : ℝ) / D with hx
  set y : ℝ := (k : ℝ) / D with hy
  set s : ℝ := ‖v‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg v
  have hs2 : s ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hs, Complex.sq_norm, Complex.normSq_apply]
    simp only [v]
    ring
  have hxs : -s ≤ x := by
    have h := Complex.abs_re_le_norm v
    have hre : v.re = x := rfl
    rw [hre] at h
    linarith [neg_abs_le x]
  have hden : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
  have hsr : (2 * (q : ℝ) - 1) * s ≤ (q : ℝ) + 1 := by
    have := (le_div_iff₀ hden).mp hv
    linarith
  have hinner : 0 ≤ ((q : ℝ) + 1) + ((q : ℝ) - 2) * x - (2 * (q : ℝ) - 1) * (x ^ 2 + y ^ 2) := by
    rw [← hs2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (q : ℝ) - 2 by linarith) (show 0 ≤ x + s by linarith),
      mul_nonneg hs0 (show 0 ≤ (q : ℝ) + 1 - (2 * (q : ℝ) - 1) * s by linarith)]
  have hj : (j : ℝ) = x * D := by rw [hx]; field_simp
  have hk : (k : ℝ) = y * D := by rw [hy]; field_simp
  have key : (0 : ℝ) ≤ (q : ℝ) * ((D : ℝ) ^ 2 + (D : ℝ) * j - 2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2))
      + ((D : ℝ) - j) ^ 2 + (k : ℝ) ^ 2 := by
    have e : (q : ℝ) * ((D : ℝ) ^ 2 + (D : ℝ) * j - 2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2))
        + ((D : ℝ) - j) ^ 2 + (k : ℝ) ^ 2
        = (D : ℝ) ^ 2 * (((q : ℝ) + 1) + ((q : ℝ) - 2) * x
          - (2 * (q : ℝ) - 1) * (x ^ 2 + y ^ 2)) := by
      rw [hj, hk]; ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) hinner
  exact_mod_cast key
