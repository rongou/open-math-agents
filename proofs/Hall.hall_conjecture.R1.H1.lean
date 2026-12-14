import OMAReductions.R_Hall_hall_conjecture_R1
import Mathlib

/-! A bound for the integral gap gives the real Hall estimate after taking square roots. -/

/-- The distance from a square to a negative cube is at least the absolute
value of its negative cube root. -/
private lemma neg_le_gap (x y : ℤ) : -x ≤ |y ^ 2 - x ^ 3| := by
  by_cases hx : 0 ≤ x
  · exact (neg_nonpos.mpr hx).trans (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  have h : x + 1 ≤ 0 := by omega
  nlinarith [sq_nonneg y, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg x),
    mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) h]

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R1.H1 := by
  rintro ⟨M, hM, near⟩
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨1 / (M : ℝ), by positivity, fun x y hne => ?_⟩
  let g := |y ^ 2 - x ^ 3|
  have hg : 0 < g := abs_pos.mpr (sub_ne_zero.mpr hne)
  have bound : |x| < ((M : ℤ) * g) ^ 2 := by
    by_cases h : g < x
    · have hx : 2 ≤ x := by omega
      have hy : y ≠ 0 := by
        intro hy
        subst y
        simp [g, abs_of_nonneg (by positivity : 0 ≤ x ^ 3)] at h
        nlinarith [mul_nonneg (by omega : 0 ≤ x - 1) (by positivity : 0 ≤ x * (x + 1))]
      have key := near x.toNat y.natAbs (by omega) (Int.natAbs_pos.mpr hy)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.natAbs_sq] at key
      simpa [g, mul_pow, sq_abs, abs_of_nonneg (by omega : 0 ≤ x)] using key hne h
    · have hneg : -x ≤ g := neg_le_gap x y
      have hx : |x| ≤ g := abs_le.mpr ⟨by omega, by omega⟩
      have hm : (2 : ℤ) * g ≤ M * g :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hg.le
      nlinarith [sq_nonneg ((M : ℤ) * g - 1)]
  have realBound : ((|x| : ℤ) : ℝ) < ((M : ℝ) * (g : ℝ)) ^ 2 := by exact_mod_cast bound
  have pos : 0 < (M : ℝ) * (g : ℝ) := by positivity
  have hs := (Real.sqrt_lt' pos).2 realBound
  have final : (1 / (M : ℝ)) * Real.sqrt ((|x| : ℤ) : ℝ) < (g : ℝ) := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hMpos]
    simpa [mul_comm] using hs
  simpa [g, Real.sqrt_eq_rpow, one_div] using final
