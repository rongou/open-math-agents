import OMAStatements.S_mo_207984
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_207984

theorem OMA.solution : type_of% @OMA.S_mo_207984.main := by
  intro c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold sincKernel
    split_ifs with hxy
    · subst hxy
      simp only [sub_self, mul_zero, Real.cos_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hd : 2 * (x - y) ≠ 0 := mul_ne_zero two_ne_zero hne
      have hderiv : ∀ t ∈ Set.uIcc (-c) c,
          HasDerivAt (fun s => Real.sin (2 * s * (x - y)) / (2 * (x - y)))
            (Real.cos (2 * t * (x - y))) t := by
        intro t _
        have h1 : HasDerivAt (fun s => 2 * s * (x - y)) (2 * (x - y)) t := by
          simpa using ((hasDerivAt_id t).const_mul 2).mul_const (x - y)
        have h2 : HasDerivAt (fun s => Real.sin (2 * s * (x - y)))
            (Real.cos (2 * t * (x - y)) * (2 * (x - y))) t := h1.sin
        have h3 := h2.div_const (2 * (x - y))
        rwa [mul_div_cancel_right₀ _ hd] at h3
      have hint : IntervalIntegrable (fun t => Real.cos (2 * t * (x - y)))
          MeasureTheory.volume (-c) c :=
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hneg : Real.sin (2 * (-c) * (x - y)) = -Real.sin (2 * c * (x - y)) := by
        rw [show 2 * (-c) * (x - y) = -(2 * c * (x - y)) by ring, Real.sin_neg]
      rw [hneg]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hne, hpi]
      ring
  · intro x y
    unfold sincKernel
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show 2 * t * (x - y) = -(2 * t * (y - x)) by ring, Real.cos_neg]
  · intro x y
    unfold sincKernel
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hle : |∫ t in (-c)..c, Real.cos (2 * t * (x - y))| ≤ 2 * c := by
      have h1 : |∫ t in (-c)..c, Real.cos (2 * t * (x - y))| ≤
          ∫ t in (-c)..c, |Real.cos (2 * t * (x - y))| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
      have h2 : ∫ t in (-c)..c, |Real.cos (2 * t * (x - y))| ≤
          ∫ _t in (-c)..c, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_
          intervalIntegrable_const fun t _ => Real.abs_cos_le_one _
        exact (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).abs.intervalIntegrable _ _
      have h3 : (∫ _t in (-c)..c, (1 : ℝ)) = 2 * c := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
      linarith
    have hpi : 0 ≤ 1 / Real.pi := (one_div_pos.mpr Real.pi_pos).le
    calc
      1 / Real.pi * |∫ t in (-c)..c, Real.cos (2 * t * (x - y))|
          ≤ 1 / Real.pi * (2 * c) := mul_le_mul_of_nonneg_left hle hpi
      _ = 2 * c / Real.pi := by ring
  · intro n x w
    have hpull : ∑ i : Fin n, ∑ j : Fin n, w i * w j * sincKernel c (x i) (x j) =
        (1 / Real.pi) * ∫ t in (-c)..c,
          ∑ i : Fin n, ∑ j : Fin n, w i * w j * Real.cos (2 * t * (x i - x j)) := by
      simp only [sincKernel]
      have hfactor : ∀ i j : Fin n,
          w i * w j * ((1 / Real.pi) * ∫ t in (-c)..c, Real.cos (2 * t * (x i - x j))) =
          (1 / Real.pi) * ∫ t in (-c)..c, w i * w j * Real.cos (2 * t * (x i - x j)) := by
        intro i j
        rw [intervalIntegral.integral_const_mul]
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      have hint_ij : ∀ i j : Fin n,
          IntervalIntegrable (fun t => w i * w j * Real.cos (2 * t * (x i - x j)))
            MeasureTheory.volume (-c) c := fun i j =>
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable _ _
      have hint_i : ∀ i : Fin n,
          IntervalIntegrable (fun t => ∑ j : Fin n, w i * w j * Real.cos (2 * t * (x i - x j)))
            MeasureTheory.volume (-c) c := fun i =>
        (continuous_finset_sum Finset.univ fun j _ =>
          continuous_const.mul (Real.continuous_cos.comp
            ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum fun i _ => hint_i i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => hint_ij i j]
    rw [hpull]
    refine mul_nonneg (one_div_pos.mpr Real.pi_pos).le ?_
    refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
    have hsq : ∑ i : Fin n, ∑ j : Fin n, w i * w j * Real.cos (2 * t * (x i - x j)) =
        (∑ i : Fin n, w i * Real.cos (2 * t * x i)) ^ 2 +
        (∑ i : Fin n, w i * Real.sin (2 * t * x i)) ^ 2 := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * t * (x i - x j) = 2 * t * x i - 2 * t * x j by ring, Real.cos_sub]
      ring
    rw [hsq]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
