import OMAStatements.S_mo_100223
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_100223

theorem iter_sin (a c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => Real.sin (a * t + c)) =
      fun t => a ^ k * Real.sin (a * t + c + k * (Real.pi / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t => a ^ k * Real.sin (a * t + c + k * (Real.pi / 2)))
        (a ^ k * (Real.cos (a * t + c + k * (Real.pi / 2)) * (a * 1))) t := by
      apply HasDerivAt.const_mul
      apply HasDerivAt.sin
      exact (((hasDerivAt_id t).const_mul a).add_const c).add_const _
    rw [h.deriv]
    have : Real.sin (a * t + c + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
        Real.cos (a * t + c + k * (Real.pi / 2)) := by
      push_cast
      rw [show a * t + c + ((k : ℝ) + 1) * (Real.pi / 2) =
        (a * t + c + k * (Real.pi / 2)) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    rw [this, pow_succ]
    ring

end OMA.S_mo_100223

open OMA.S_mo_100223 in
theorem OMA.solution : type_of% @OMA.S_mo_100223.main := by
  rintro ⟨q, ⟨K, C, hC⟩, hq⟩
  obtain ⟨C1, hC1⟩ := hq (K + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (|C1 * C| + 1)
  set a : ℝ := 2 * Real.pi * N with ha
  have hN0 : (1 : ℝ) ≤ N := by
    have : (0 : ℝ) < N := by linarith [abs_nonneg (C1 * C)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at this)
  have ha1 : 1 ≤ a := by
    rw [ha]; nlinarith [Real.pi_gt_three]
  have haN : (N : ℝ) ≤ a := by rw [ha]; nlinarith [Real.pi_gt_three]
  have hmem : (fun t => Real.sin (a * t + 0)) ∈ V := by
    refine ⟨?_, ?_⟩
    · exact Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    · intro t
      simp only [add_zero]
      rw [show a * (t + 1) = a * t + (N : ℤ) * (2 * Real.pi) by rw [ha]; push_cast; ring]
      exact Real.sin_add_int_mul_two_pi _ _
  set f : V := ⟨_, hmem⟩
  have hf : (f : ℝ → ℝ) = fun t => Real.sin (a * t + 0) := rfl
  have h1 := hC f (a ^ K) (by
    intro j hj t
    rw [hf, iter_sin]
    simp only
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < a ^ j)]
    calc a ^ j * |Real.sin _| ≤ a ^ j * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ a ^ K := by rw [mul_one]; exact pow_le_pow_right₀ ha1 hj)
  set t0 : ℝ := (Real.pi / 2 - ((K + 1 : ℕ) : ℝ) * (Real.pi / 2)) / a
  have h2 := hC1 f t0
  rw [hf, iter_sin] at h2
  simp only at h2
  have hs : a * t0 + 0 + ((K + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by
    simp only [t0]; field_simp; ring
  rw [hs, Real.sin_pi_div_two, mul_one, abs_of_pos (by positivity)] at h2
  have hq0 : 0 ≤ q f := apply_nonneg q f
  have hK : 0 < a ^ K := by positivity
  rcases le_or_gt C1 0 with hc | hc
  · have : C1 * q f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hq0
    have : 0 < a ^ (K + 1) := by positivity
    linarith
  · have h3 : a ^ (K + 1) ≤ C1 * C * a ^ K := by
      calc a ^ (K + 1) ≤ C1 * q f := h2
        _ ≤ C1 * (C * a ^ K) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = C1 * C * a ^ K := by ring
    rw [pow_succ] at h3
    have h4 : a ≤ C1 * C := by
      by_contra h; rw [not_le] at h
      have := mul_lt_mul_of_pos_left h hK
      linarith
    have := le_abs_self (C1 * C)
    linarith
