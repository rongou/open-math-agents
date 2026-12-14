import OMAStatements.S_mo_255229
import Mathlib

namespace OMA.MO255229

open OMA.S_mo_255229

open OMA.S_mo_255229

open MeasureTheory

theorem cont (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous (fun u : ℝ => u ^ a * (1 - u) ^ b) := by
  have h1 : Continuous (fun u : ℝ => u ^ a) := Real.continuous_rpow_const ha
  have h2 : Continuous (fun u : ℝ => (1 - u) ^ b) :=
    (Real.continuous_rpow_const hb).comp (continuous_const.sub continuous_id)
  exact h1.mul h2

theorem key (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) (ham : a ≤ m) (hbn : b ≤ n)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ u in (0:ℝ)..x, u ^ m * (1 - u) ^ n ≤ ∫ u in (0:ℝ)..x, u ^ a * (1 - u) ^ b := by
  apply intervalIntegral.integral_mono_on hx0
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact (cont a b ha hb).intervalIntegrable _ _
  · intro u hu
    have h0 : 0 ≤ u := hu.1
    have h1 : u ≤ 1 := hu.2.trans hx1
    have e1 : u ^ m ≤ u ^ a := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 ha ham
    have e2 : (1 - u) ^ n ≤ (1 - u) ^ b := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) hb hbn
    exact mul_le_mul e1 e2 (pow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

theorem upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in (0:ℝ)..1, u ^ a * (1 - u) ^ b ≤ 1 := by
  have h : ∫ u in (0:ℝ)..1, u ^ a * (1 - u) ^ b ≤ ∫ _u in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (cont a b ha hb).intervalIntegrable _ _
    · exact Continuous.intervalIntegrable continuous_const _ _
    · intro u hu
      have e1 : u ^ a ≤ 1 := Real.rpow_le_one hu.1 hu.2 ha
      have e2 : (1 - u) ^ b ≤ 1 := Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) hb
      have e3 : 0 ≤ u ^ a := Real.rpow_nonneg hu.1 _
      have e4 : 0 ≤ (1 - u) ^ b := Real.rpow_nonneg (by linarith [hu.2]) _
      nlinarith
  simpa using h

theorem d1 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 3 / 3) (x ^ 1 * (1 - x) ^ 1) x := by
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 3 / 3) (2 * x / 2 - 3 * x ^ 2 / 3) x :=
    (h2.div_const 2).sub (h3.div_const 3)
  exact h.congr_deriv (by ring)

theorem d2 (x : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u ^ 4 / 2 + u ^ 5 / 5) (x ^ 2 * (1 - x) ^ 2) x := by
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun u : ℝ => u ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h5 : HasDerivAt (fun u : ℝ => u ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have h : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u ^ 4 / 2 + u ^ 5 / 5)
      (3 * x ^ 2 / 3 - 4 * x ^ 3 / 2 + 5 * x ^ 4 / 5) x :=
    ((h3.div_const 3).sub (h4.div_const 2)).add (h5.div_const 5)
  exact h.congr_deriv (by ring)

theorem P1 (x : ℝ) : ∫ u in (0:ℝ)..x, u ^ 1 * (1 - u) ^ 1 = x ^ 2 / 2 - x ^ 3 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun u : ℝ => u ^ 2 / 2 - u ^ 3 / 3) (f' := fun u : ℝ => u ^ 1 * (1 - u) ^ 1)
    (fun y _ => d1 y) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]
  norm_num

theorem P2 : ∫ u in (0:ℝ)..1, u ^ 2 * (1 - u) ^ 2 = 1 / 30 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun u : ℝ => u ^ 3 / 3 - u ^ 4 / 2 + u ^ 5 / 5) (f' := fun u : ℝ => u ^ 2 * (1 - u) ^ 2)
    (fun y _ => d2 y) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]
  norm_num

theorem lhs_le (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    lhs t (1 / 2) 2 ≤ 15 / 2 * (1 - t) := by
  have h : ‖lhs t (1 / 2) 2‖ ≤ 15 / 2 * |1 - t| := by
    unfold lhs
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le ht1.le] at hs
    have hs0 : 0 < s := ht0.trans hs.1
    have hs1 : s ≤ 1 := hs.2
    have hB : 1 / 30 ≤ betaFn (1 + s * 2) (1 + 2 * (1 - s)) := by
      unfold betaFn
      have h := key (1 + s * 2 - 1) (1 + 2 * (1 - s) - 1) (by linarith) (by linarith) 2 2
        (by push_cast; linarith) (by push_cast; linarith) 1 zero_le_one le_rfl
      rw [P2] at h
      exact h
    have hnum : (1 / 2 : ℝ) ^ (s * 2) * (1 - 1 / 2) ^ (2 * (1 - s)) = 1 / 4 := by
      have hp : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hp, ← Real.rpow_add (by norm_num : (0:ℝ) < 1 / 2)]
      have he : s * 2 + 2 * (1 - s) = 2 := by ring
      rw [he, Real.rpow_two]
      norm_num
    have hpos : 0 < betaFn (1 + s * 2) (1 + 2 * (1 - s)) := by linarith
    rw [hnum, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) hpos.le), div_le_iff₀ hpos]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)] at h
  exact (le_abs_self _).trans h

theorem main' : ¬ ((∀ t p φ : ℝ, 0 < t → t < 1 → 0 < p → p < 1 → 0 < φ →
      lhs t p φ = incBeta p (t * φ) (1 + φ * (1 - t))) ∨
    (∀ t p φ : ℝ, 0 < t → t < 1 → 0 < p → p < 1 → 0 < φ →
      lhs t p φ = incBeta p (t * φ) (1 + φ * (1 - t)) / betaFn (t * φ) (1 + φ * (1 - t)))) := by
  have hl := lhs_le (999 / 1000) (by norm_num) (by norm_num)
  have hI : 1 / 12 ≤ incBeta (1 / 2) (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) := by
    unfold incBeta
    have h := key (999 / 1000 * 2 - 1) (1 + 2 * (1 - 999 / 1000) - 1) (by norm_num) (by norm_num)
      1 1 (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    have e : ((1 / 2 : ℝ)) ^ 2 / 2 - (1 / 2) ^ 3 / 3 = 1 / 12 := by norm_num
    rw [P1, e] at h
    exact h
  rintro (H | H)
  · have h := H (999 / 1000) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rw [h] at hl
    linarith
  · have h := H (999 / 1000) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have hB1 : 1 / 6 ≤ betaFn (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) := by
      unfold betaFn
      have h := key (999 / 1000 * 2 - 1) (1 + 2 * (1 - 999 / 1000) - 1) (by norm_num) (by norm_num)
        1 1 (by norm_num) (by norm_num) 1 zero_le_one le_rfl
      have e : ((1 : ℝ)) ^ 2 / 2 - 1 ^ 3 / 3 = 1 / 6 := by norm_num
      rw [P1, e] at h
      exact h
    have hB2 : betaFn (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) ≤ 1 := by
      unfold betaFn
      exact upper _ _ (by norm_num) (by norm_num)
    have hpos : 0 < betaFn (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) := by linarith
    have hle : incBeta (1 / 2) (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) ≤
        incBeta (1 / 2) (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) /
          betaFn (999 / 1000 * 2) (1 + 2 * (1 - 999 / 1000)) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    rw [h] at hl
    linarith

end OMA.MO255229

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  exact OMA.MO255229.main'
