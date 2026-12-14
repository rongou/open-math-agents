import OMAReductions.R_mo_297054_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Krzyz conjecture, step mo-297054.R1.H1: the cases n = 2 and n = 3 are proved

Proved here: for f holomorphic, nonvanishing, |f| <= 1 on the unit disk,
|a_2| <= 2/e (`krzyz_n2`) and |a_3| <= 2/e (`krzyz_n3`), where a_n = f^(n)(0)/n!
(Hummel-Scheinberg-Zalcman 1977). Write f = exp L, a = L 0, sigma = 2 Re a = -2t.
F = (L - a)/(L + conj a) is a Schwarz function, G = dslope F 0, and
L - a = z G (L - a + sigma). Differentiating this identity at 0 gives
a_2 = f(0) sigma (G'(0) + G(0)^2 (1 - t)) and
a_3 = f(0) sigma (G''(0)/2 + G(0) G'(0) 2 (1 - t) + G(0)^3 (1 - 2t + 2t^2/3)).
Schwarz-Pick (`schwarz_pick0`) and Schur's second inequality (`schur2`) bound the
coefficients of G; the remaining real inequalities (`real_bound`, `real3`) are proved by
splitting t into intervals.
H1, H2: the remaining known cases n = 4 (Tan 1983), n = 5 (Samaris 2003).
-/

namespace OMA.R_mo_297054_R1_H1_R1

open Metric Complex
open OMA.R_mo_297054_R1 (holo_log mobius_le)


lemma QB (u P b c : ℝ) (hu : 0 ≤ u) (hb0 : 0 ≤ b) :
    ((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * u) + b ^ 3 * P ≤
      1 - b ^ 2 + u ^ 2 * b ^ 2 * (1 + b) + b ^ 3 * P := by
  have h1 : (0 : ℝ) < 1 + b := by linarith
  have key : b * c * (2 * u) - u ^ 2 * b ^ 2 * (1 + b) ≤ c ^ 2 / (1 + b) := by
    rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg (c - u * b * (1 + b))]
  linarith

lemma QA (u P b c : ℝ) (hu : 0 ≤ u) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 - b ^ 2) (hA : 1 ≤ b * (1 + u)) :
    ((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * u) + b ^ 3 * P ≤
      b * (1 - b ^ 2) * (1 + 2 * u) + b ^ 3 * P := by
  have h1 : (0 : ℝ) < 1 + b := by linarith
  have e : c ^ 2 / (1 + b) = c ^ 2 * (1 + b)⁻¹ := div_eq_mul_inv _ _
  set s := 1 - b ^ 2 with hs
  have hs' : s = (1 - b) * (1 + b) := by rw [hs]; ring
  -- (s - c) (2 u b - (s + c)/(1+b)) ≥ 0
  have hsc : (s + c) / (1 + b) ≤ 2 * (1 - b) := by
    rw [div_le_iff₀ h1]; nlinarith
  have h2 : 0 ≤ (s - c) * (2 * u * b - (s + c) / (1 + b)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have h3 : (s - c) * (2 * u * b - (s + c) / (1 + b)) =
      (2 * u * b * s - s ^ 2 / (1 + b)) - (2 * u * b * c - c ^ 2 / (1 + b)) := by
    field_simp; ring
  have h4 : s ^ 2 / (1 + b) = (1 - b) * s := by
    rw [div_eq_iff h1.ne', hs']; ring
  rw [h3, h4] at h2
  have : b * (1 - b ^ 2) * (1 + 2 * u) = s - (1 - b) * s + 2 * u * b * s := by rw [← hs]; ring
  rw [this]
  linarith

lemma piece (t0 t1 U0 U1 P1 W E0 : ℝ) (ht0 : 0 ≤ t0) (ht01 : t0 < t1) (hU0 : 0 ≤ U0) (hE0 : 0 ≤ E0)
    (hU : ∀ t : ℝ, t0 ≤ t → t ≤ t1 → U0 ≤ |1 - t| ∧ |1 - t| ≤ U1)
    (hP : ∀ t : ℝ, t0 ≤ t → t ≤ t1 → |1 - 2 * t + 2 * t ^ 2 / 3| ≤ P1)
    (hA : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 1 ≤ b * (1 + U1) →
      b * (1 - b ^ 2) * (1 + 2 * U1) + b ^ 3 * P1 ≤ W)
    (hB : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → b * (1 + U0) ≤ 1 →
      1 - b ^ 2 + U1 ^ 2 * b ^ 2 * (1 + b) + b ^ 3 * P1 ≤ W)
    (hE : E0 ≤ Real.exp (t0 - 1)) (hW1 : t0 * W ≤ E0) (hW2 : t1 * W ≤ E0 * (1 + t1 - t0))
    (t b c : ℝ) (h0 : t0 ≤ t) (h1 : t ≤ t1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) := by
  obtain ⟨hu0, hu1⟩ := hU t h0 h1
  have hp := hP t h0 h1
  have hpn := abs_nonneg (1 - 2 * t + 2 * t ^ 2 / 3)
  set u := |1 - t|
  set P := |1 - 2 * t + 2 * t ^ 2 / 3|
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hQ : ((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * u) + b ^ 3 * P ≤ W := by
    by_cases hc : 1 ≤ b * (1 + u)
    · refine (QA u P b c (by linarith) hb0 hb1 hc0 hc1 hc).trans ?_
      refine le_trans ?_ (hA b hb0 hb1 (by nlinarith))
      have hs : 0 ≤ b * (1 - b ^ 2) := mul_nonneg hb0 (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hu1 hs, mul_le_mul_of_nonneg_left hp hb3]
    · push Not at hc
      refine (QB u P b c (by linarith) hb0).trans ?_
      refine le_trans ?_ (hB b hb0 hb1 (by nlinarith))
      have hs : 0 ≤ b ^ 2 * (1 + b) := by positivity
      have hu2 : u ^ 2 ≤ U1 ^ 2 := pow_le_pow_left₀ (by linarith) hu1 2
      nlinarith [mul_le_mul_of_nonneg_left hu2 hs, mul_le_mul_of_nonneg_left hp hb3]
  have hexp : E0 * (1 + (t - t0)) ≤ Real.exp (t - 1) := by
    have e : Real.exp (t - 1) = Real.exp (t0 - 1) * Real.exp (t - t0) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := Real.add_one_le_exp (t - t0)
    have hpos : 0 ≤ 1 + (t - t0) := by linarith
    calc E0 * (1 + (t - t0)) ≤ Real.exp (t0 - 1) * (1 + (t - t0)) :=
          mul_le_mul_of_nonneg_right hE hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have ht : 0 ≤ t := by linarith
  have hlin : t * W ≤ E0 * (1 + (t - t0)) := by
    have key : 0 ≤ (t1 - t0) * (E0 * (1 + (t - t0)) - t * W) := by
      nlinarith [mul_le_mul_of_nonneg_left hW1 (by linarith : (0 : ℝ) ≤ t1 - t),
        mul_le_mul_of_nonneg_left hW2 (by linarith : (0 : ℝ) ≤ t - t0)]
    have := (mul_nonneg_iff_of_pos_left (sub_pos.2 ht01)).mp key
    linarith
  calc _ ≤ t * W := mul_le_mul_of_nonneg_left hQ ht
    _ ≤ _ := hlin.trans hexp

lemma pc0 (t b c : ℝ) (h0 : (0:ℝ) ≤ t) (h1 : t ≤ (3/10:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (0:ℝ) (3/10:ℝ) (7/10:ℝ) (1:ℝ) (1:ℝ) (1419/1000:ℝ) (1839/5000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.707)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.588)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (by
      rw [show (0:ℝ) - 1 = (0:ℝ) + (-1) by ring, Real.exp_add]
      nlinarith [Real.add_one_le_exp (0:ℝ), Real.exp_neg_one_gt_d9, Real.exp_pos (0:ℝ),
        Real.exp_pos (-1)])
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc1 (t b c : ℝ) (h0 : (3/10:ℝ) ≤ t) (h1 : t ≤ (1/2:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (3/10:ℝ) (1/2:ℝ) (1/2:ℝ) (7/10:ℝ) (23/50:ℝ) (529/500:ℝ) (2391/5000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonneg (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.642)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.667)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (by
      rw [show (3/10:ℝ) - 1 = (3/10:ℝ) + (-1) by ring, Real.exp_add]
      nlinarith [Real.add_one_le_exp (3/10:ℝ), Real.exp_neg_one_gt_d9, Real.exp_pos (3/10:ℝ),
        Real.exp_pos (-1)])
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc2 (t b c : ℝ) (h0 : (3/2:ℝ) ≤ t) (h1 : t ≤ (17/10:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (3/2:ℝ) (17/10:ℝ) (1/2:ℝ) (7/10:ℝ) (1/2:ℝ) (107/100:ℝ) (16487/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.649)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.667)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (3/2:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc3 (t b c : ℝ) (h0 : (17/10:ℝ) ≤ t) (h1 : t ≤ (37/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (17/10:ℝ) (37/20:ℝ) (7/10:ℝ) (17/20:ℝ) (71/150:ℝ) (1151/1000:ℝ) (20137/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.636)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.588)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (17/10:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc4 (t b c : ℝ) (h0 : (37/20:ℝ) ≤ t) (h1 : t ≤ (2:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (37/20:ℝ) (2:ℝ) (17/20:ℝ) (1:ℝ) (251/600:ℝ) (1249/1000:ℝ) (5849/2500:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.622)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.541)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (37/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc5 (t b c : ℝ) (h0 : (2:ℝ) ≤ t) (h1 : t ≤ (43/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (2:ℝ) (43/20:ℝ) (1:ℝ) (23/20:ℝ) (1/3:ℝ) (168/125:ℝ) (13591/5000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.609)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.500)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (2:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc6 (t b c : ℝ) (h0 : (43/20:ℝ) ≤ t) (h1 : t ≤ (23/10:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (43/20:ℝ) (23/10:ℝ) (23/20:ℝ) (13/10:ℝ) (131/600:ℝ) (717/500:ℝ) (31581/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.596)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.465)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (43/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc7 (t b c : ℝ) (h0 : (23/10:ℝ) ≤ t) (h1 : t ≤ (5/2:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (23/10:ℝ) (5/2:ℝ) (13/10:ℝ) (3/2:ℝ) (1/6:ℝ) (789/500:ℝ) (9173/2500:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.590)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.435)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (23/10:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc8 (t b c : ℝ) (h0 : (5/2:ℝ) ≤ t) (h1 : t ≤ (53/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (5/2:ℝ) (53/20:ℝ) (3/2:ℝ) (33/20:ℝ) (229/600:ℝ) (87/50:ℝ) (2801/625:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.605)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.400)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (5/2:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc9 (t b c : ℝ) (h0 : (53/20:ℝ) ≤ t) (h1 : t ≤ (14/5:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (53/20:ℝ) (14/5:ℝ) (33/20:ℝ) (9/5:ℝ) (47/75:ℝ) (1911/1000:ℝ) (52069/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.621)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.377)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (53/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc10 (t b c : ℝ) (h0 : (14/5:ℝ) ≤ t) (h1 : t ≤ (3:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (14/5:ℝ) (3:ℝ) (9/5:ℝ) (2:ℝ) (1:ℝ) (2159/1000:ℝ) (12099/2000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.645)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.357)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (14/5:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc11 (t b c : ℝ) (h0 : (3:ℝ) ≤ t) (h1 : t ≤ (16/5:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (3:ℝ) (16/5:ℝ) (2:ℝ) (11/5:ℝ) (107/75:ℝ) (2431/1000:ℝ) (73887/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.673)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.333)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (3:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc12 (t b c : ℝ) (h0 : (16/5:ℝ) ≤ t) (h1 : t ≤ (69/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (16/5:ℝ) (69/20:ℝ) (11/5:ℝ) (49/20:ℝ) (407/200:ℝ) (563/200:ℝ) (90241/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.713)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.312)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (16/5:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc13 (t b c : ℝ) (h0 : (69/20:ℝ) ≤ t) (h1 : t ≤ (37/10:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (69/20:ℝ) (37/10:ℝ) (49/20:ℝ) (27/10:ℝ) (409/150:ℝ) (1631/500:ℝ) (7241/625:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.762)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.290)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (69/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc14 (t b c : ℝ) (h0 : (37/10:ℝ) ≤ t) (h1 : t ≤ (4:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (37/10:ℝ) (4:ℝ) (27/10:ℝ) (3:ℝ) (11/3:ℝ) (3917/1000:ℝ) (74361/5000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.837)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.270)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (37/10:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc15 (t b c : ℝ) (h0 : (4:ℝ) ≤ t) (h1 : t ≤ (87/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (4:ℝ) (87/20:ℝ) (3:ℝ) (67/20:ℝ) (983/200:ℝ) (4943/1000:ℝ) (200633/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.960)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.250)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (4:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc16 (t b c : ℝ) (h0 : (87/20:ℝ) ≤ t) (h1 : t ≤ (47/10:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (87/20:ℝ) (47/10:ℝ) (67/20:ℝ) (37/10:ℝ) (949/150:ℝ) (3173/500:ℝ) (284331/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 1.000)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.230)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (87/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc17 (t b c : ℝ) (h0 : (47/10:ℝ) ≤ t) (h1 : t ≤ (103/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (47/10:ℝ) (103/20:ℝ) (37/10:ℝ) (83/20:ℝ) (5029/600:ℝ) (8407/1000:ℝ) (25157/625:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 1.000)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.213)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (47/10:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc18 (t b c : ℝ) (h0 : (103/20:ℝ) ≤ t) (h1 : t ≤ (117/20:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (103/20:ℝ) (117/20:ℝ) (83/20:ℝ) (97/20:ℝ) (2423/200:ℝ) (1519/125:ℝ) (627799/10000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 1.000)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.194)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (103/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pc19 (t b c : ℝ) (h0 : (117/20:ℝ) ≤ t) (h1 : t ≤ (7:ℝ)) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) :=
  piece (117/20:ℝ) (7:ℝ) (97/20:ℝ) (6:ℝ) (59/3:ℝ) (9863/500:ℝ) (621643/5000:ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
    (fun t h0 h1 => by
      have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
      have q2 := sq_nonneg (t - 3 / 2)
      have q3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 1.000)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h1) h0
      have q6 := mul_nonneg (sub_nonneg.2 h1) q3
      have q7 := mul_nonneg (sub_nonneg.2 h2) h0
      nlinarith)
    (fun b h0 h1 h2 => by
      have q1 := mul_nonneg h0 h0
      have q2 := mul_nonneg q1 h0
      have q3 := sq_nonneg (b - 0.171)
      have q4 := mul_nonneg h0 q3
      have q5 := mul_nonneg (sub_nonneg.2 h2) h0
      have q6 := mul_nonneg (sub_nonneg.2 h2) q3
      have q7 := mul_nonneg (sub_nonneg.2 h1) h0
      nlinarith)
    (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (117/20:ℝ) - 1 by norm_num) 10))
    (by norm_num) (by norm_num) t b c h0 h1 hb0 hb1 hc0 hc1

lemma pmid (t b c : ℝ) (h0 : 1 / 2 ≤ t) (h1 : t ≤ 3 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) := by
  have hu0 := abs_nonneg (1 - t)
  have hQ := QB (|1 - t|) (|1 - 2 * t + 2 * t ^ 2 / 3|) b c hu0 hb0
  have hu2 : |1 - t| ^ 2 = (1 - t) ^ 2 := sq_abs _
  have hp : |1 - 2 * t + 2 * t ^ 2 / 3| ≤ 1 - 2 * (1 - t) ^ 2 := by
    have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 3
  have hB : 1 - b ^ 2 + |1 - t| ^ 2 * b ^ 2 * (1 + b) + b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3| ≤ 1 := by
    rw [hu2]
    have h3 := mul_le_mul_of_nonneg_left hp hb3
    have hu1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have h4 : 0 ≤ b ^ 2 * (1 - (1 - t) ^ 2) * (1 - b) :=
      mul_nonneg (mul_nonneg (sq_nonneg b) (by linarith)) (by linarith)
    nlinarith
  have ht : 0 ≤ t := by linarith
  have he : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hQ.trans hB) ht
    _ ≤ _ := by linarith

lemma pbig (t b c : ℝ) (h0 : 7 ≤ t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) := by
  have hu : |1 - t| = t - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  have hp : |1 - 2 * t + 2 * t ^ 2 / 3| = 1 - 2 * t + 2 * t ^ 2 / 3 := by
    rw [abs_of_nonneg (by nlinarith)]
  have hb3 : b ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
  have hP0 : 0 ≤ 1 - 2 * t + 2 * t ^ 2 / 3 := by nlinarith
  have hQ : ((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3| ≤ 3 + 4 / 5 * (t - 1) + (1 - 2 * t + 2 * t ^ 2 / 3) := by
    by_cases hc : 1 ≤ b * (1 + |1 - t|)
    · refine (QA _ _ b c (abs_nonneg _) hb0 hb1 hc0 hc1 hc).trans ?_
      rw [hu, hp]
      have hs : b * (1 - b ^ 2) ≤ 2 / 5 := by nlinarith [sq_nonneg (b - 577 / 1000)]
      have hs0 : 0 ≤ b * (1 - b ^ 2) := mul_nonneg hb0 (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ 1 + 2 * (t - 1)),
        mul_le_mul_of_nonneg_right hb3 hP0]
    · push Not at hc
      refine (QB _ _ b c (abs_nonneg _) hb0).trans ?_
      rw [hu] at hc ⊢
      rw [hp]
      have hub : (t - 1) * b ≤ 1 := by nlinarith
      have hub0 : 0 ≤ (t - 1) * b := mul_nonneg (by linarith) hb0
      have h2 : (t - 1) ^ 2 * b ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 1 + b),
        mul_le_mul_of_nonneg_right hb3 hP0, sq_nonneg b]
  have ht : 0 ≤ t := by linarith
  refine (mul_le_mul_of_nonneg_left hQ ht).trans ?_
  have hx : (0 : ℝ) ≤ t - 1 := by linarith
  have he := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he
  push_cast at he
  have y0 : 0 ≤ t - 7 := by linarith
  nlinarith [pow_nonneg y0 2, pow_nonneg y0 3, pow_nonneg y0 4, pow_nonneg y0 5,
    pow_nonneg y0 6, pow_nonneg y0 7]

lemma tq (t b c : ℝ) (ht : 0 < t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 - b ^ 2) :
    t * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ Real.exp (t - 1) := by
  rcases le_or_gt t (3/10 : ℝ) with h1 | h1
  · exact pc0 t b c (by linarith) h1 hb0 hb1 hc0 hc1
  rcases le_or_gt t (1/2 : ℝ) with h3 | h3
  · exact pc1 t b c (by linarith) h3 hb0 hb1 hc0 hc1
  rcases le_or_gt t (3/2 : ℝ) with h5 | h5
  · exact pmid t b c (by linarith) (by linarith) hb0 hb1
  rcases le_or_gt t (17/10 : ℝ) with h7 | h7
  · exact pc2 t b c (by linarith) h7 hb0 hb1 hc0 hc1
  rcases le_or_gt t (37/20 : ℝ) with h9 | h9
  · exact pc3 t b c (by linarith) h9 hb0 hb1 hc0 hc1
  rcases le_or_gt t (2 : ℝ) with h11 | h11
  · exact pc4 t b c (by linarith) h11 hb0 hb1 hc0 hc1
  rcases le_or_gt t (43/20 : ℝ) with h13 | h13
  · exact pc5 t b c (by linarith) h13 hb0 hb1 hc0 hc1
  rcases le_or_gt t (23/10 : ℝ) with h15 | h15
  · exact pc6 t b c (by linarith) h15 hb0 hb1 hc0 hc1
  rcases le_or_gt t (5/2 : ℝ) with h17 | h17
  · exact pc7 t b c (by linarith) h17 hb0 hb1 hc0 hc1
  rcases le_or_gt t (53/20 : ℝ) with h19 | h19
  · exact pc8 t b c (by linarith) h19 hb0 hb1 hc0 hc1
  rcases le_or_gt t (14/5 : ℝ) with h21 | h21
  · exact pc9 t b c (by linarith) h21 hb0 hb1 hc0 hc1
  rcases le_or_gt t (3 : ℝ) with h23 | h23
  · exact pc10 t b c (by linarith) h23 hb0 hb1 hc0 hc1
  rcases le_or_gt t (16/5 : ℝ) with h25 | h25
  · exact pc11 t b c (by linarith) h25 hb0 hb1 hc0 hc1
  rcases le_or_gt t (69/20 : ℝ) with h27 | h27
  · exact pc12 t b c (by linarith) h27 hb0 hb1 hc0 hc1
  rcases le_or_gt t (37/10 : ℝ) with h29 | h29
  · exact pc13 t b c (by linarith) h29 hb0 hb1 hc0 hc1
  rcases le_or_gt t (4 : ℝ) with h31 | h31
  · exact pc14 t b c (by linarith) h31 hb0 hb1 hc0 hc1
  rcases le_or_gt t (87/20 : ℝ) with h33 | h33
  · exact pc15 t b c (by linarith) h33 hb0 hb1 hc0 hc1
  rcases le_or_gt t (47/10 : ℝ) with h35 | h35
  · exact pc16 t b c (by linarith) h35 hb0 hb1 hc0 hc1
  rcases le_or_gt t (103/20 : ℝ) with h37 | h37
  · exact pc17 t b c (by linarith) h37 hb0 hb1 hc0 hc1
  rcases le_or_gt t (117/20 : ℝ) with h39 | h39
  · exact pc18 t b c (by linarith) h39 hb0 hb1 hc0 hc1
  rcases le_or_gt t (7 : ℝ) with h41 | h41
  · exact pc19 t b c (by linarith) h41 hb0 hb1 hc0 hc1
  exact pbig t b c (by linarith) hb0 hb1 hc0 hc1

lemma real3 (t b c : ℝ) (ht : 0 < t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 - b ^ 2) :
    Real.exp (-t) * (2 * t) * (((1 - b ^ 2) - c ^ 2 / (1 + b)) + b * c * (2 * |1 - t|) +
      b ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) ≤ 2 / Real.exp 1 := by
  have h := tq t b c ht hb0 hb1 hc0 hc1
  have hm : Real.exp (-t) * Real.exp (t - 1) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hE : 2 / Real.exp 1 = 2 * Real.exp (-1) := by rw [Real.exp_neg]; ring
  rw [hE, ← hm]
  have hp := (Real.exp_pos (-t)).le
  nlinarith [mul_le_mul_of_nonneg_left h hp]

/-- Mobius map of the closed disk: `‖(w - c)/(1 - conj c * w)‖ ≤ 1`. -/
lemma mob_disk (c w : ℂ) (hc : ‖c‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 1 := by
  have hc2 : c.re * c.re + c.im * c.im < 1 := by
    have h := Complex.sq_norm c
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg c]
  have hw2 : w.re * w.re + w.im * w.im ≤ 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg w]
  have hd : 1 - starRingEnd ℂ c * w ≠ 0 := by
    intro h
    have h1 : starRingEnd ℂ c * w = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_conj, norm_one] at h2
    nlinarith [norm_nonneg c, norm_nonneg w]
  rw [norm_div, div_le_one (norm_pos_iff.mpr hd)]
  have key : ‖w - c‖ ^ 2 ≤ ‖1 - starRingEnd ℂ c * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2.le) (sub_nonneg.mpr hw2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key

/-- Schwarz-Pick at the origin: `‖G'(0)‖ ≤ 1 - ‖G(0)‖^2`. -/
lemma schwarz_pick0 (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1) : ‖deriv G 0‖ ≤ 1 - ‖G 0‖ ^ 2 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 → r * ‖deriv G 0‖ ≤ 1 - r ^ 2 * ‖G 0‖ ^ 2 := by
    intro r hr0 hr1
    set c : ℂ := (r : ℂ) * G 0 with hc
    have hrn : ∀ z : ℂ, ‖(r : ℂ) * G z‖ = r * ‖G z‖ := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hcn : ‖c‖ = r * ‖G 0‖ := hrn 0
    have hc1 : ‖c‖ < 1 := by rw [hcn]; nlinarith [hb 0 m0, norm_nonneg (G 0)]
    have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖(r : ℂ) * G z‖ ≤ 1 := by
      intro z hz
      rw [hrn]; nlinarith [hb z hz, norm_nonneg (G z)]
    have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ c * ((r : ℂ) * G z) ≠ 0 := by
      intro z hz h
      have h1 : starRingEnd ℂ c * ((r : ℂ) * G z) = 1 := by linear_combination -h
      have h2 := congrArg norm h1
      rw [norm_mul, Complex.norm_conj, norm_one] at h2
      nlinarith [hle z hz, norm_nonneg ((r : ℂ) * G z), norm_nonneg c]
    set H : ℂ → ℂ := fun z => ((r : ℂ) * G z - c) / (1 - starRingEnd ℂ c * ((r : ℂ) * G z))
      with hH
    have hHd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt H
        (((r : ℂ) * deriv G z * (1 - starRingEnd ℂ c * ((r : ℂ) * G z)) -
          ((r : ℂ) * G z - c) * (-(starRingEnd ℂ c * ((r : ℂ) * deriv G z)))) /
          (1 - starRingEnd ℂ c * ((r : ℂ) * G z)) ^ 2) z := by
      intro z hz
      have hGz : HasDerivAt G (deriv G z) z :=
        ((hG z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h1 : HasDerivAt (fun w => (r : ℂ) * G w - c) ((r : ℂ) * deriv G z) z :=
        (hGz.const_mul _).sub_const c
      have h2 : HasDerivAt (fun w => 1 - starRingEnd ℂ c * ((r : ℂ) * G w))
          (-(starRingEnd ℂ c * ((r : ℂ) * deriv G z))) z :=
        ((hGz.const_mul _).const_mul _).const_sub 1
      exact h1.div h2 (hden z hz)
    have hHD : DifferentiableOn ℂ H (ball 0 1) :=
      fun z hz => (hHd z hz).differentiableAt.differentiableWithinAt
    have hH0 : H 0 = 0 := by simp [hH, hc]
    have hmaps : Set.MapsTo H (ball 0 1) (closedBall (H 0) 1) := by
      intro z hz
      rw [hH0, mem_closedBall, dist_zero_right]
      exact mob_disk c _ hc1 (hle z hz)
    have hS := Complex.norm_deriv_le_div_of_mapsTo_ball hHD hmaps one_pos
    rw [(hHd 0 m0).deriv, ← hc] at hS
    have hk : 1 - starRingEnd ℂ c * c = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hkpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have hk0 : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hsimp : ((r : ℂ) * deriv G 0 * (1 - starRingEnd ℂ c * c) -
          (c - c) * (-(starRingEnd ℂ c * ((r : ℂ) * deriv G 0)))) /
          (1 - starRingEnd ℂ c * c) ^ 2 = (r : ℂ) * deriv G 0 / ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [hk]; field_simp; ring
    rw [hsimp, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr0, abs_of_pos hkpos, div_one,
      div_le_one hkpos, hcn] at hS
    nlinarith
  have X0 := norm_nonneg (deriv G 0)
  have Y0 := norm_nonneg (G 0)
  have Y1 : ‖G 0‖ ≤ 1 := hb 0 m0
  by_contra hcon
  push Not at hcon
  set Z := ‖deriv G 0‖ + ‖G 0‖ ^ 2 with hZ
  have hZ1 : 1 < Z := by linarith
  set r := (1 + Z) / (2 * Z) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have h := key r hr0 hr1
  have h2 : r ^ 2 * Z ≤ 1 := by
    have : r ^ 2 * ‖deriv G 0‖ ≤ r * ‖deriv G 0‖ := by
      have : r ^ 2 ≤ r := by nlinarith
      exact mul_le_mul_of_nonneg_right this X0
    rw [hZ]; nlinarith
  have h3 : r ^ 2 * Z = (1 + Z) ^ 2 / (4 * Z) := by
    rw [hr]; field_simp; ring
  rw [h3, div_le_one (by positivity)] at h2
  nlinarith

/-- `t (t - 1) ≤ e^(t-1)` for `t ≥ 2`. -/
lemma poly_exp (x : ℝ) (hx : 1 ≤ x) : x * (x + 1) ≤ Real.exp x := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by linarith)
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [he]
  have h0 : 0 ≤ 1 + x / 2 + (x / 2) ^ 2 / 2 := by positivity
  have h1 : (1 + x / 2 + (x / 2) ^ 2 / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (x - 2), sq_nonneg (x - 1), mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x - 2))]

/-- The final real estimate. -/
lemma real_bound (t b : ℝ) (ht : 0 < t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.exp (-t) * (2 * t) * ((1 - b) + b * |1 - t|) ≤ 2 / Real.exp 1 := by
  have hE : 2 / Real.exp 1 = 2 * Real.exp (-1) := by rw [Real.exp_neg]; ring
  have hm : Real.exp (t - 1) * Real.exp (-t) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (-t)
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have h2 : t * |1 - t| ≤ Real.exp (t - 1) := by
    rcases le_or_gt t 2 with h | h
    · have : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (1 - t)]
    · rw [abs_of_neg (by linarith : 1 - t < 0)]
      have := poly_exp (t - 1) (by linarith)
      nlinarith
  have k1 : t * Real.exp (-t) ≤ Real.exp (-1) := by
    rw [← hm]; exact mul_le_mul_of_nonneg_right h1 hpos.le
  have k2 : t * |1 - t| * Real.exp (-t) ≤ Real.exp (-1) := by
    rw [← hm]; exact mul_le_mul_of_nonneg_right h2 hpos.le
  rw [hE]
  have e1 : Real.exp (-t) * (2 * t) * ((1 - b) + b * |1 - t|) =
      2 * ((1 - b) * (t * Real.exp (-t)) + b * (t * |1 - t| * Real.exp (-t))) := by ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr hb1)
  have := mul_le_mul_of_nonneg_left k2 hb0
  nlinarith

/-- Core `n = 2` estimate when `‖g 0‖ < 1`. -/
theorem krzyz_two_strict (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 2 g 0 / 2‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  obtain ⟨a, ha_def⟩ : ∃ a, a = L 0 := ⟨_, rfl⟩
  have hare : a.re = Real.log ‖g 0‖ := by rw [ha_def, hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = a + starRingEnd ℂ a := ⟨_, rfl⟩
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun z => (L z - a) / (L z + starRingEnd ℂ a) :=
    ⟨_, rfl⟩
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    rw [hFdef]
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by
    rw [hFdef]
    show (L 0 - a) / _ = 0
    rw [← ha_def, sub_self, zero_div]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right, hFdef]
    exact mobius_le a (L z) ha (hre z hz)
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = dslope F 0 := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    rw [hGdef]; exact (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    rw [hGdef]; simpa using this
  have hSP := schwarz_pick0 G hGd hGb
  have hFG : ∀ z, F z = z * G z := by
    intro z
    have := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul, ← hGdef] at this
    exact this.symm
  have hid : ∀ z ∈ ball (0 : ℂ) 1, L z - a = z * G z * (L z - a + σ) := by
    intro z hz
    have h1 := hFG z
    rw [hFdef] at h1
    have e : L z - a + σ = L z + starRingEnd ℂ a := by rw [hσ]; ring
    rw [e, ← h1, div_mul_cancel₀ _ (hden z hz)]
  have hGda : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z := fun z hz =>
    ((hGd z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hA : ∀ z ∈ ball (0 : ℂ) 1, deriv g z / g z =
      (1 * G z + z * deriv G z) * (L z - a + σ) + z * G z * (deriv g z / g z) := by
    intro z hz
    have h1 := ((hasDerivAt_id' z).mul (hGda z hz)).mul (((hL z hz).sub_const a).add_const σ)
    have h2 : HasDerivAt (fun w => L w - a) (deriv g z / g z) z := (hL z hz).sub_const a
    have heq : (fun w => L w - a) =ᶠ[nhds z] (fun w => w * G w * (L w - a + σ)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw => hid w hw)
    exact h2.unique (h1.congr_of_eventuallyEq heq)
  have hgd' : DifferentiableOn ℂ (deriv g) (ball 0 1) := hg.deriv isOpen_ball
  have hL'diff : DifferentiableAt ℂ (fun z => deriv g z / g z) 0 :=
    ((hgd' 0 m0).differentiableAt hD).div ((hg 0 m0).differentiableAt hD) hg0
  have hG'diff : DifferentiableAt ℂ (deriv G) 0 :=
    ((hGd.deriv isOpen_ball) 0 m0).differentiableAt hD
  have hl1 : deriv g 0 / g 0 = σ * G 0 := by
    have := hA 0 m0
    rw [← ha_def] at this
    rw [this]; ring
  have hB : deriv (fun z => deriv g z / g z) 0 =
      2 * σ * deriv G 0 + 2 * G 0 * (deriv g 0 / g 0) := by
    have hR := (((hGda 0 m0).const_mul (1 : ℂ)).add ((hasDerivAt_id' (0 : ℂ)).mul
      hG'diff.hasDerivAt)).mul (((hL 0 m0).sub_const a).add_const σ) |>.add
      (((hasDerivAt_id' (0 : ℂ)).mul (hGda 0 m0)).mul hL'diff.hasDerivAt)
    have heq : (fun z => deriv g z / g z) =ᶠ[nhds (0 : ℂ)]
        (fun w => (1 * G w + w * deriv G w) * (L w - a + σ) + w * G w * (deriv g w / g w)) :=
      Filter.eventually_of_mem hD (fun w hw => hA w hw)
    have key := hL'diff.hasDerivAt.unique (hR.congr_of_eventuallyEq heq)
    rw [key, ← ha_def]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hderiv_eq : deriv g =ᶠ[nhds (0 : ℂ)] (fun z => (deriv g z / g z) * g z) :=
    Filter.eventually_of_mem hD (fun z hz => by
      show deriv g z = deriv g z / g z * g z
      rw [div_mul_cancel₀ _ (hb z hz).1])
  have hg0d : HasDerivAt g (deriv g 0) 0 := ((hg 0 m0).differentiableAt hD).hasDerivAt
  have hC : iteratedDeriv 2 g 0 = deriv (fun z => deriv g z / g z) 0 * g 0 +
      (deriv g 0 / g 0) * deriv g 0 := by
    show iteratedDeriv (1 + 1) g 0 = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    exact (hL'diff.hasDerivAt.mul hg0d).deriv
  have e1 : deriv g 0 = σ * G 0 * g 0 := by rw [← hl1, div_mul_cancel₀ _ hg0]
  have hσr : σ = ((2 * a.re : ℝ) : ℂ) := by rw [hσ, Complex.add_conj]
  have hE : iteratedDeriv 2 g 0 / 2 =
      g 0 * ((2 * a.re : ℝ) : ℂ) * (deriv G 0 + G 0 ^ 2 * ((1 - (-a.re) : ℝ) : ℂ)) := by
    rw [hC, hB, hl1, e1, ← hσr]
    have : ((1 - (-a.re) : ℝ) : ℂ) = 1 + σ / 2 := by rw [hσr]; push_cast; ring
    rw [this]; ring
  have ht0 : 0 < -a.re := by linarith
  have hnorm : ‖iteratedDeriv 2 g 0 / 2‖ =
      ‖g 0‖ * (2 * (-a.re)) * ‖deriv G 0 + G 0 ^ 2 * ((1 - (-a.re) : ℝ) : ℂ)‖ := by
    rw [hE, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : 2 * a.re < 0)]
    ring
  have htri : ‖deriv G 0 + G 0 ^ 2 * ((1 - (-a.re) : ℝ) : ℂ)‖ ≤
      (1 - ‖G 0‖ ^ 2) + ‖G 0‖ ^ 2 * |1 - (-a.re)| := by
    calc _ ≤ ‖deriv G 0‖ + ‖G 0 ^ 2 * ((1 - (-a.re) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖deriv G 0‖ + ‖G 0‖ ^ 2 * |1 - (-a.re)| := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by linarith [hSP]
  have hg0e : ‖g 0‖ = Real.exp (-(-a.re)) := by rw [neg_neg, hare, Real.exp_log hpos]
  have hbd := real_bound (-a.re) (‖G 0‖ ^ 2) ht0 (sq_nonneg _)
    (by nlinarith [hGb 0 m0, norm_nonneg (G 0)])
  rw [hnorm, hg0e]
  calc _ ≤ Real.exp (-(-a.re)) * (2 * (-a.re)) *
        ((1 - ‖G 0‖ ^ 2) + ‖G 0‖ ^ 2 * |1 - (-a.re)|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ 2 / Real.exp 1 := hbd

/-- The case `n = 2` of the Krzyz conjecture: `|f''(0)/2| ≤ 2/e`. -/
theorem krzyz_n2 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 → r * ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    obtain ⟨g, hg_def⟩ : ∃ g : ℂ → ℂ, g = fun z => (r : ℂ) * f z := ⟨_, rfl⟩
    have hgd : DifferentiableOn ℂ g (ball 0 1) := by rw [hg_def]; exact hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      rw [hg_def]
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      rw [hg_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 2 g 0 = (r : ℂ) * iteratedDeriv 2 f 0 := by
      show iteratedDeriv (1 + 1) g 0 = (r : ℂ) * iteratedDeriv (1 + 1) f 0
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hg_def,
        deriv_const_mul_field', deriv_const_mul_field']
    have h := krzyz_two_strict g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0] at h
    exact h
  by_contra hcon
  push Not at hcon
  set c := 2 / Real.exp 1 with hc
  have hc0 : 0 < c := by positivity
  set d := ‖iteratedDeriv 2 f 0 / 2‖
  have hd : 0 < d := lt_trans hc0 hcon
  have h := key ((c + d) / (2 * d)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)
  have : (c + d) / (2 * d) * d = (c + d) / 2 := by field_simp
  rw [this] at h
  linarith

/-- In the form of `H1` at `n = 2`. -/
theorem krzyz_H1_two (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 2 f 0 / (Nat.factorial 2 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have h2 : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [h2]; exact krzyz_n2 f hf hb

lemma dat {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ u z :=
  hu.differentiableAt (isOpen_ball.mem_nhds hz)

lemma dcongr {u v : ℂ → ℂ} (h : Set.EqOn u v (ball (0 : ℂ) 1)) :
    Set.EqOn (deriv u) (deriv v) (ball (0 : ℂ) 1) := fun z hz =>
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) h)

lemma zbase {Y P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 1))
    (h : Set.EqOn Y (fun z => z * P z) (ball (0 : ℂ) 1)) :
    Set.EqOn (deriv Y) (fun z => 1 * P z + z * deriv P z) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [dcongr h hz]
  have h1 : HasDerivAt (fun z => z * P z) (1 * P z + z * deriv P z) z :=
    (hasDerivAt_id' z).mul (dat hP hz).hasDerivAt
  exact h1.deriv

lemma zstep {W S : ℂ → ℂ} (k : ℂ) (hS : DifferentiableOn ℂ S (ball 0 1))
    (h : Set.EqOn W (fun z => k * S z + z * deriv S z) (ball (0 : ℂ) 1)) :
    Set.EqOn (deriv W) (fun z => (k + 1) * deriv S z + z * deriv (deriv S) z)
      (ball (0 : ℂ) 1) := by
  intro z hz
  rw [dcongr h hz]
  have h1 : HasDerivAt (fun z => k * S z + z * deriv S z)
      (k * deriv S z + (1 * deriv S z + z * deriv (deriv S) z)) z :=
    ((dat hS hz).hasDerivAt.const_mul k).add
      ((hasDerivAt_id' z).mul (dat (hS.deriv isOpen_ball) hz).hasDerivAt)
  rw [h1.deriv]; ring

lemma dmul {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) :
    Set.EqOn (deriv (fun z => u z * v z)) (fun z => deriv u z * v z + u z * deriv v z)
      (ball (0 : ℂ) 1) :=
  fun z hz => ((dat hu hz).hasDerivAt.mul (dat hv hz).hasDerivAt).deriv

lemma dmul2 {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) :
    deriv (deriv (fun z => u z * v z)) 0 = deriv (deriv u) 0 * v 0 +
      2 * (deriv u 0 * deriv v 0) + u 0 * deriv (deriv v) 0 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [dcongr (dmul hu hv) m0]
  have hu' := hu.deriv isOpen_ball
  have hv' := hv.deriv isOpen_ball
  have h : HasDerivAt (fun z => deriv u z * v z + u z * deriv v z)
      (deriv (deriv u) 0 * v 0 + deriv u 0 * deriv v 0 +
        (deriv u 0 * deriv v 0 + u 0 * deriv (deriv v) 0)) 0 :=
    ((dat hu' m0).hasDerivAt.mul (dat hv m0).hasDerivAt).add
      ((dat hu m0).hasDerivAt.mul (dat hv' m0).hasDerivAt)
  rw [h.deriv]; ring

lemma lim_one (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (h : ∀ r : ℝ, 0 < r → r < 1 → A r ≤ B r) : A 1 ≤ B 1 := by
  have hmem : ∀ᶠ r in nhdsWithin (1 : ℝ) (Set.Iio 1), A r ≤ B r := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact h r hr.1 hr.2
  exact le_of_tendsto_of_tendsto ((hA.tendsto 1).mono_left nhdsWithin_le_nhds)
    ((hB.tendsto 1).mono_left nhdsWithin_le_nhds) hmem

/-- Schur's second inequality when `‖G 0‖ < 1`. -/
lemma schur_strict (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1) (h0 : ‖G 0‖ < 1) :
    ‖deriv (deriv G) 0‖ / 2 * (1 + ‖G 0‖) ≤
      (1 - ‖G 0‖ ^ 2) * (1 + ‖G 0‖) - ‖deriv G 0‖ ^ 2 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨β, hβ⟩ : ∃ β, β = G 0 := ⟨_, rfl⟩
  have hβ1 : ‖β‖ < 1 := by rw [hβ]; exact h0
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ β * G z ≠ 0 := by
    intro z hz h
    have h1 : starRingEnd ℂ β * G z = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_conj, norm_one] at h2
    nlinarith [hb z hz, norm_nonneg (G z), norm_nonneg β]
  have hQd : DifferentiableOn ℂ (fun z => 1 - starRingEnd ℂ β * G z) (ball 0 1) :=
    (hG.const_mul _).const_sub 1
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun z => (G z - β) / (1 - starRingEnd ℂ β * G z) :=
    ⟨_, rfl⟩
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    rw [hH]; exact (hG.sub_const β).div hQd hden
  have hH0 : H 0 = 0 := by
    rw [hH]
    show (G 0 - β) / _ = 0
    rw [← hβ, sub_self, zero_div]
  have hmaps : Set.MapsTo H (ball 0 1) (closedBall (H 0) 1) := by
    intro z hz
    rw [hH0, mem_closedBall, dist_zero_right, hH]
    exact mob_disk β (G z) hβ1 (hb z hz)
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = dslope H 0 := ⟨_, rfl⟩
  have hKd : DifferentiableOn ℂ K (ball 0 1) := by
    rw [hK]; exact (Complex.differentiableOn_dslope hD).2 hHd
  have hKb : ∀ z ∈ ball (0 : ℂ) 1, ‖K z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hHd hmaps hz
    rw [hK]; simpa using this
  have hSP := schwarz_pick0 K hKd hKb
  have hHK : ∀ z, H z = z * K z := by
    intro z
    have := sub_smul_dslope H 0 z
    rw [hH0, sub_zero, sub_zero, smul_eq_mul, ← hK] at this
    exact this.symm
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => K z * (1 - starRingEnd ℂ β * G z) := ⟨_, rfl⟩
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hKd.mul hQd
  have hid : Set.EqOn (fun z => G z - β) (fun z => z * P z) (ball (0 : ℂ) 1) := by
    intro z hz
    have h1 : (G z - β) / (1 - starRingEnd ℂ β * G z) = z * K z := by rw [← hHK z, hH]
    show G z - β = z * P z
    rw [hP, ← mul_assoc, ← h1, div_mul_cancel₀ _ (hden z hz)]
  have d1 := zbase hPd hid
  have d2 := zstep 1 hPd d1
  have eG : deriv (fun z => G z - β) = deriv G := by funext z; exact deriv_sub_const β
  rw [eG] at d1 d2
  have hγ : deriv G 0 = P 0 := by have := d1 m0; simp at this; exact this
  have hG2 : deriv (deriv G) 0 = 2 * deriv P 0 := by
    have := d2 m0; simp at this; rw [this]; ring
  have hP0 : P 0 = K 0 * (1 - starRingEnd ℂ β * β) := by rw [hP, hβ]
  have hP1 : deriv P 0 = deriv K 0 * (1 - starRingEnd ℂ β * β) +
      K 0 * (-(starRingEnd ℂ β * deriv G 0)) := by
    have h1 : HasDerivAt (fun z => K z * (1 - starRingEnd ℂ β * G z))
        (deriv K 0 * (1 - starRingEnd ℂ β * G 0) + K 0 * (-(starRingEnd ℂ β * deriv G 0))) 0 :=
      (dat hKd m0).hasDerivAt.mul (((dat hG m0).hasDerivAt.const_mul _).const_sub 1)
    rw [hP, h1.deriv, ← hβ]
  have hk : 1 - starRingEnd ℂ β * β = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hs : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  rw [hk] at hP0 hP1
  rw [← hβ]
  set s := 1 - ‖β‖ ^ 2 with hs_def
  have hc : ‖deriv G 0‖ = ‖K 0‖ * s := by
    rw [hγ, hP0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hX : ‖deriv (deriv G) 0‖ / 2 ≤ ‖deriv K 0‖ * s + ‖β‖ * (‖K 0‖ * ‖deriv G 0‖) := by
    have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hG2, hP1, norm_mul, n2]
    have := norm_add_le (deriv K 0 * ((s : ℝ) : ℂ)) (K 0 * (-(starRingEnd ℂ β * deriv G 0)))
    rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs] at this
    linarith
  have hK0 := norm_nonneg (K 0)
  have hb0 := norm_nonneg β
  have hK1 := norm_nonneg (deriv K 0)
  rw [hc]
  have e : s = (1 - ‖β‖) * (1 + ‖β‖) := by rw [hs_def]; ring
  have h3 : ‖deriv (deriv G) 0‖ / 2 ≤ s * (1 - ‖K 0‖ ^ 2 * (1 - ‖β‖)) := by
    rw [hc] at hX
    nlinarith [mul_le_mul_of_nonneg_right hSP hs.le]
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 1 + ‖β‖)
  calc _ ≤ s * (1 - ‖K 0‖ ^ 2 * (1 - ‖β‖)) * (1 + ‖β‖) := h4
    _ = _ := by rw [e]; ring

/-- Schur's second inequality: `|G''(0)/2| (1 + |G 0|) ≤ (1 - |G 0|^2)(1 + |G 0|) - |G'(0)|^2`. -/
lemma schur2 (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1) :
    ‖deriv (deriv G) 0‖ / 2 * (1 + ‖G 0‖) ≤
      (1 - ‖G 0‖ ^ 2) * (1 + ‖G 0‖) - ‖deriv G 0‖ ^ 2 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      (fun r : ℝ => r * ‖deriv (deriv G) 0‖ / 2 * (1 + r * ‖G 0‖)) r ≤
      (fun r : ℝ => (1 - (r * ‖G 0‖) ^ 2) * (1 + r * ‖G 0‖) - (r * ‖deriv G 0‖) ^ 2) r := by
    intro r hr0 hr1
    obtain ⟨Gr, hGr⟩ : ∃ Gr : ℂ → ℂ, Gr = fun z => (r : ℂ) * G z := ⟨_, rfl⟩
    have hrn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have h1 : DifferentiableOn ℂ Gr (ball 0 1) := by rw [hGr]; exact hG.const_mul _
    have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖Gr z‖ ≤ 1 := by
      intro z hz
      rw [hGr]
      show ‖(r : ℂ) * G z‖ ≤ 1
      rw [hrn]; nlinarith [hb z hz, norm_nonneg (G z)]
    have h3 : ‖Gr 0‖ < 1 := by
      rw [hGr]
      show ‖(r : ℂ) * G 0‖ < 1
      rw [hrn]; nlinarith [hb 0 m0, norm_nonneg (G 0)]
    have e1 : deriv Gr = fun z => (r : ℂ) * deriv G z := by
      rw [hGr]; exact deriv_const_mul_field' _
    have e2 : deriv (deriv Gr) = fun z => (r : ℂ) * deriv (deriv G) z := by
      rw [e1]; exact deriv_const_mul_field' _
    have e0 : Gr 0 = (r : ℂ) * G 0 := by rw [hGr]
    have := schur_strict Gr h1 h2 h3
    rw [e2, e1, e0] at this
    beta_reduce at this
    rw [hrn, hrn, hrn] at this
    show r * ‖deriv (deriv G) 0‖ / 2 * (1 + r * ‖G 0‖) ≤ _
    linarith
  have := lim_one _ _ (by fun_prop) (by fun_prop) key
  simp only [one_mul] at this
  exact this

/-- Core `n = 3` estimate when `‖g 0‖ < 1`. -/
theorem krzyz_three_strict (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 3 g 0 / 6‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  obtain ⟨a, ha_def⟩ : ∃ a, a = L 0 := ⟨_, rfl⟩
  have hare : a.re = Real.log ‖g 0‖ := by rw [ha_def, hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = a + starRingEnd ℂ a := ⟨_, rfl⟩
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun z => (L z - a) / (L z + starRingEnd ℂ a) :=
    ⟨_, rfl⟩
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    rw [hFdef]
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by
    rw [hFdef]
    show (L 0 - a) / _ = 0
    rw [← ha_def, sub_self, zero_div]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right, hFdef]
    exact mobius_le a (L z) ha (hre z hz)
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = dslope F 0 := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    rw [hGdef]; exact (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    rw [hGdef]; simpa using this
  have hSP := schwarz_pick0 G hGd hGb
  have hSc := schur2 G hGd hGb
  have hFG : ∀ z, F z = z * G z := by
    intro z
    have := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul, ← hGdef] at this
    exact this.symm
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  obtain ⟨M, hM⟩ : ∃ M : ℂ → ℂ, M = fun z => L z - a := ⟨_, rfl⟩
  have hMd : DifferentiableOn ℂ M (ball 0 1) := by rw [hM]; exact hLd.sub_const a
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => G z * (M z + σ) := ⟨_, rfl⟩
  have hNd : DifferentiableOn ℂ (fun z => M z + σ) (ball 0 1) := hMd.add_const σ
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hGd.mul hNd
  have hid : Set.EqOn M (fun z => z * P z) (ball (0 : ℂ) 1) := by
    intro z hz
    have h1 := hFG z
    rw [hFdef] at h1
    have e : L z - a + σ = L z + starRingEnd ℂ a := by rw [hσ]; ring
    show M z = z * P z
    rw [hP, hM]
    show L z - a = z * (G z * (L z - a + σ))
    rw [e, ← mul_assoc, ← h1, div_mul_cancel₀ _ (hden z hz)]
  have d1 := zbase hPd hid
  have d2 := zstep 1 hPd d1
  have d3 := zstep (1 + 1) (hPd.deriv isOpen_ball) d2
  have eM : deriv M = deriv L := by rw [hM]; funext z; exact deriv_sub_const a
  have eN : deriv (fun z => M z + σ) = deriv M := by funext z; exact deriv_add_const σ
  rw [eM] at d1 d2 d3 eN
  have hM0 : M 0 = 0 := by
    rw [hM]
    show L 0 - a = 0
    rw [← ha_def, sub_self]
  -- values at 0
  have l1 : deriv L 0 = P 0 := by have := d1 m0; simp at this; exact this
  have l2 : deriv (deriv L) 0 = 2 * deriv P 0 := by
    have := d2 m0; simp at this; rw [this]; ring
  have l3 : deriv (deriv (deriv L)) 0 = 3 * deriv (deriv P) 0 := by
    have := d3 m0; simp at this; rw [this]; ring
  have p0 : P 0 = G 0 * σ := by rw [hP]; simp [hM0]
  have p1 : deriv P 0 = deriv G 0 * σ + G 0 * deriv L 0 := by
    rw [hP, (dmul hGd hNd m0), eN]
    beta_reduce
    rw [hM0, zero_add]
  have p2 : deriv (deriv P) 0 = deriv (deriv G) 0 * σ + 2 * (deriv G 0 * deriv L 0) +
      G 0 * deriv (deriv L) 0 := by
    rw [hP, dmul2 hGd hNd, eN, hM0, zero_add]
  -- derivatives of g
  have hgexp : Set.EqOn g (fun z => Complex.exp (L z)) (ball (0 : ℂ) 1) := fun z hz => hexp z hz
  have hL1d := hLd.deriv isOpen_ball
  have g1 : Set.EqOn (deriv g) (fun z => g z * deriv L z) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [dcongr hgexp hz, ((dat hLd hz).hasDerivAt.cexp).deriv, ← hexp z hz]
  have g2 : Set.EqOn (deriv (deriv g)) (fun z => deriv g z * deriv L z +
      g z * deriv (deriv L) z) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [dcongr g1 hz, dmul hg hL1d hz]
  have hg1d := hg.deriv isOpen_ball
  have hL2d := hL1d.deriv isOpen_ball
  have g3 : deriv (deriv (deriv g)) 0 = deriv (deriv g) 0 * deriv L 0 +
      deriv g 0 * deriv (deriv L) 0 + (deriv g 0 * deriv (deriv L) 0 +
        g 0 * deriv (deriv (deriv L)) 0) := by
    rw [dcongr g2 m0]
    have h : HasDerivAt (fun z => deriv g z * deriv L z + g z * deriv (deriv L) z)
        (deriv (deriv g) 0 * deriv L 0 + deriv g 0 * deriv (deriv L) 0 +
          (deriv g 0 * deriv (deriv L) 0 + g 0 * deriv (deriv (deriv L)) 0)) 0 :=
      ((dat hg1d m0).hasDerivAt.mul (dat hL1d m0).hasDerivAt).add
        ((dat hg m0).hasDerivAt.mul (dat hL2d m0).hasDerivAt)
    exact h.deriv
  have g1' := g1 m0
  have g2' := g2 m0
  simp only at g1' g2'
  have hσr : σ = ((2 * a.re : ℝ) : ℂ) := by rw [hσ, Complex.add_conj]
  have hE : iteratedDeriv 3 g 0 / 6 = g 0 * ((2 * a.re : ℝ) : ℂ) *
      (deriv (deriv G) 0 / 2 + G 0 * deriv G 0 * ((2 * (1 - (-a.re)) : ℝ) : ℂ) +
        G 0 ^ 3 * ((1 - 2 * (-a.re) + 2 * (-a.re) ^ 2 / 3 : ℝ) : ℂ)) := by
    show iteratedDeriv (1 + 1 + 1) g 0 / 6 = _
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, g3, g2', g1', l3, p2, l2,
      p1, l1, p0, ← hσr]
    have e1 : ((2 * (1 - (-a.re)) : ℝ) : ℂ) = 2 + σ := by rw [hσr]; push_cast; ring
    have e2 : ((1 - 2 * (-a.re) + 2 * (-a.re) ^ 2 / 3 : ℝ) : ℂ) = 1 + σ + σ ^ 2 / 6 := by
      rw [hσr]; push_cast; ring
    rw [e1, e2]; ring
  have ht0 : 0 < -a.re := by linarith
  set t := -a.re with ht
  have hnorm : ‖iteratedDeriv 3 g 0 / 6‖ ≤ ‖g 0‖ * (2 * t) *
      ((‖deriv (deriv G) 0‖ / 2) + ‖G 0‖ * ‖deriv G 0‖ * (2 * |1 - t|) +
        ‖G 0‖ ^ 3 * |1 - 2 * t + 2 * t ^ 2 / 3|) := by
    rw [hE, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith : 2 * a.re < 0)]
    have hn : -(2 * a.re) = 2 * t := by rw [ht]; ring
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_div]; norm_num
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hg0e : ‖g 0‖ = Real.exp (-t) := by rw [ht, neg_neg, hare, Real.exp_log hpos]
  have hb0 := norm_nonneg (G 0)
  have hb1 : ‖G 0‖ ≤ 1 := hGb 0 m0
  have hδ : ‖deriv (deriv G) 0‖ / 2 ≤ (1 - ‖G 0‖ ^ 2) - ‖deriv G 0‖ ^ 2 / (1 + ‖G 0‖) := by
    have h1 : (0 : ℝ) < 1 + ‖G 0‖ := by linarith
    have key : (‖deriv (deriv G) 0‖ / 2) * (1 + ‖G 0‖) ≤
        ((1 - ‖G 0‖ ^ 2) - ‖deriv G 0‖ ^ 2 / (1 + ‖G 0‖)) * (1 + ‖G 0‖) := by
      rw [sub_mul, div_mul_cancel₀ _ h1.ne']; linarith [hSc]
    exact le_of_mul_le_mul_right key h1
  have hbd := real3 t (‖G 0‖) (‖deriv G 0‖) ht0 hb0 hb1 (norm_nonneg _) hSP
  rw [hg0e] at hnorm
  refine hnorm.trans (le_trans ?_ hbd)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [hδ]



/-- The case `n = 3` of the Krzyz conjecture: `|f'''(0)/6| ≤ 2/e`. -/
theorem krzyz_n3 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 3 f 0 / 6‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 → r * ‖iteratedDeriv 3 f 0 / 6‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    obtain ⟨g, hg_def⟩ : ∃ g : ℂ → ℂ, g = fun z => (r : ℂ) * f z := ⟨_, rfl⟩
    have hgd : DifferentiableOn ℂ g (ball 0 1) := by rw [hg_def]; exact hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      rw [hg_def]
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      rw [hg_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 3 g 0 = (r : ℂ) * iteratedDeriv 3 f 0 := by
      show iteratedDeriv (1 + 1 + 1) g 0 = (r : ℂ) * iteratedDeriv (1 + 1 + 1) f 0
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
        iteratedDeriv_succ, iteratedDeriv_one, hg_def, deriv_const_mul_field',
        deriv_const_mul_field', deriv_const_mul_field']
    have h := krzyz_three_strict g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0] at h
    exact h
  by_contra hcon
  push Not at hcon
  set c := 2 / Real.exp 1 with hc
  have hc0 : 0 < c := by positivity
  set d := ‖iteratedDeriv 3 f 0 / 6‖
  have hd : 0 < d := lt_trans hc0 hcon
  have h := key ((c + d) / (2 * d)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)
  have : (c + d) / (2 * d) * d = (c + d) / 2 := by field_simp
  rw [this] at h
  linarith

/-- In the form of `H1` at `n = 3`. -/
theorem krzyz_H1_three (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 3 f 0 / (Nat.factorial 3 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have h3 : (Nat.factorial 3 : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [h3]; exact krzyz_n3 f hf hb

/-- The case `n = 4` (Tan Delin 1983). -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
    ‖iteratedDeriv 4 f 0 / (Nat.factorial 4 : ℂ)‖ ≤ 2 / Real.exp 1

/-- The case `n = 5` (Samaris 2003). -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
    ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1

theorem main : H1 → H2 → OMA.R_mo_297054_R1.H1 := by
  intro h4 h5 f hf hb n hn2 hn5
  interval_cases n
  · exact krzyz_H1_two f hf hb
  · exact krzyz_H1_three f hf hb
  · exact h4 f hf hb
  · exact h5 f hf hb

end OMA.R_mo_297054_R1_H1_R1


namespace OMACombCase1


/-!
# Krzyz conjecture, case n = 4 (Tan 1983 / Brown 1987)

Proves `OMA.R_mo_297054_R1_H1_R1.H1`: for every holomorphic nonvanishing function `f` on the
open unit disk with `|f(z)| <= 1`, its fourth Taylor coefficient satisfies `|f^(4)(0)/4!| <= 2/e`.

Architecture (pure-moduli 0-angle denominator-free Schur reduction):
1. Scale `f` by `r in (0, 1)` to reduce to `|g(0)| < 1`, write `g = exp L` (`holo_log`),
   `a = L(0)`, `t = -Re a > 0`, `F = (L - a)/(L + conj a) = z G(z)` with `|G(z)| <= 1`.
2. Differentiate `L - a = z G (L - a - 2t)` and `g' = g L'` four times at `0` to express
   `g^(4)(0)/24` as `-2 t g(0)` times an exact polynomial in `G(0), G'(0), G''(0)/2, G'''(0)/6`.
3. Scale `G` by `rho in (0, 1)`, apply the 3-step Schur algorithm (`schur_step_strict`) to express
   the bracket in terms of Schur parameters `(u0, u1, u2, u3)` in the unit disk, take the
   pure-moduli (0-angle) triangle inequality to obtain `Phi4(t, r0, r1, r2)`, and pass to
   `rho -> 1^-` via `lim_one`.
4. Prove `2 t exp(-t) Phi4(t, r0, r1, r2) <= 2/e` globally for `t > 0`, `(r0, r1, r2) in [0, 1]^3`:
   - eliminate `r2` via exact denominator-free Case A / Case B quadratic bounds;
   - middle band `t in [3/4, 5/4]`: `Phi4 <= 1` uniformly, so `t Phi4 <= t <= exp(t - 1)`;
   - tail `t >= 15/2`: elementary polynomial majorant bounded by degree-4 Taylor of `exp(t - 15/2)`;
   - outer bands `(0, 3/4] U [5/4, 15/2]`: affine interpolation in `(u, Q, R)` (`piece_affine`)
     between 13 certified rational knots, each proved by exact integer 2D Bernstein certificates.
-/

-- Credit: @carterleffen

namespace Krzyz4

open Metric Complex
open OMA.R_mo_297054_R1 (holo_log mobius_le)
open OMA.R_mo_297054_R1_H1_R1 (dat dcongr zbase zstep dmul dmul2 lim_one)

-- ### Part 1: Bernstein polynomial certification helpers and r2-elimination

private lemma bern1_2 (t a b p : ℝ) (h0 : a ≤ t) (h1 : t ≤ b)
    (M : ℝ) (hM : 0 < M) (c0 c1 c2 : ℕ)
    (heq : M * p = (b - t) ^ 2 * (c0 : ℝ) + (b - t) * (t - a) * (c1 : ℝ) +
      (t - a) ^ 2 * (c2 : ℝ)) : 0 ≤ p := by
  have ha : 0 ≤ t - a := sub_nonneg.2 h0
  have hb : 0 ≤ b - t := sub_nonneg.2 h1
  have hrhs : 0 ≤ M * p := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hM

private lemma bern1_3 (t a b p : ℝ) (h0 : a ≤ t) (h1 : t ≤ b)
    (M : ℝ) (hM : 0 < M) (c0 c1 c2 c3 : ℕ)
    (heq : M * p = (b - t) ^ 3 * (c0 : ℝ) + (b - t) ^ 2 * (t - a) * (c1 : ℝ) +
      (b - t) * (t - a) ^ 2 * (c2 : ℝ) + (t - a) ^ 3 * (c3 : ℝ)) : 0 ≤ p := by
  have ha : 0 ≤ t - a := sub_nonneg.2 h0
  have hb : 0 ≤ b - t := sub_nonneg.2 h1
  have hrhs : 0 ≤ M * p := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hM

private lemma bern1_4 (t a b p : ℝ) (h0 : a ≤ t) (h1 : t ≤ b)
    (M : ℝ) (hM : 0 < M) (c0 c1 c2 c3 c4 : ℕ)
    (heq : M * p = (b - t) ^ 4 * (c0 : ℝ) + (b - t) ^ 3 * (t - a) * (c1 : ℝ) +
      (b - t) ^ 2 * (t - a) ^ 2 * (c2 : ℝ) + (b - t) * (t - a) ^ 3 * (c3 : ℝ) +
      (t - a) ^ 4 * (c4 : ℝ)) : 0 ≤ p := by
  have ha : 0 ≤ t - a := sub_nonneg.2 h0
  have hb : 0 ≤ b - t := sub_nonneg.2 h1
  have hrhs : 0 ≤ M * p := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hM

private lemma bern23 (x y a b c d p : ℝ)
    (hx0 : a ≤ x) (hx1 : x ≤ b) (hy0 : c ≤ y) (hy1 : y ≤ d)
    (M : ℝ) (hM : 0 < M)
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 : ℕ)
    (heq : M * p =
      (b - x) ^ 2 * ((d - y) ^ 3 * (c00 : ℝ) + (d - y) ^ 2 * (y - c) * (c01 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c02 : ℝ) + (y - c) ^ 3 * (c03 : ℝ)) +
      (b - x) * (x - a) * ((d - y) ^ 3 * (c10 : ℝ) + (d - y) ^ 2 * (y - c) * (c11 : ℝ) +
                           (d - y) * (y - c) ^ 2 * (c12 : ℝ) + (y - c) ^ 3 * (c13 : ℝ)) +
      (x - a) ^ 2 * ((d - y) ^ 3 * (c20 : ℝ) + (d - y) ^ 2 * (y - c) * (c21 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c22 : ℝ) + (y - c) ^ 3 * (c23 : ℝ))) :
    0 ≤ p := by
  have h1 : 0 ≤ x - a := sub_nonneg.2 hx0
  have h2 : 0 ≤ b - x := sub_nonneg.2 hx1
  have h3 : 0 ≤ y - c := sub_nonneg.2 hy0
  have h4 : 0 ≤ d - y := sub_nonneg.2 hy1
  have hrhs : 0 ≤ M * p := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hM

private lemma bern43 (x y a b c d p : ℝ)
    (hx0 : a ≤ x) (hx1 : x ≤ b) (hy0 : c ≤ y) (hy1 : y ≤ d)
    (M : ℝ) (hM : 0 < M)
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 c40 c41 c42 c43 : ℕ)
    (heq : M * p =
      (b - x) ^ 4 * ((d - y) ^ 3 * (c00 : ℝ) + (d - y) ^ 2 * (y - c) * (c01 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c02 : ℝ) + (y - c) ^ 3 * (c03 : ℝ)) +
      (b - x) ^ 3 * (x - a) * ((d - y) ^ 3 * (c10 : ℝ) + (d - y) ^ 2 * (y - c) * (c11 : ℝ) +
                               (d - y) * (y - c) ^ 2 * (c12 : ℝ) + (y - c) ^ 3 * (c13 : ℝ)) +
      (b - x) ^ 2 * (x - a) ^ 2 * ((d - y) ^ 3 * (c20 : ℝ) + (d - y) ^ 2 * (y - c) * (c21 : ℝ) +
                                   (d - y) * (y - c) ^ 2 * (c22 : ℝ) + (y - c) ^ 3 * (c23 : ℝ)) +
      (b - x) * (x - a) ^ 3 * ((d - y) ^ 3 * (c30 : ℝ) + (d - y) ^ 2 * (y - c) * (c31 : ℝ) +
                               (d - y) * (y - c) ^ 2 * (c32 : ℝ) + (y - c) ^ 3 * (c33 : ℝ)) +
      (x - a) ^ 4 * ((d - y) ^ 3 * (c40 : ℝ) + (d - y) ^ 2 * (y - c) * (c41 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c42 : ℝ) + (y - c) ^ 3 * (c43 : ℝ))) :
    0 ≤ p := by
  have h1 : 0 ≤ x - a := sub_nonneg.2 hx0
  have h2 : 0 ≤ b - x := sub_nonneg.2 hx1
  have h3 : 0 ≤ y - c := sub_nonneg.2 hy0
  have h4 : 0 ≤ d - y := sub_nonneg.2 hy1
  have hrhs : 0 ≤ M * p := by rw [heq]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hM

/-- Pure-moduli 0-angle Schur bracket for `n = 4`. -/
private def Phi4 (u Q R r0 r1 r2 : ℝ) : ℝ :=
  (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (u + r1)) * r2) +
    (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3 + u * |1 - 3 * r0 ^ 2| * r1 ^ 2 + Q * r0 ^ 2 * r1) +
    R * r0 ^ 4

/-- Case B polynomial in `(x, y) = (r0^2, r1)` with Lagrange multiplier `th >= 0`. -/
private def PB_poly (U Q R sgn th x y : ℝ) : ℝ :=
  (1 - x) * (1 - y ^ 2 + (1 + y) * x * (U + y) ^ 2) +
    (1 - x) * (x * y ^ 3 + U * (sgn * (1 - 3 * x)) * y ^ 2 + Q * x * y) + R * x ^ 2 +
    th * (1 - x) * (1 + y) * ((1 - y) ^ 2 - x * (U + y) ^ 2)

/-- Case A polynomial in `(r0, y) = (r0, r1)` with Lagrange multiplier `lam >= 0`. -/
private def PA_poly (U Q R sgn lam r0 y : ℝ) : ℝ :=
  (1 - r0 ^ 2) * (1 - y ^ 2) * (y + 2 * (r0 * (U + y))) +
    (1 - r0 ^ 2) * (r0 ^ 2 * y ^ 3 + U * (sgn * (1 - 3 * r0 ^ 2)) * y ^ 2 + Q * r0 ^ 2 * y) +
    R * r0 ^ 4 + lam * (r0 * (U + y) - (1 - y))

private lemma pb_prune (U x y a c : ℝ) (hU : 0 ≤ U) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx0 : a ≤ x) (hy0 : c ≤ y) (hy1 : y ≤ 1)
    (hB : x * (U + y) ^ 2 ≤ (1 - y) ^ 2)
    (hcontra : (1 - c) ^ 2 < a * (U + c) ^ 2) : False := by
  have h1 : (U + c) ^ 2 ≤ (U + y) ^ 2 := by nlinarith
  have h2 : (1 - y) ^ 2 ≤ (1 - c) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_right hx0 (sq_nonneg (U + y))]

private lemma pa_prune (U r0 y b d : ℝ) (hU : 0 ≤ U) (hr0 : 0 ≤ r0) (hy0 : 0 ≤ y)
    (hr1 : r0 ≤ b) (hy1 : y ≤ d)
    (hA : 1 - y ≤ r0 * (U + y))
    (hcontra : b * (U + d) < 1 - d) : False := by
  nlinarith [mul_le_mul_of_nonneg_left (show U + y ≤ U + d by linarith) hr0,
             mul_le_mul_of_nonneg_right hr1 (show 0 ≤ U + d by linarith)]

private lemma pb_box (U Q R W sgn th x y a b c d : ℝ)
    (hx0 : a ≤ x) (hx1 : x ≤ b) (hy0 : c ≤ y) (hy1 : y ≤ d)
    (hx_le : x ≤ 1) (hy_ge : 0 ≤ y) (hth : 0 ≤ th)
    (hB : x * (U + y) ^ 2 ≤ (1 - y) ^ 2)
    (M : ℝ) (hM : 0 < M)
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 : ℕ)
    (heq : M * (W - PB_poly U Q R sgn th x y) =
      (b - x) ^ 2 * ((d - y) ^ 3 * (c00 : ℝ) + (d - y) ^ 2 * (y - c) * (c01 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c02 : ℝ) + (y - c) ^ 3 * (c03 : ℝ)) +
      (b - x) * (x - a) * ((d - y) ^ 3 * (c10 : ℝ) + (d - y) ^ 2 * (y - c) * (c11 : ℝ) +
                           (d - y) * (y - c) ^ 2 * (c12 : ℝ) + (y - c) ^ 3 * (c13 : ℝ)) +
      (x - a) ^ 2 * ((d - y) ^ 3 * (c20 : ℝ) + (d - y) ^ 2 * (y - c) * (c21 : ℝ) +
                     (d - y) * (y - c) ^ 2 * (c22 : ℝ) + (y - c) ^ 3 * (c23 : ℝ))) :
    PB_poly U Q R sgn 0 x y ≤ W := by
  have hnonneg := bern23 x y a b c d (W - PB_poly U Q R sgn th x y) hx0 hx1 hy0 hy1 M hM
    c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 heq
  have hdiff : 0 ≤ th * (1 - x) * (1 + y) * ((1 - y) ^ 2 - x * (U + y) ^ 2) := by
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 0 ≤ 1 + y := by linarith
    have h3 : 0 ≤ (1 - y) ^ 2 - x * (U + y) ^ 2 := by linarith
    positivity
  have hrel : PB_poly U Q R sgn th x y = PB_poly U Q R sgn 0 x y +
      th * (1 - x) * (1 + y) * ((1 - y) ^ 2 - x * (U + y) ^ 2) := by
    simp only [PB_poly]; ring
  linarith

private lemma pa_box (U Q R W sgn lam r0 y a b c d : ℝ)
    (hr0 : a ≤ r0) (hr1 : r0 ≤ b) (hy0 : c ≤ y) (hy1 : y ≤ d)
    (hlam : 0 ≤ lam) (hA : 1 - y ≤ r0 * (U + y))
    (M : ℝ) (hM : 0 < M)
    (c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 c40 c41 c42 c43 : ℕ)
    (heq : M * (W - PA_poly U Q R sgn lam r0 y) =
      (b - r0) ^ 4 * ((d - y) ^ 3 * (c00 : ℝ) + (d - y) ^ 2 * (y - c) * (c01 : ℝ) +
                      (d - y) * (y - c) ^ 2 * (c02 : ℝ) + (y - c) ^ 3 * (c03 : ℝ)) +
      (b - r0) ^ 3 * (r0 - a) * ((d - y) ^ 3 * (c10 : ℝ) + (d - y) ^ 2 * (y - c) * (c11 : ℝ) +
                                 (d - y) * (y - c) ^ 2 * (c12 : ℝ) + (y - c) ^ 3 * (c13 : ℝ)) +
      (b - r0) ^ 2 * (r0 - a) ^ 2 * ((d - y) ^ 3 * (c20 : ℝ) + (d - y) ^ 2 * (y - c) * (c21 : ℝ) +
                                     (d - y) * (y - c) ^ 2 * (c22 : ℝ) + (y - c) ^ 3 * (c23 : ℝ)) +
      (b - r0) * (r0 - a) ^ 3 * ((d - y) ^ 3 * (c30 : ℝ) + (d - y) ^ 2 * (y - c) * (c31 : ℝ) +
                                 (d - y) * (y - c) ^ 2 * (c32 : ℝ) + (y - c) ^ 3 * (c33 : ℝ)) +
      (r0 - a) ^ 4 * ((d - y) ^ 3 * (c40 : ℝ) + (d - y) ^ 2 * (y - c) * (c41 : ℝ) +
                      (d - y) * (y - c) ^ 2 * (c42 : ℝ) + (y - c) ^ 3 * (c43 : ℝ))) :
    PA_poly U Q R sgn 0 r0 y ≤ W := by
  have hnonneg := bern43 r0 y a b c d (W - PA_poly U Q R sgn lam r0 y) hr0 hr1 hy0 hy1 M hM
    c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33 c40 c41 c42 c43 heq
  have hdiff : 0 ≤ lam * (r0 * (U + y) - (1 - y)) := by
    have h1 : 0 ≤ r0 * (U + y) - (1 - y) := by linarith
    positivity
  have hrel : PA_poly U Q R sgn lam r0 y = PA_poly U Q R sgn 0 r0 y +
      lam * (r0 * (U + y) - (1 - y)) := by
    simp only [PA_poly]; ring
  linarith

private lemma elim_r2_B (U Q R r0 r1 r2 : ℝ)
    (hr0b : r0 ≤ 1) (hr0a : 0 ≤ r0) (hr1a : 0 ≤ r1) :
    Phi4 U Q R r0 r1 r2 ≤
      (1 - r0 ^ 2) * (1 - r1 ^ 2 + (1 + r1) * r0 ^ 2 * (U + r1) ^ 2) +
      (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3 + U * |1 - 3 * r0 ^ 2| * r1 ^ 2 + Q * r0 ^ 2 * r1) +
      R * r0 ^ 4 := by
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have h1r : 0 ≤ 1 + r1 := by linarith
  have hsq : 0 ≤ (1 + r1) * ((1 - r1) * r2 - r0 * (U + r1)) ^ 2 := by positivity
  have hid : (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (U + r1)) * r2) +
      (1 + r1) * ((1 - r1) * r2 - r0 * (U + r1)) ^ 2 =
      1 - r1 ^ 2 + (1 + r1) * r0 ^ 2 * (U + r1) ^ 2 := by ring
  have hle : (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (U + r1)) * r2) ≤
      1 - r1 ^ 2 + (1 + r1) * r0 ^ 2 * (U + r1) ^ 2 := by linarith
  simp only [Phi4]
  nlinarith [mul_le_mul_of_nonneg_left hle hs0]

private lemma elim_r2_A (U Q R r0 r1 r2 : ℝ)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1)
    (hr2b : r2 ≤ 1) (hA : 1 - r1 ≤ r0 * (U + r1)) :
    Phi4 U Q R r0 r1 r2 ≤
      (1 - r0 ^ 2) * (1 - r1 ^ 2) * (r1 + 2 * (r0 * (U + r1))) +
      (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3 + U * |1 - 3 * r0 ^ 2| * r1 ^ 2 + Q * r0 ^ 2 * r1) +
      R * r0 ^ 4 := by
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have hs1 : 0 ≤ 1 - r1 ^ 2 := by nlinarith
  have hdiff : (r1 + 2 * (r0 * (U + r1))) -
      (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (U + r1)) * r2) =
      (1 - r2) * (2 * (r0 * (U + r1)) - (1 - r1) * (1 + r2)) := by ring
  have hnn : 0 ≤ (1 - r2) * (2 * (r0 * (U + r1)) - (1 - r1) * (1 + r2)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hle : 1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (U + r1)) * r2 ≤ r1 + 2 * (r0 * (U + r1)) := by
    linarith
  simp only [Phi4]
  nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hs0 hs1)]

private lemma knot_of_four (U Q R W : ℝ) (hU : 0 ≤ U)
    (hBlo : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 / 3 → 0 ≤ y → y ≤ 1 →
      x * (U + y) ^ 2 ≤ (1 - y) ^ 2 → PB_poly U Q R 1 0 x y ≤ W)
    (hBhi : ∀ x y : ℝ, 1 / 3 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      x * (U + y) ^ 2 ≤ (1 - y) ^ 2 → PB_poly U Q R (-1) 0 x y ≤ W)
    (hAlo : ∀ r0 y : ℝ, 0 ≤ r0 → r0 ≤ 7 / 12 → 0 ≤ y → y ≤ 1 →
      1 - y ≤ r0 * (U + y) → PA_poly U Q R 1 0 r0 y ≤ W)
    (hAhi : ∀ r0 y : ℝ, 4 / 7 ≤ r0 → r0 ≤ 1 → 0 ≤ y → y ≤ 1 →
      1 - y ≤ r0 * (U + y) → PA_poly U Q R (-1) 0 r0 y ≤ W)
    (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (_hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 U Q R r0 r1 r2 ≤ W := by
  have hx0 : 0 ≤ r0 ^ 2 := sq_nonneg r0
  have hx1 : r0 ^ 2 ≤ 1 := by nlinarith
  rcases le_total (r0 * (U + r1)) (1 - r1) with hB | hA
  · have hBsq : r0 ^ 2 * (U + r1) ^ 2 ≤ (1 - r1) ^ 2 := by
      have hnn : 0 ≤ r0 * (U + r1) := mul_nonneg hr0a (by linarith)
      nlinarith
    have hbase := elim_r2_B U Q R r0 r1 r2 hr0b hr0a hr1a
    rcases le_total (r0 ^ 2) (1 / 3) with hlo | hhi
    · have habs : |1 - 3 * r0 ^ 2| = 1 * (1 - 3 * r0 ^ 2) := by
        rw [abs_of_nonneg (by linarith)]; ring
      have hstep := hBlo (r0 ^ 2) r1 hx0 hlo hr1a hr1b hBsq
      simp only [PB_poly] at hstep
      rw [habs] at hbase
      linarith
    · have habs : |1 - 3 * r0 ^ 2| = (-1) * (1 - 3 * r0 ^ 2) := by
        rw [abs_of_nonpos (by linarith)]; ring
      have hstep := hBhi (r0 ^ 2) r1 hhi hx1 hr1a hr1b hBsq
      simp only [PB_poly] at hstep
      rw [habs] at hbase
      linarith
  · have hbase := elim_r2_A U Q R r0 r1 r2 hr0a hr0b hr1a hr1b hr2b hA
    rcases le_total (r0 ^ 2) (1 / 3) with hlo | hhi
    · have habs : |1 - 3 * r0 ^ 2| = 1 * (1 - 3 * r0 ^ 2) := by
        rw [abs_of_nonneg (by linarith)]; ring
      have hr0_ub : r0 ≤ 7 / 12 := by nlinarith
      have hstep := hAlo r0 r1 hr0a hr0_ub hr1a hr1b hA
      simp only [PA_poly] at hstep
      rw [habs] at hbase
      linarith
    · have habs : |1 - 3 * r0 ^ 2| = (-1) * (1 - 3 * r0 ^ 2) := by
        rw [abs_of_nonpos (by linarith)]; ring
      have hr0_lb : 4 / 7 ≤ r0 := by nlinarith
      have hstep := hAhi r0 r1 hr0_lb hr0b hr1a hr1b hA
      simp only [PA_poly] at hstep
      rw [habs] at hbase
      linarith

private lemma exp_lb_neg (t0 E0 : ℝ) (ht0 : 0 ≤ t0)
    (hnum : E0 ≤ (∑ i ∈ Finset.range 8, t0 ^ i / (i.factorial : ℝ)) * (36787944116 / 10 ^ 11)) :
    E0 ≤ Real.exp (t0 - 1) := by
  have h1 : ∑ i ∈ Finset.range 8, t0 ^ i / (i.factorial : ℝ) ≤ Real.exp t0 :=
    Real.sum_le_exp_of_nonneg ht0 8
  have h2 : (36787944116 / 10 ^ 11 : ℝ) ≤ Real.exp (-1) := by
    have := Real.exp_neg_one_gt_d9
    linarith
  have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range 8, t0 ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  rw [show t0 - 1 = t0 + (-1) by ring, Real.exp_add]
  exact hnum.trans (mul_le_mul h1 h2 (by norm_num) (Real.exp_pos t0).le)

private lemma exp_lb_pos (m : ℕ) (r x E0 : ℝ) (hr : 0 ≤ r) (hx : x = (m : ℝ) + r)
    (hnum : E0 ≤ (27182818283 / 10 ^ 10 : ℝ) ^ m *
      (∑ i ∈ Finset.range 8, r ^ i / (i.factorial : ℝ))) :
    E0 ≤ Real.exp x := by
  rw [hx]
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h1p : (27182818283 / 10 ^ 10 : ℝ) ^ m ≤ Real.exp 1 ^ m :=
    pow_le_pow_left₀ (by norm_num) h1 m
  have h2 : ∑ i ∈ Finset.range 8, r ^ i / (i.factorial : ℝ) ≤ Real.exp r :=
    Real.sum_le_exp_of_nonneg hr 8
  have h3 : (0 : ℝ) ≤ ∑ i ∈ Finset.range 8, r ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  rw [Real.exp_add, show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact hnum.trans (mul_le_mul h1p h2 h3 (by positivity))

private lemma piece_affine (t0 t1 Ua Qa Ra Wa Ub Qb Rb Wb E0 : ℝ)
    (ht0 : 0 ≤ t0) (ht01 : t0 < t1) (_hE0 : 0 ≤ E0)
    (hE : E0 ≤ Real.exp (t0 - 1))
    (hU : ∀ t : ℝ, t0 ≤ t → t ≤ t1 → (t1 - t0) * |1 - t| ≤ (t1 - t) * Ua + (t - t0) * Ub)
    (hQ : ∀ t : ℝ, t0 ≤ t → t ≤ t1 →
      (t1 - t0) * |3 - 6 * t + 2 * t ^ 2| ≤ (t1 - t) * Qa + (t - t0) * Qb)
    (hR : ∀ t : ℝ, t0 ≤ t → t ≤ t1 →
      (t1 - t0) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| ≤ (t1 - t) * Ra + (t - t0) * Rb)
    (hWa : ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
      Phi4 Ua Qa Ra r0 r1 r2 ≤ Wa)
    (hWb : ∀ r0 r1 r2 : ℝ, 0 ≤ r0 → r0 ≤ 1 → 0 ≤ r1 → r1 ≤ 1 → 0 ≤ r2 → r2 ≤ 1 →
      Phi4 Ub Qb Rb r0 r1 r2 ≤ Wb)
    (hpoly : ∀ t : ℝ, t0 ≤ t → t ≤ t1 →
      t * ((t1 - t) * Wa + (t - t0) * Wb) ≤
        (t1 - t0) * E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 + (t - t0) ^ 4 / 24))
    (t r0 r1 r2 : ℝ) (h0 : t0 ≤ t) (h1 : t ≤ t1)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1)
    (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have hs1 : 0 ≤ 1 - r1 ^ 2 := by nlinarith
  have hdt : 0 < t1 - t0 := sub_pos.2 ht01
  have hu := hU t h0 h1
  have hq := hQ t h0 h1
  have hr := hR t h0 h1
  have hwa := hWa r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  have hwb := hWb r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  set C0 := (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * r0 * r1 * r2) +
      (1 - r0 ^ 2) * r0 ^ 2 * r1 ^ 3
  set Cu := 2 * (1 - r0 ^ 2) * (1 - r1 ^ 2) * r0 * r2 +
      (1 - r0 ^ 2) * |1 - 3 * r0 ^ 2| * r1 ^ 2
  set CQ := (1 - r0 ^ 2) * r0 ^ 2 * r1
  set CR := r0 ^ 4
  have hCu : 0 ≤ Cu := by positivity
  have hCQ : 0 ≤ CQ := by positivity
  have hCR : 0 ≤ CR := by positivity
  have haff : (t1 - t0) * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤
      (t1 - t) * Phi4 Ua Qa Ra r0 r1 r2 + (t - t0) * Phi4 Ub Qb Rb r0 r1 r2 := by
    have hsplit : ∀ u Q R : ℝ, Phi4 u Q R r0 r1 r2 = C0 + Cu * u + CQ * Q + CR * R := by
      intro u Q R; simp only [Phi4, C0, Cu, CQ, CR]; ring
    rw [hsplit, hsplit Ua, hsplit Ub]
    have h1u := mul_le_mul_of_nonneg_left hu hCu
    have h1q := mul_le_mul_of_nonneg_left hq hCQ
    have h1r := mul_le_mul_of_nonneg_left hr hCR
    have hid : (t1 - t0) * (C0 + Cu * |1 - t| + CQ * |3 - 6 * t + 2 * t ^ 2| +
          CR * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) -
        ((t1 - t) * (C0 + Cu * Ua + CQ * Qa + CR * Ra) +
          (t - t0) * (C0 + Cu * Ub + CQ * Qb + CR * Rb)) =
        Cu * ((t1 - t0) * |1 - t| - ((t1 - t) * Ua + (t - t0) * Ub)) +
        CQ * ((t1 - t0) * |3 - 6 * t + 2 * t ^ 2| - ((t1 - t) * Qa + (t - t0) * Qb)) +
        CR * ((t1 - t0) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| -
          ((t1 - t) * Ra + (t - t0) * Rb)) := by ring
    linarith
  have hW : (t1 - t0) * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ (t1 - t) * Wa + (t - t0) * Wb := by
    have h1 := mul_le_mul_of_nonneg_left hwa (sub_nonneg.2 h1)
    have h2 := mul_le_mul_of_nonneg_left hwb (sub_nonneg.2 h0)
    linarith
  have ht : 0 ≤ t := by linarith
  have hstep1 : (t1 - t0) * (t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2) ≤
      (t1 - t0) * (E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 +
        (t - t0) ^ 4 / 24)) := by
    have hp := hpoly t h0 h1
    have hmt := mul_le_mul_of_nonneg_left hW ht
    have hassoc : (t1 - t0) * (t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
        (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2) =
        t * ((t1 - t0) * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
        (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2) := by ring
    have hassoc2 : (t1 - t0) * (E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 +
        (t - t0) ^ 4 / 24)) =
        (t1 - t0) * E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 +
        (t - t0) ^ 4 / 24) := by ring
    linarith
  have hstep2 : t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤
      E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 + (t - t0) ^ 4 / 24) :=
    le_of_mul_le_mul_left hstep1 hdt
  have hexp_dt : 1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 + (t - t0) ^ 4 / 24 ≤
      Real.exp (t - t0) := by
    have hsum := Real.sum_le_exp_of_nonneg (sub_nonneg.2 h0) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    push_cast at hsum
    linarith
  have hexp : E0 * (1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 + (t - t0) ^ 4 / 24) ≤
      Real.exp (t - 1) := by
    rw [show t - 1 = (t0 - 1) + (t - t0) by ring, Real.exp_add]
    have hnn : 0 ≤ 1 + (t - t0) + (t - t0) ^ 2 / 2 + (t - t0) ^ 3 / 6 + (t - t0) ^ 4 / 24 := by
      have : 0 ≤ t - t0 := sub_nonneg.2 h0
      positivity
    exact mul_le_mul hE hexp_dt hnn (Real.exp_pos _).le
  exact hstep2.trans hexp

-- ### Part 2: Certified knot bounds and 11 outer intervals

private lemma knot_mid (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (1 / 4) (11 / 8) (1 / 3) r0 r1 r2 ≤ 1 := by
  refine knot_of_four (1 / 4) (11 / 8) (1 / 3) 1 (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (3 / 5) with hyL0 | hyR0
    · exact pb_box (1 / 4) (11 / 8) (1 / 3) 1 1 0 x y 0 (1 / 3) 0 (3 / 5) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 1296 (by norm_num) 0 0 14580 14580 16875 29700 28215 7614 15250 31800 24330 2596 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box (1 / 4) (11 / 8) (1 / 3) 1 1 1 x y 0 (1 / 3) (3 / 5) 1 hx0 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 192 (by norm_num) 378 22950 44550 20250 2691 38835 67725 28125 3626 21690 31350 11750 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 0 x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 24 (by norm_num) 122 273 216 41 462 1107 756 39 288 864 864 288 (by simp only [PB_poly]; push_cast; ring)
    · rcases le_total x (2 / 3) with hxL1 | hxR1
      · exact pb_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 1 x y (1 / 3) (2 / 3) (1 / 2) 1 hx0 hxL1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 6 (by norm_num) 14 264 486 188 101 498 639 158 119 399 414 104 (by simp only [PB_poly]; push_cast; ring)
      · exact False.elim (pb_prune (1 / 4) x y (2 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hxR1 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact False.elim (pa_prune (1 / 4) r0 y (7 / 12) (1 / 2) (by norm_num) hr_ge hy_ge hr1 hyL0 hA (by norm_num))
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 1 0 r0 y 0 (7 / 12) (1 / 2) (3 / 4) hr0 hr1 hyR0 hyL1 (by norm_num) hA 7203 (by norm_num) 2239488 6220800 6034176 2115072 6345216 17044992 16806528 6428160 5344704 12751776 12690432 5832000 1500768 1918944 1592280 1531296 396248 553194 416109 334118 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 1 0 r0 y 0 (7 / 12) (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 7203 (by norm_num) 2115072 6656256 7464960 2985984 6428160 21762432 26956800 11943936 5832000 22301568 31974048 16053120 1531296 7595496 13925376 8218368 334118 1588599 2898174 1718648 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 486 (by norm_num) 88976 166344 71403 11657 343112 640752 267666 31262 499800 997983 507150 77763 323792 755286 539196 132398 76832 230496 230496 76832 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · rcases le_total r0 (11 / 14) with hrL2 | hrR2
        · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 0 r0 y (4 / 7) (11 / 14) (1 / 2) (3 / 4) hr0 hrL2 hyR0 hyL1 (by norm_num) hA 243 (by norm_num) 746048 1072320 842640 657344 2492480 2363712 715920 1371584 3863856 3478824 28656 1130160 3426704 4851744 2102748 1094192 1319648 2706594 2003019 702248 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 0 r0 y (11 / 14) 1 (1 / 2) (3 / 4) hrR2 hr1 hyR0 hyL1 (by norm_num) hA 243 (by norm_num) 1319648 2706594 2003019 702248 7130480 16801008 13921404 4523792 14975184 39326616 35484624 11418960 14071232 39941664 38262336 12490688 4917248 14751744 14751744 4917248 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (1 / 4) (11 / 8) (1 / 3) 1 (-1) 0 r0 y (4 / 7) 1 (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 243 (by norm_num) 41084 193839 349368 205424 7112 163842 597408 471296 14700 33516 343098 358680 332024 897288 909636 356720 307328 921984 921984 307328 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_0 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 1 3 1 r0 r1 r2 ≤ (91 / 50) := by
  refine knot_of_four 1 3 1 (91 / 50) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box 1 3 1 (91 / 50) 1 (3 / 4) x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 63 864 2214 738 576 1728 3528 876 438 1014 1614 338 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total x (2 / 3) with hxL0 | hxR0
    · exact pb_box 1 3 1 (91 / 50) (-1) 1 x y (1 / 3) (2 / 3) 0 1 hx0 hxL0 hy0 hy1 hx_le hy_ge (by norm_num) hB 50 (by norm_num) 169 507 1107 369 538 1314 1614 138 319 807 807 69 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box 1 3 1 (91 / 50) (-1) 1 x y (2 / 3) 1 0 1 hxR0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 50 (by norm_num) 319 807 807 69 738 1914 1614 138 369 1107 1107 369 (by simp only [PB_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box 1 3 1 (91 / 50) 1 0 r0 y 0 (7 / 12) 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 60025 (by norm_num) 7547904 20570112 17459712 4955904 25353216 65346048 51694848 14380416 30772224 71206272 48915072 13053024 17322816 34417248 18758448 4640616 3875704 7266612 3718362 952079 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box 1 3 1 (91 / 50) 1 0 r0 y 0 (7 / 12) (1 / 2) 1 hr0 hr1 hyR0 hy1 (by norm_num) hA 60025 (by norm_num) 4955904 12275712 10202112 3400704 14380416 34587648 31131648 13602816 13053024 29403072 32182272 20404224 4640616 9085248 15070848 13602816 952079 1994112 3818112 3400704 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 2025 (by norm_num) 453164 854592 443742 115739 1650656 2923368 1153068 135506 2362584 4353552 1795752 91434 1575056 3490368 2255568 443156 393764 1181292 1181292 393764 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · rcases le_total y (3 / 4) with hyL2 | hyR2
        · rcases le_total r0 (19 / 28) with hrL3 | hrR3
          · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (4 / 7) (19 / 28) (1 / 2) (3 / 4) hr0 hrL3 hyR0 hyL2 (by norm_num) hA 2025 (by norm_num) 237033472 612258816 674351616 317923072 780479488 1853796864 1979998464 979401088 967794432 2042407296 2052588096 1082742432 548807488 996240864 890980464 510114088 124637272 196124916 145047666 89285047 (by simp only [PA_poly]; push_cast; ring)
          · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (19 / 28) (11 / 14) (1 / 2) (3 / 4) hrR3 hrL1 hyR0 hyL2 (by norm_num) hA 2025 (by norm_num) 124637272 196124916 145047666 89285047 448290688 572758464 269400864 204166288 666244032 771960096 187849296 164899032 493401088 636939264 180113664 87321088 150988672 242366016 117626016 37738672 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (4 / 7) (11 / 14) (3 / 4) 1 hr0 hrL1 hyR2 hy1 (by norm_num) hA 2025 (by norm_num) 19870192 77074176 108120576 52091392 42944368 178754304 278344704 146925568 22631352 112258656 222483456 138826752 1480468 15775104 64360704 53536768 2358667 6800376 14045376 10321792 (by simp only [PA_poly]; push_cast; ring)
      · rcases le_total y (3 / 4) with hyL2 | hyR2
        · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (11 / 14) 1 (1 / 2) (3 / 4) hrR1 hr1 hyR0 hyL2 (by norm_num) hA 2025 (by norm_num) 9436792 15147876 7351626 2358667 51566368 102157104 65705304 17388868 121071552 294418656 241322256 70356552 129165568 357861504 333165504 105292768 50401792 151205376 151205376 50401792 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box 1 3 1 (91 / 50) (-1) 0 r0 y (11 / 14) 1 (3 / 4) 1 hrR1 hr1 hyR2 hy1 (by norm_num) hA 2025 (by norm_num) 2358667 6800376 14045376 10321792 17388868 38627904 48002304 29037568 70356552 180817056 173408256 65329152 105292768 298591104 288712704 96237568 50401792 151205376 151205376 50401792 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_1_2 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (1 / 2) (1 / 2) (1 / 10) r0 r1 r2 ≤ (11 / 10) := by
  refine knot_of_four (1 / 2) (1 / 2) (1 / 10) (11 / 10) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (3 / 5) with hyL0 | hyR0
    · exact pb_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) 1 0 x y 0 (1 / 3) 0 (3 / 5) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 36 (by norm_num) 150 450 720 420 675 1500 1335 294 550 1300 1070 176 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) 1 1 x y 0 (1 / 3) (3 / 5) 1 hx0 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 16 (by norm_num) 54 1710 3150 1350 933 5445 7875 3075 848 3620 4600 1700 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) (-1) 0 x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 10 (by norm_num) 66 163 138 31 234 597 432 39 180 540 540 180 (by simp only [PB_poly]; push_cast; ring)
    · exact False.elim (pb_prune (1 / 2) x y (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hx0 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) 1 0 r0 y 0 (7 / 12) 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 12005 (by norm_num) 912384 2322432 1804032 497664 3165696 7354368 4917888 1264896 4022784 8199072 4211712 949824 2362656 4283328 1667928 342576 583580 1111390 553265 150380 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) 1 0 r0 y 0 (7 / 12) (1 / 2) 1 hr0 hr1 hyR0 hy1 (by norm_num) hA 12005 (by norm_num) 497664 1181952 1078272 497664 1264896 2671488 2861568 1990656 949824 1487232 2750112 3127104 342576 387528 1722528 2272896 150380 349015 702890 629180 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 405 (by norm_num) 67660 128400 63225 17170 266728 520464 266574 63868 421008 914634 583884 147588 318304 810852 666792 194824 96040 288120 288120 96040 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box (1 / 2) (1 / 2) (1 / 10) (11 / 10) (-1) 0 r0 y (4 / 7) 1 (1 / 2) 1 hr0 hr1 hyR0 hy1 (by norm_num) hA 405 (by norm_num) 17170 39795 81540 73600 63868 116634 220584 218848 147588 301644 350154 253428 194824 502152 481572 194824 96040 288120 288120 96040 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_5_4 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (1 / 4) (141 / 100) (3 / 10) r0 r1 r2 ≤ (101 / 100) := by
  refine knot_of_four (1 / 4) (141 / 100) (3 / 10) (101 / 100) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (3 / 5) with hyL0 | hyR0
    · exact pb_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) 1 0 x y 0 (1 / 3) 0 (3 / 5) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 432 (by norm_num) 180 540 5400 5040 5985 10854 10233 2772 5330 11256 8682 1028 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) 1 1 x y 0 (1 / 3) (3 / 5) 1 hx0 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 32 (by norm_num) 108 3960 7560 3420 507 6627 11421 4725 645 3723 5319 1985 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 0 x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 200 (by norm_num) 1066 2409 1920 377 4002 9639 6672 435 2556 7668 7668 2556 (by simp only [PB_poly]; push_cast; ring)
    · rcases le_total x (2 / 3) with hxL1 | hxR1
      · exact pb_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 1 x y (1 / 3) (2 / 3) (1 / 2) 1 hx0 hxL1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 50 (by norm_num) 152 2292 4128 1588 932 4386 5526 1372 1067 3537 3648 928 (by simp only [PB_poly]; push_cast; ring)
      · exact False.elim (pb_prune (1 / 4) x y (2 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hxR1 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact False.elim (pa_prune (1 / 4) r0 y (7 / 12) (1 / 2) (by norm_num) hr_ge hy_ge hr1 hyL0 hA (by norm_num))
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) 1 0 r0 y 0 (7 / 12) (1 / 2) (3 / 4) hr0 hr1 hyR0 hyL1 (by norm_num) hA 60025 (by norm_num) 18994176 52835328 51280128 17957376 54203904 146022912 144035712 54895104 46332288 111545280 110935296 50294304 13438368 18589536 15669768 13495200 3631556 5533248 4325703 3048636 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) 1 0 r0 y 0 (7 / 12) (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 60025 (by norm_num) 17957376 56464128 63203328 25214976 54895104 185334912 228621312 100859904 50294304 190830528 271335744 135371520 13495200 65301432 117852864 69023232 3048636 13966113 24814068 14521216 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 4050 (by norm_num) 754484 1421556 626685 106463 2921576 5508888 2382198 305186 4285344 8649774 4531716 740586 2809856 6614412 4799256 1200500 681884 2045652 2045652 681884 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · rcases le_total r0 (11 / 14) with hrL2 | hrR2
        · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 0 r0 y (4 / 7) (11 / 14) (1 / 2) (3 / 4) hr0 hrL2 hyR0 hyL1 (by norm_num) hA 2025 (by norm_num) 6813632 10607424 8575152 5956160 23393216 27046464 12796080 13533632 36718752 41727024 12152592 13114920 32184656 50766864 27307860 12196352 12138476 25852128 19861953 6866426 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 0 r0 y (11 / 14) 1 (1 / 2) (3 / 4) hrR2 hr1 hyR0 hyL1 (by norm_num) hA 2025 (by norm_num) 12138476 25852128 19861953 6866426 64923152 156050160 131587764 42735056 134934240 357576912 324992304 104731032 125697152 357927360 343702464 112295456 43640576 130921728 130921728 43640576 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (1 / 4) (141 / 100) (3 / 10) (101 / 100) (-1) 0 r0 y (4 / 7) 1 (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 2025 (by norm_num) 372260 1697613 2986296 1734368 202664 1760262 5338032 4035584 437178 1167768 3692052 3248112 3126788 8528352 8602440 3303776 2727536 8182608 8182608 2727536 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_3_2 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (1 / 2) (77 / 50) (7 / 50) r0 r1 r2 ≤ (109 / 100) := by
  refine knot_of_four (1 / 2) (77 / 50) (7 / 50) (109 / 100) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 x y 0 (1 / 3) 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 25 (by norm_num) 162 486 711 387 774 1485 948 87 634 1344 886 76 (by simp only [PB_poly]; push_cast; ring)
    · rcases le_total x (1 / 6) with hxL1 | hxR1
      · exact pb_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 (1 / 2) x y 0 (1 / 6) (1 / 2) 1 hx0 hxL1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 50 (by norm_num) 396 9288 18288 8496 294 12384 24486 10296 350 5010 8845 3060 (by simp only [PB_poly]; push_cast; ring)
      · exact pb_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 (1 / 2) x y (1 / 6) (1 / 3) (1 / 2) 1 hxR1 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 50 (by norm_num) 350 5010 8845 3060 1106 7656 10894 1944 1208 4560 4696 144 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) (1 / 2) x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 84 119 336 151 1806 4419 3270 357 1710 5130 5130 1710 (by simp only [PB_poly]; push_cast; ring)
    · exact False.elim (pb_prune (1 / 2) x y (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hx0 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y 0 (7 / 12) 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 60025 (by norm_num) 4520448 11487744 8895744 2446848 15662592 36274176 24091776 6158592 19865088 39515040 18844416 3766464 11647392 19451328 4906680 79344 2857220 4890790 1616045 207100 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · rcases le_total r0 (7 / 24) with hrL2 | hrR2
        · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y 0 (7 / 24) (1 / 2) (3 / 4) hr0 hrL2 hyR0 hyL1 (by norm_num) hA 60025 (by norm_num) 313196544 840056832 773701632 255135744 1020542976 2682851328 2475491328 851198976 1181546496 3005051904 2777829120 1017194112 574007040 1379401152 1276675584 515740272 101266784 222281884 206533016 96887941 (by simp only [PA_poly]; push_cast; ring)
        · rcases le_total r0 (7 / 16) with hrL3 | hrR3
          · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y (7 / 24) (7 / 16) (1 / 2) (3 / 4) hrR2 hrL3 hyR0 hyL1 (by norm_num) hA 60025 (by norm_num) 1620268544 3556510144 3304528256 1550207056 5129554944 10303851648 9613764864 5175320160 5935557888 10374653088 9762126912 6429921912 3014717184 4220144928 4053616704 3581751960 589905504 597971484 606623256 779221701 (by simp only [PA_poly]; push_cast; ring)
          · rcases le_total y (5 / 8) with hyL4 | hyR4
            · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y (7 / 16) (7 / 12) (1 / 2) (5 / 8) hrR3 hr1 hyR0 hyL4 (by norm_num) hA 60025 (by norm_num) 4719244032 9470751984 7144565472 2573721945 13636214784 22708829952 14080407552 5719544784 16039895040 21680239104 9649087488 5050201824 10504372224 14508994560 7037288448 3702880512 3393126400 6104903680 4365148160 1813274880 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y (7 / 16) (7 / 12) (5 / 8) (3 / 4) hrR3 hr1 hyR4 hyL1 (by norm_num) hA 60025 (by norm_num) 2573721945 8297766198 11777153436 6233773608 5719544784 20236861152 35021737152 21216173184 5050201824 20652123456 43686311040 29125847808 3702880512 15179994624 30794406912 19987507200 1813274880 6514501120 10403609600 5862287360 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) 1 0 r0 y 0 (7 / 12) (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 60025 (by norm_num) 15945984 47319552 50429952 19574784 42615936 139684608 172689408 78299136 30774816 128362752 204368256 111352320 4688760 43825488 102266496 66106368 2862445 15602230 29051000 16935840 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 2025 (by norm_num) 331450 566538 185751 24088 1300096 2239608 708078 23716 2038596 3961062 1894536 258720 1528408 3650892 2716560 696976 456190 1368570 1368570 456190 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · rcases le_total r0 (11 / 14) with hrL2 | hrR2
        · rcases le_total y (5 / 8) with hyL3 | hyR3
          · rcases le_total r0 (19 / 28) with hrL4 | hrR4
            · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (4 / 7) (19 / 28) (1 / 2) (5 / 8) hr0 hrL4 hyR0 hyL3 (by norm_num) hA 2025 (by norm_num) 394657792 719130624 528003072 222327040 1281114112 1796597760 800016384 357252736 1815465984 2123762688 300887424 97357920 1405729792 1862655360 452444544 62085976 477891712 820365744 428116152 101367145 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (19 / 28) (11 / 14) (1 / 2) (5 / 8) hrR4 hrL2 hyR0 hyL3 (by norm_num) hA 2025 (by norm_num) 477891712 820365744 428116152 101367145 2417403904 4700270592 2972484672 748851184 4850488320 10636608384 7861007808 2157653544 4404527104 10598292480 8673915648 2530895872 1494722560 3845594880 3361822080 1022439760 (by simp only [PA_poly]; push_cast; ring)
          · rcases le_total r0 (19 / 28) with hrL4 | hrR4
            · rcases le_total r0 (5 / 8) with hrL5 | hrR5
              · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (4 / 7) (5 / 8) (5 / 8) (3 / 4) hr0 hrL5 hyR3 hyL1 (by norm_num) hA 2025 (by norm_num) 3557232640 12895346688 20400685056 11363319808 9972487168 36538693632 63869890560 38486941696 10012313472 36598060800 73557840384 48714925056 4435736368 15481856544 37451582784 27544359808 840390817 2532877326 7369331676 5955421192 (by simp only [PA_poly]; push_cast; ring)
              · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (5 / 8) (19 / 28) (5 / 8) (3 / 4) hrR5 hrL4 hyR3 hyL1 (by norm_num) hA 2025 (by norm_num) 840390817 2532877326 7369331676 5955421192 2287390168 4781162064 21503070624 20099009728 3567274872 4495977360 25712303904 26378874816 3740436448 5123345472 16761091200 16413918976 1621874320 2881387488 5188910016 4180997248 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (19 / 28) (11 / 14) (5 / 8) (3 / 4) hrR4 hrL2 hyR3 hyL1 (by norm_num) hA 2025 (by norm_num) 101367145 180086718 324306876 261312328 748851184 1520622432 1796546112 1084008064 2157653544 5084913456 5084419680 2239925568 2530895872 6511459584 6273380352 2343562240 1022439760 2772816480 2667583680 928696960 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (11 / 14) 1 (1 / 2) (3 / 4) hrR2 hr1 hyR0 hyL1 (by norm_num) hA 2025 (by norm_num) 11677520 25054860 19914660 7255445 71309504 175923888 152787264 50447180 162777216 440407296 407476944 132228264 161391104 464153088 449072064 147133280 58392320 175176960 175176960 58392320 (by simp only [PA_poly]; push_cast; ring)
      · rcases le_total r0 (11 / 14) with hrL2 | hrR2
        · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (4 / 7) (11 / 14) (3 / 4) 1 hr0 hrL2 hyR1 hy1 (by norm_num) hA 2025 (by norm_num) 5548496 30013920 55460352 32169728 8587856 66869472 152568576 98677760 3675864 53349984 155470176 111766656 7596380 39048264 89551488 61570304 7255445 23618010 32461560 16817120 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (1 / 2) (77 / 50) (7 / 50) (109 / 100) (-1) 0 r0 y (11 / 14) 1 (3 / 4) 1 hrR2 hr1 hyR1 hy1 (by norm_num) hA 2025 (by norm_num) 7255445 23618010 32461560 16817120 50447180 149895816 170140992 72966656 132228264 385892640 397238688 145955712 147133280 433727616 433464192 147693056 58392320 175176960 175176960 58392320 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_7_4 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (3 / 4) (141 / 100) (9 / 100) r0 r1 r2 ≤ (6 / 5) := by
  refine knot_of_four (3 / 4) (141 / 100) (9 / 100) (6 / 5) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total x (1 / 6) with hxL1 | hxR1
      · exact pb_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 x y 0 (1 / 6) 0 (1 / 2) hx0 hxL1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 5760 17280 19080 7560 13620 32526 27192 7086 8238 17769 12074 1543 (by simp only [PB_poly]; push_cast; ring)
      · exact pb_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 (1 / 4) x y (1 / 6) (1 / 3) 0 (1 / 2) hxR1 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 400 (by norm_num) 11202 21951 23796 6547 40428 76650 57816 6394 30288 62616 46368 6040 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 (5 / 8) x y 0 (1 / 3) (1 / 2) 1 hx0 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 800 (by norm_num) 1620 34560 63360 25920 3729 42426 68565 19068 8870 34236 38862 8296 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) (1 / 2) x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 400 (by norm_num) 918 2001 2548 865 8298 20235 14076 939 7992 23976 23976 7992 (by simp only [PB_poly]; push_cast; ring)
    · exact False.elim (pb_prune (3 / 4) x y (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hx0 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total r0 (7 / 24) with hrL1 | hrR1
      · exact False.elim (pa_prune (3 / 4) r0 y (7 / 24) (1 / 2) (by norm_num) hr_ge hy_ge hrL1 hyL0 hA (by norm_num))
      · rcases le_total r0 (7 / 16) with hrL2 | hrR2
        · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 24) (7 / 16) 0 (1 / 2) hrR1 hrL2 hy0 hyL0 (by norm_num) hA 120050 (by norm_num) 1696711104 3435623136 1722299760 347228528 6438132864 12450364224 5555751456 1015224096 9191327904 16955447760 6604141608 1053802152 5864288544 10341858384 3475001736 464557896 1414295964 2401569486 704866455 78921783 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 16) (7 / 12) 0 (1 / 2) hrR2 hr1 hy0 hyL0 (by norm_num) hA 120050 (by norm_num) 1414295964 2401569486 704866455 78921783 5450079168 8870697504 2163929904 166816368 7948699776 12541965120 2670926112 160577568 5213187072 8119349760 1716520704 150786816 1300184064 2046930432 505212672 78274304 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (7 / 24) with hrL1 | hrR1
      · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y 0 (7 / 24) (1 / 2) 1 hr0 hrL1 hyR0 hy1 (by norm_num) hA 120050 (by norm_num) 84602880 187453440 145981440 59719680 265835520 551439360 448450560 238878720 293219712 545741568 491760000 364978944 133518384 203854416 233618880 252200448 21701783 22566963 44572902 66447772 (by simp only [PA_poly]; push_cast; ring)
      · rcases le_total y (3 / 4) with hyL2 | hyR2
        · rcases le_total r0 (7 / 16) with hrL3 | hrR3
          · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 24) (7 / 16) (1 / 2) (3 / 4) hrR1 hrL3 hyR0 hyL2 (by norm_num) hA 60025 (by norm_num) 1388914112 2805513984 2476994832 1242315360 4060896384 7162530816 6526906080 4161123648 4215208608 5760155520 5783256216 5345199504 1858231584 1412038656 2034911160 3214667088 315687132 10859184 303258897 788751270 (by simp only [PA_poly]; push_cast; ring)
          · rcases le_total y (5 / 8) with hyL4 | hyR4
            · rcases le_total r0 (49 / 96) with hrL5 | hrR5
              · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 16) (49 / 96) (1 / 2) (5 / 8) hrR3 hrL5 hyR0 hyL4 (by norm_num) hA 60025 (by norm_num) 40407952896 61306917120 40705237152 22696903728 123520896000 144266033664 77292491328 68022634464 145223343360 116046271872 37889054064 84108934152 82437004032 47224709760 9324919824 55759306296 20332058848 14153573904 8038433514 16980912083 (by simp only [PA_poly]; push_cast; ring)
              · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (49 / 96) (7 / 12) (1 / 2) (5 / 8) hrR5 hr1 hyR0 hyL4 (by norm_num) hA 60025 (by norm_num) 20332058848 14153573904 8038433514 16980912083 80219466752 66003881472 54982548288 80087990368 138570731520 172383787008 174861939456 157094986368 118754312192 206136901632 219594559488 142690613248 40076443648 85619441664 91692048384 48707514368 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 16) (7 / 12) (5 / 8) (3 / 4) hrR3 hr1 hyR4 hyL2 (by norm_num) hA 60025 (by norm_num) 1418556483 5967261576 10678050828 6310010160 2828603376 17486368128 38708756928 24762744576 4030084512 28428463872 63254740608 39897819648 5659448064 29430380544 54170397696 31069679616 3044219648 12534564864 18958838784 9628397568 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 0 r0 y (7 / 24) (7 / 12) (3 / 4) 1 hrR1 hr1 hyR2 hy1 (by norm_num) hA 60025 (by norm_num) 77644710 311056083 487832436 265791088 209561616 1060755144 1922219040 1117526912 241746768 1523383272 2998729440 1786091136 184576320 1153289376 2208753792 1283841536 75221856 380764848 645304128 349755136 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (4 / 7) (11 / 14) 0 (1 / 2) hr0 hrL1 hy0 hyL0 (by norm_num) hA 1350 (by norm_num) 3140608 4931712 1194000 186096 12455104 19702848 4578384 257840 19084992 31888104 9552432 729720 13432336 24721824 10650540 1674852 3660868 7609554 4500879 1030943 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (11 / 14) 1 0 (1 / 2) hrR1 hr1 hy0 hyL0 (by norm_num) hA 1350 (by norm_num) 3660868 7609554 4500879 1030943 15854608 36154608 25356492 6572692 26351808 66186456 53670288 15423240 19844608 54693408 49852992 15552992 5685568 17056704 17056704 5685568 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total y (3 / 4) with hyL1 | hyR1
      · rcases le_total r0 (11 / 14) with hrL2 | hrR2
        · rcases le_total y (5 / 8) with hyL3 | hyR3
          · rcases le_total r0 (19 / 28) with hrL4 | hrR4
            · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (4 / 7) (19 / 28) (1 / 2) (5 / 8) hr0 hrL4 hyR0 hyL3 (by norm_num) hA 675 (by norm_num) 95281152 204472320 222365184 119439616 256569344 363454464 336842496 254197376 335336448 283060992 100458240 187656096 297740544 344262144 134330256 109997656 124142432 221724240 150101034 57760901 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (19 / 28) (11 / 14) (1 / 2) (5 / 8) hrR4 hrL2 hyR0 hyL3 (by norm_num) hA 675 (by norm_num) 124142432 221724240 150101034 57760901 695398912 1429531776 1066478016 352089552 1528311552 3538869888 2896901520 913931784 1484447744 3732819456 3256260480 1024803968 527842816 1403298048 1277487648 405862416 (by simp only [PA_poly]; push_cast; ring)
          · rcases le_total r0 (19 / 28) with hrL4 | hrR4
            · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (4 / 7) (19 / 28) (5 / 8) (3 / 4) hr0 hrL4 hyR3 hyL1 (by norm_num) hA 675 (by norm_num) 119439616 494272512 748286976 379719680 254197376 1188341760 2066452992 1156548608 187656096 1025478336 2133101184 1330201344 109997656 525655680 1126912992 733443968 57760901 196464372 314450916 180989120 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (19 / 28) (11 / 14) (5 / 8) (3 / 4) hrR4 hrL2 hyR3 hyL1 (by norm_num) hA 675 (by norm_num) 57760901 196464372 314450916 180989120 352089552 1046059296 1388694336 714468992 913931784 2586689184 2918445216 1273276416 1024803968 2892563328 3005425152 1154580992 405862416 1157686848 1163696448 415702016 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (11 / 14) 1 (1 / 2) (3 / 4) hrR2 hr1 hyR0 hyL1 (by norm_num) hA 675 (by norm_num) 4123772 9555216 8439741 3247672 26290768 67595472 61478340 20931736 61692960 170277744 160592208 52801224 62211968 180247872 175506240 57744736 22742272 68226816 68226816 22742272 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (3 / 4) (141 / 100) (9 / 100) (6 / 5) (-1) 0 r0 y (4 / 7) 1 (3 / 4) 1 hr0 hr1 hyR1 hy1 (by norm_num) hA 675 (by norm_num) 185410 937941 1586952 858896 33964 1002582 2797872 1914304 74382 528024 1781052 1422960 1532524 4313568 4338264 1591520 1421392 4264176 4264176 1421392 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_2 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 1 (26 / 25) (9 / 25) r0 r1 r2 ≤ (267 / 200) := by
  refine knot_of_four 1 (26 / 25) (9 / 25) (267 / 200) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box 1 (26 / 25) (9 / 25) (267 / 200) 1 (1 / 4) x y 0 (1 / 3) 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 612 2736 4086 1737 2424 4824 3576 276 2124 4340 2908 192 (by simp only [PB_poly]; push_cast; ring)
    · exact pb_box 1 (26 / 25) (9 / 25) (267 / 200) 1 (3 / 4) x y 0 (1 / 3) (1 / 2) 1 hx0 hx1 hyR0 hy1 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 387 4536 7236 2412 2076 11280 15432 4728 1992 7844 9412 2860 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pb_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) (3 / 4) x y (1 / 3) 1 0 (1 / 2) hx0 hx1 hy0 hyL0 hx_le hy_ge (by norm_num) hB 100 (by norm_num) 131 485 1027 498 1974 5298 4374 750 1755 5265 5265 1755 (by simp only [PB_poly]; push_cast; ring)
    · exact False.elim (pb_prune 1 x y (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hx0 hyR0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total r0 (7 / 24) with hrL1 | hrR1
      · exact False.elim (pa_prune 1 r0 y (7 / 24) (1 / 2) (by norm_num) hr_ge hy_ge hrL1 hyL0 hA (by norm_num))
      · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) 1 0 r0 y (7 / 24) (7 / 12) 0 (1 / 2) hrR1 hr1 hy0 hyL0 (by norm_num) hA 60025 (by norm_num) 52996920 108242768 55044226 11168403 182467392 330768832 121389488 19589448 238261824 375697920 74089968 5652072 143710464 202509568 15018944 20640 34746240 49068800 6894880 2566320 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (7 / 24) with hrL1 | hrR1
      · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) 1 0 r0 y 0 (7 / 24) (1 / 2) 1 hr0 hrL1 hyR0 hy1 (by norm_num) hA 60025 (by norm_num) 47112192 99864576 66686976 22228992 144903168 283336704 189333504 88915968 156157056 270127872 195538176 144437760 69757776 99582336 96409344 111043584 11168403 11966192 22086700 32658936 (by simp only [PA_poly]; push_cast; ring)
      · rcases le_total y (3 / 4) with hyL2 | hyR2
        · rcases le_total r0 (7 / 16) with hrL3 | hrR3
          · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) 1 0 r0 y (7 / 24) (7 / 16) (1 / 2) (3 / 4) hrR1 hrL3 hyR0 hyL2 (by norm_num) hA 60025 (by norm_num) 1429555584 2910169664 2544777376 1246083696 4112835840 7577636736 7191106752 4462157856 4205786688 6629659488 7639606512 6322623912 1836267840 2282851296 3970477872 4257457416 311975064 314137764 969157386 1147659111 (by simp only [PA_poly]; push_cast; ring)
          · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) 1 0 r0 y (7 / 16) (7 / 12) (1 / 2) (3 / 4) hrR3 hr1 hyR0 hyL2 (by norm_num) hA 60025 (by norm_num) 311975064 314137764 969157386 1147659111 659532672 230250816 3782781216 4923815472 675581184 471858048 7076516544 8321698080 658298880 1599194112 6734621184 6463940352 328488960 1036928000 2463685120 1915150080 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) 1 0 r0 y (7 / 24) (7 / 12) (3 / 4) 1 hrR1 hr1 hyR2 hy1 (by norm_num) hA 60025 (by norm_num) 77880231 308232800 480254032 261271488 246248808 1214798848 2123871872 1201823232 374628168 2080240896 3732540288 2095925760 329205024 1749323776 2987502080 1611184128 119696880 564200960 885249280 450739200 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · rcases le_total r0 (19 / 28) with hrL2 | hrR2
        · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (4 / 7) (19 / 28) 0 (1 / 2) hr0 hrL2 hy0 hyL0 (by norm_num) hA 675 (by norm_num) 21592320 30523136 4294912 1629696 85010432 119529984 13615872 3336320 126758400 180570432 21291264 2401632 84914112 124931744 19374352 1545720 21571880 33365136 7407882 856301 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (19 / 28) (11 / 14) 0 (1 / 2) hrR2 hrL1 hy0 hyL0 (by norm_num) hA 675 (by norm_num) 21571880 33365136 7407882 856301 87660928 141989344 39888704 5304688 134998848 231743232 82834320 13678536 93353984 171255168 76109184 15123200 24442240 48133120 25759520 5898640 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (11 / 14) 1 0 (1 / 2) hrR1 hr1 hy0 hyL0 (by norm_num) hA 675 (by norm_num) 1527640 3008320 1609970 368665 6662432 14692944 9805992 2533580 11219040 27723024 22024128 6313944 8583232 23532544 21315392 6640480 2497040 7491120 7491120 2497040 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · rcases le_total r0 (19 / 28) with hrL2 | hrR2
        · rcases le_total y (3 / 4) with hyL3 | hyR3
          · rcases le_total y (5 / 8) with hyL4 | hyR4
            · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (4 / 7) (19 / 28) (1 / 2) (5 / 8) hr0 hrL2 hyR0 hyL4 (by norm_num) hA 675 (by norm_num) 104300544 322408448 439204864 227362560 213524480 582862848 934381056 589282688 153704448 235731456 591120768 544016160 98926080 60983168 188468896 248600808 54803264 86986128 94035564 67094375 (by simp only [PA_poly]; push_cast; ring)
            · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (4 / 7) (19 / 28) (5 / 8) (3 / 4) hr0 hrL2 hyR4 hyL3 (by norm_num) hA 675 (by norm_num) 227362560 924970496 1293939712 602597376 589282688 2601315072 3916730880 1928938496 544016160 2672976192 4399442304 2305404672 248600808 1303135952 2290317280 1257971136 67094375 308530686 515976372 279781736 (by simp only [PA_poly]; push_cast; ring)
          · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (4 / 7) (19 / 28) (3 / 4) 1 hr0 hrL2 hyR3 hy1 (by norm_num) hA 675 (by norm_num) 75324672 354437120 555341824 282494976 241117312 1190873088 1935728640 1010212864 288175584 1493719680 2518065408 1347443712 157246392 842638208 1461744640 798541824 34972717 185760360 324564144 179018176 (by simp only [PA_poly]; push_cast; ring)
        · rcases le_total y (3 / 4) with hyL3 | hyR3
          · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (19 / 28) (11 / 14) (1 / 2) (3 / 4) hrR2 hrL1 hyR0 hyL3 (by norm_num) hA 675 (by norm_num) 6850408 1195308 24075942 34972717 42437504 31413952 91767392 122535344 109428288 161090016 208115568 184042440 120985600 239998464 245852928 143755264 47189120 109312960 105678560 47384720 (by simp only [PA_poly]; push_cast; ring)
          · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (19 / 28) (11 / 14) (3 / 4) 1 hrR2 hrL1 hyR3 hy1 (by norm_num) hA 675 (by norm_num) 34972717 185760360 324564144 179018176 122535344 643444672 1134768512 633603584 184042440 896139072 1537137024 852628992 143755264 616678656 981649920 525641728 47384720 178629760 255215360 127800320 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box 1 (26 / 25) (9 / 25) (267 / 200) (-1) 0 r0 y (11 / 14) 1 (1 / 2) 1 hrR1 hr1 hyR0 hy1 (by norm_num) hA 675 (by norm_num) 368665 602020 992420 998440 2533580 5395488 5871936 3768128 6313944 15859536 15393840 6642048 6640480 18527488 17956736 6344128 2497040 7491120 7491120 2497040 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_5_2 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (3 / 2) (1 / 2) (23 / 25) r0 r1 r2 ≤ (69 / 40) := by
  refine knot_of_four (3 / 2) (1 / 2) (23 / 25) (69 / 40) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) 1 (5 / 8) x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 800 (by norm_num) 720 6660 12060 1620 3315 11520 21795 2790 2534 6652 11102 1784 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    rcases le_total x (2 / 3) with hxL0 | hxR0
    · exact pb_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) (-1) 1 x y (1 / 3) (2 / 3) 0 1 hx0 hxL0 hy0 hy1 hx_le hy_ge (by norm_num) hB 200 (by norm_num) 521 2563 5963 2321 1874 6922 10022 2174 1169 3907 4607 869 (by simp only [PB_poly]; push_cast; ring)
    · exact False.elim (pb_prune (3 / 2) x y (2 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hxR0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) 1 0 r0 y 0 (7 / 12) 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 60025 (by norm_num) 7153920 19388160 15759360 4043520 21358080 53360640 38240640 8916480 21150720 44105760 22988160 4605120 9312480 13914240 2729640 1104480 1924136 2575658 597283 570386 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) 1 0 r0 y 0 (7 / 12) (1 / 2) 1 hr0 hr1 hyR0 hy1 (by norm_num) hA 60025 (by norm_num) 4043520 8501760 4872960 933120 8916480 15258240 7395840 3732480 4605120 4642560 7414560 11949120 1104480 3897240 16249440 16433280 570386 2825033 7031158 5401136 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) (-1) 0 r0 y (4 / 7) (11 / 14) 0 (1 / 2) hr0 hrL1 hy0 hyL0 (by norm_num) hA 2025 (by norm_num) 3629456 4921968 1212768 1095056 13286528 16737984 1230384 2169728 19261344 25083432 1476432 1624944 13248752 19963056 4691556 1447952 3629576 6654978 3214353 907076 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) (-1) 0 r0 y (11 / 14) 1 0 (1 / 2) hrR1 hr1 hy0 hyL0 (by norm_num) hA 2025 (by norm_num) 3629576 6654978 3214353 907076 15787856 33276768 21023268 5808656 26878656 65024568 50471568 14707056 20920256 56998368 51235968 15981056 6184976 18554928 18554928 6184976 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) (-1) 0 r0 y (4 / 7) (11 / 14) (1 / 2) 1 hr0 hrL1 hyR0 hy1 (by norm_num) hA 2025 (by norm_num) 1095056 5357568 13211568 10123856 2169728 11787984 37853184 32625728 1624944 8273232 38677032 37999344 1447952 3996156 18572256 19494752 907076 2228103 4682478 4079576 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (3 / 2) (1 / 2) (23 / 25) (69 / 40) (-1) 0 r0 y (11 / 14) 1 (1 / 2) 1 hrR1 hr1 hyR0 hy1 (by norm_num) hA 2025 (by norm_num) 907076 2228103 4682478 4079576 5808656 13828668 18887568 13141856 14707056 37770768 39622968 18940656 15981056 44650368 43827168 15981056 6184976 18554928 18554928 6184976 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_13_4 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (9 / 4) (37 / 8) (53 / 50) r0 r1 r2 ≤ (14 / 5) := by
  refine knot_of_four (9 / 4) (37 / 8) (53 / 50) (14 / 5) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) 1 1 x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 200 (by norm_num) 1440 6120 7470 990 4080 12465 15990 4005 2428 6634 8384 2578 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact False.elim (pb_prune (9 / 4) x y (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) 1 0 r0 y 0 (7 / 12) 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 120050 (by norm_num) 23224320 65525760 56712960 15448320 71124480 191946240 157299840 41834880 74027520 177568560 127740960 33343920 34987680 65274240 34101240 9767880 7842296 13293013 6714263 2512796 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) 1 0 r0 y 0 (7 / 12) (1 / 2) 1 hr0 hr1 hyR0 hy1 (by norm_num) hA 120050 (by norm_num) 15448320 35976960 24053760 4561920 41834880 93709440 64765440 18247680 33343920 72322560 66731760 36897120 9767880 24506040 46083840 37298880 2512796 8362513 16589513 11989046 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total y (1 / 2) with hyL0 | hyR0
    · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) (-1) 0 r0 y (4 / 7) 1 0 (1 / 2) hr0 hr1 hy0 hyL0 (by norm_num) hA 1350 (by norm_num) 305792 523576 270851 102017 1102024 1680672 442722 34174 1802808 3155649 1167474 5733 1575056 3679018 2632868 597506 557032 1671096 1671096 557032 (by simp only [PA_poly]; push_cast; ring)
    · rcases le_total r0 (11 / 14) with hrL1 | hrR1
      · rcases le_total r0 (19 / 28) with hrL2 | hrR2
        · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) (-1) 0 r0 y (4 / 7) (19 / 28) (1 / 2) 1 hr0 hrL2 hyR0 hy1 (by norm_num) hA 1350 (by norm_num) 26116352 87360256 170080256 121367552 80536192 246869376 530712576 412859392 93155472 242486016 596955216 517469472 50289752 98366056 288136256 284437952 11587222 15553941 52065891 58582522 (by simp only [PA_poly]; push_cast; ring)
        · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) (-1) 0 r0 y (19 / 28) (11 / 14) (1 / 2) 1 hrR2 hrL1 hyR0 hy1 (by norm_num) hA 1350 (by norm_num) 11587222 15553941 52065891 58582522 42408024 26065472 128390872 184222224 69510288 25584264 117719064 216822288 59399776 40408128 65581728 118403776 20743392 25500176 24440176 27343392 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box (9 / 4) (37 / 8) (53 / 50) (14 / 5) (-1) 0 r0 y (11 / 14) 1 (1 / 2) 1 hrR1 hr1 hyR0 hy1 (by norm_num) hA 1350 (by norm_num) 1296462 1593761 1527511 1708962 8132572 14074116 10132416 5707072 20561772 47000016 38135916 13285272 22605072 61092416 56016016 18077472 8912512 26737536 26737536 8912512 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_4 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 3 11 (7 / 20) r0 r1 r2 ≤ (9 / 2) := by
  refine knot_of_four 3 11 (7 / 20) (9 / 2) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box 3 11 (7 / 20) (9 / 2) 1 1 x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 20 (by norm_num) 450 1530 1530 270 1020 2700 2580 540 563 1369 1289 323 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact False.elim (pb_prune 3 x y (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    exact pa_box 3 11 (7 / 20) (9 / 2) 1 0 r0 y 0 (7 / 12) 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 48020 (by norm_num) 1866240 5184000 3525120 622080 6013440 15897600 10229760 2488320 6842880 15177600 8409600 3732480 3604320 5044800 1547520 2488320 891833 1058599 416399 749333 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total r0 (11 / 14) with hrL0 | hrR0
    · rcases le_total r0 (19 / 28) with hrL1 | hrR1
      · exact pa_box 3 11 (7 / 20) (9 / 2) (-1) 0 r0 y (4 / 7) (19 / 28) 0 1 hr0 hrL1 hy0 hy1 (by norm_num) hA 1620 (by norm_num) 26475008 31947264 13361664 22926848 105394688 121979904 34289664 75880448 158688768 180434304 30334464 92402688 107172128 123364224 12523584 49585088 27402473 32978679 3165639 10169453 (by simp only [PA_poly]; push_cast; ring)
      · exact pa_box 3 11 (7 / 20) (9 / 2) (-1) 0 r0 y (19 / 28) (11 / 14) 0 1 hrR1 hrL0 hy0 hy1 (by norm_num) hA 1620 (by norm_num) 27402473 32978679 3165639 10169453 112047656 140465208 12801528 31770536 173315352 231737256 31168296 38959032 120173984 174704352 38065632 24131744 31503248 50469744 16581744 6807248 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box 3 11 (7 / 20) (9 / 2) (-1) 0 r0 y (11 / 14) 1 0 1 hrR0 hr1 hy0 hy1 (by norm_num) hA 1620 (by norm_num) 1968953 3154359 1036359 425453 8605688 16014264 7678104 2088968 14456568 31727304 20931624 5566008 11008928 28416864 23806944 7057568 3188528 9565584 9565584 3188528 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_5 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 4 23 (17 / 3) r0 r1 r2 ≤ 10 := by
  refine knot_of_four 4 23 (17 / 3) 10 (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box 4 23 (17 / 3) 10 1 1 x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 3 (by norm_num) 216 675 648 162 450 1188 1044 252 217 531 447 109 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact False.elim (pb_prune 4 x y (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    exact pa_box 4 23 (17 / 3) 10 1 0 r0 y 0 (7 / 12) 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 7203 (by norm_num) 622080 1804032 1492992 373248 2198016 6272640 5246208 1492992 2861568 7528032 6187968 2070144 1716192 3775320 2856240 1154304 389743 759114 543939 249523 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    rcases le_total r0 (11 / 14) with hrL0 | hrR0
    · exact pa_box 4 23 (17 / 3) 10 (-1) 0 r0 y (4 / 7) (11 / 14) 0 1 hr0 hrL0 hy0 hy1 (by norm_num) hA 243 (by norm_num) 728032 1434864 1046784 480928 2803648 5216016 3239328 1353856 4056576 7220520 3726288 1278816 2608720 4577484 2050680 498400 626383 1139574 526899 99883 (by simp only [PA_poly]; push_cast; ring)
    · exact pa_box 4 23 (17 / 3) 10 (-1) 0 r0 y (11 / 14) 1 0 1 hrR0 hr1 hy0 hy1 (by norm_num) hA 243 (by norm_num) 626383 1139574 526899 99883 2402344 4539108 2164512 300664 3437448 7105392 4067784 685608 2162272 5202624 3918432 976864 499408 1498224 1498224 499408 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_6 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 5 39 17 r0 r1 r2 ≤ (108 / 5) := by
  refine knot_of_four 5 39 17 (108 / 5) (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box 5 39 17 (108 / 5) 1 1 x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 5 (by norm_num) 882 2691 2601 747 1794 4872 4362 1194 827 2121 1821 487 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact False.elim (pb_prune 5 x y (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    exact pa_box 5 39 17 (108 / 5) 1 0 r0 y 0 (7 / 12) 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 12005 (by norm_num) 2239488 6614784 5992704 1721088 8353152 24523776 22519296 6884352 11622528 32541984 29625984 9620928 7349352 18630336 16158816 5473152 1636403 3853284 3203484 1111528 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    exact pa_box 5 39 17 (108 / 5) (-1) 0 r0 y (4 / 7) 1 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 405 (by norm_num) 191348 453759 380499 132773 699062 1542156 1116276 324212 913458 1889244 1126314 207858 467852 971376 539196 56252 55223 165669 165669 55223 (by simp only [PA_poly]; push_cast; ring)

private lemma knot_15_2 (r0 r1 r2 : ℝ) (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1)
    (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Phi4 (13 / 2) (141 / 2) (397 / 8) r0 r1 r2 ≤ 68 := by
  refine knot_of_four (13 / 2) (141 / 2) (397 / 8) 68 (by norm_num) ?_ ?_ ?_ ?_ r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := by linarith
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact pb_box (13 / 2) (141 / 2) (397 / 8) 68 1 0 x y 0 (1 / 3) 0 1 hx0 hx1 hy0 hy1 hx_le hy_ge (by norm_num) hB 8 (by norm_num) 4824 14472 14076 4428 8658 22956 19410 5064 3775 9313 7125 1555 (by simp only [PB_poly]; push_cast; ring)
  · intro x y hx0 hx1 hy0 hy1 hB
    have hx_le : x ≤ 1 := hx1
    have hy_ge : 0 ≤ y := hy0
    have hy_le : y ≤ 1 := hy1
    exact False.elim (pb_prune (13 / 2) x y (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) hx0 hy0 hy_le hB (by norm_num))
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := hr0
    have hy_ge : 0 ≤ y := hy0
    exact pa_box (13 / 2) (141 / 2) (397 / 8) 68 1 0 r0 y 0 (7 / 12) 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 19208 (by norm_num) 11280384 33675264 32431104 10202112 43863552 130733568 126821376 40808448 63908352 186225984 179498880 58644288 41775648 116302368 109245888 35671680 9497267 25629261 23611461 7679347 (by simp only [PA_poly]; push_cast; ring)
  · intro r0 y hr0 hr1 hy0 hy1 hA
    have hr_ge : 0 ≤ r0 := by linarith
    have hy_ge : 0 ≤ y := hy0
    exact pa_box (13 / 2) (141 / 2) (397 / 8) 68 (-1) 0 r0 y (4 / 7) 1 0 1 hr0 hr1 hy0 hy1 (by norm_num) hA 216 (by norm_num) 369472 999912 924012 301404 1375528 3618888 3200736 984592 1821624 4677540 3951360 1126020 943936 2428440 2025072 551544 117649 352947 352947 117649 (by simp only [PA_poly]; push_cast; ring)

private lemma iv0 (t r0 r1 r2 : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ (1 / 2))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine 0 (1 / 2) 1 3 1 (91 / 50) (1 / 2) (1 / 2) (1 / 10) (11 / 10) (1839 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_neg 0 (1839 / 5000) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonneg (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((1 / 2) - t) * 3 + (t - 0) * (1 / 2) + ((1 / 2) - 0) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 0 (1 / 2) _ h0 h1 1 (by norm_num) 12 13 2 (by push_cast; ring)
      have hpos : 0 ≤ ((1 / 2) - t) * 3 + (t - 0) * (1 / 2) - ((1 / 2) - 0) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 0 (1 / 2) _ h0 h1 1 (by norm_num) 0 1 0 (by push_cast; ring)
      rw [show ((1 / 2) - 0) * |3 - 6 * t + 2 * t ^ 2| = |((1 / 2) - 0) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 2) - 0 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((1 / 2) - t) * 1 + (t - 0) * (1 / 10) + ((1 / 2) - 0) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 0 (1 / 2) _ h0 h1 30 (by norm_num) 240 432 204 7 (by push_cast; ring)
      have hpos : 0 ≤ ((1 / 2) - t) * 1 + (t - 0) * (1 / 10) - ((1 / 2) - 0) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 0 (1 / 2) _ h0 h1 30 (by norm_num) 0 72 84 17 (by push_cast; ring)
      rw [show ((1 / 2) - 0) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((1 / 2) - 0) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 2) - 0 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_0 knot_1_2
    (fun t h0 h1 => by
      have hp : 0 ≤ ((1 / 2) - 0) * (1839 / 5000) * (1 + (t - 0) + (t - 0) ^ 2 / 2 + (t - 0) ^ 3 / 6 + (t - 0) ^ 4 / 24) - t * (((1 / 2) - t) * (91 / 50) + (t - 0) * (11 / 10)) := by
        exact bern1_4 t 0 (1 / 2) _ h0 h1 80000 (by norm_num) 235392 476864 278064 72008 36029 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv1 (t r0 r1 r2 : ℝ) (h0 : (1 / 2) ≤ t) (h1 : t ≤ (3 / 4))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (1 / 2) (3 / 4) (1 / 2) (1 / 2) (1 / 10) (11 / 10) (1 / 4) (11 / 8) (1 / 3) 1 (1213 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_neg (1 / 2) (1213 / 2000) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonneg (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((3 / 4) - t) * (1 / 2) + (t - (1 / 2)) * (11 / 8) + ((3 / 4) - (1 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (1 / 2) (3 / 4) _ h0 h1 2 (by norm_num) 8 15 8 (by push_cast; ring)
      have hpos : 0 ≤ ((3 / 4) - t) * (1 / 2) + (t - (1 / 2)) * (11 / 8) - ((3 / 4) - (1 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (1 / 2) (3 / 4) _ h0 h1 2 (by norm_num) 0 15 14 (by push_cast; ring)
      rw [show ((3 / 4) - (1 / 2)) * |3 - 6 * t + 2 * t ^ 2| = |((3 / 4) - (1 / 2)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (3 / 4) - (1 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((3 / 4) - t) * (1 / 10) + (t - (1 / 2)) * (1 / 3) + ((3 / 4) - (1 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (1 / 2) (3 / 4) _ h0 h1 60 (by norm_num) 56 92 106 65 (by push_cast; ring)
      have hpos : 0 ≤ ((3 / 4) - t) * (1 / 10) + (t - (1 / 2)) * (1 / 3) - ((3 / 4) - (1 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (1 / 2) (3 / 4) _ h0 h1 60 (by norm_num) 136 932 1366 575 (by push_cast; ring)
      rw [show ((3 / 4) - (1 / 2)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((3 / 4) - (1 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (3 / 4) - (1 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_1_2 knot_mid
    (fun t h0 h1 => by
      have hp : 0 ≤ ((3 / 4) - (1 / 2)) * (1213 / 2000) * (1 + (t - (1 / 2)) + (t - (1 / 2)) ^ 2 / 2 + (t - (1 / 2)) ^ 3 / 6 + (t - (1 / 2)) ^ 4 / 24) - t * (((3 / 4) - t) * (11 / 10) + (t - (1 / 2)) * 1) := by
        exact bern1_4 t (1 / 2) (3 / 4) _ h0 h1 192000 (by norm_num) 694272 1875456 2000832 1171792 353357 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv2 (t r0 r1 r2 : ℝ) (h0 : (5 / 4) ≤ t) (h1 : t ≤ (3 / 2))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (5 / 4) (3 / 2) (1 / 4) (141 / 100) (3 / 10) (101 / 100) (1 / 2) (77 / 50) (7 / 50) (109 / 100) (321 / 250)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 0 (1 / 4) ((5 / 4) - 1) (321 / 250) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((3 / 2) - t) * (141 / 100) + (t - (5 / 4)) * (77 / 50) + ((3 / 2) - (5 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        rcases le_total t (11 / 8) with htL0 | htR0
        · exact bern1_2 t (5 / 4) (11 / 8) _ h0 htL0 50 (by norm_num) 28 8 5 (by push_cast; ring)
        · exact bern1_2 t (11 / 8) (3 / 2) _ htR0 h1 50 (by norm_num) 5 12 32 (by push_cast; ring)
      have hpos : 0 ≤ ((3 / 2) - t) * (141 / 100) + (t - (5 / 4)) * (77 / 50) - ((3 / 2) - (5 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (5 / 4) (3 / 2) _ h0 h1 50 (by norm_num) 557 1190 608 (by push_cast; ring)
      rw [show ((3 / 2) - (5 / 4)) * |3 - 6 * t + 2 * t ^ 2| = |((3 / 2) - (5 / 4)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (3 / 2) - (5 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((3 / 2) - t) * (3 / 10) + (t - (5 / 4)) * (7 / 50) + ((3 / 2) - (5 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (5 / 4) (3 / 2) _ h0 h1 300 (by norm_num) 115 102 84 72 (by push_cast; ring)
      have hpos : 0 ≤ ((3 / 2) - t) * (3 / 10) + (t - (5 / 4)) * (7 / 50) - ((3 / 2) - (5 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (5 / 4) (3 / 2) _ h0 h1 300 (by norm_num) 2765 7002 5484 1272 (by push_cast; ring)
      rw [show ((3 / 2) - (5 / 4)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((3 / 2) - (5 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (3 / 2) - (5 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_5_4 knot_3_2
    (fun t h0 h1 => by
      have hp : 0 ≤ ((3 / 2) - (5 / 4)) * (321 / 250) * (1 + (t - (5 / 4)) + (t - (5 / 4)) ^ 2 / 2 + (t - (5 / 4)) ^ 3 / 6 + (t - (5 / 4)) ^ 4 / 24) - t * (((3 / 2) - t) * (101 / 100) + (t - (5 / 4)) * (109 / 100)) := by
        exact bern1_4 t (5 / 4) (3 / 2) _ h0 h1 8000 (by norm_num) 11008 27904 27968 17968 7003 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv3 (t r0 r1 r2 : ℝ) (h0 : (3 / 2) ≤ t) (h1 : t ≤ (7 / 4))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (3 / 2) (7 / 4) (1 / 2) (77 / 50) (7 / 50) (109 / 100) (3 / 4) (141 / 100) (9 / 100) (6 / 5) (16487 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 0 (1 / 2) ((3 / 2) - 1) (16487 / 10000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((7 / 4) - t) * (77 / 50) + (t - (3 / 2)) * (141 / 100) + ((7 / 4) - (3 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        rcases le_total t (13 / 8) with htL0 | htR0
        · exact bern1_2 t (3 / 2) (13 / 8) _ h0 htL0 50 (by norm_num) 32 12 5 (by push_cast; ring)
        · exact bern1_2 t (13 / 8) (7 / 4) _ htR0 h1 50 (by norm_num) 5 8 28 (by push_cast; ring)
      have hpos : 0 ≤ ((7 / 4) - t) * (77 / 50) + (t - (3 / 2)) * (141 / 100) - ((7 / 4) - (3 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (3 / 2) (7 / 4) _ h0 h1 50 (by norm_num) 608 1190 557 (by push_cast; ring)
      rw [show ((7 / 4) - (3 / 2)) * |3 - 6 * t + 2 * t ^ 2| = |((7 / 4) - (3 / 2)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (7 / 4) - (3 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((7 / 4) - t) * (7 / 50) + (t - (3 / 2)) * (9 / 100) + ((7 / 4) - (3 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (3 / 2) (7 / 4) _ h0 h1 300 (by norm_num) 72 876 1686 857 (by push_cast; ring)
      have hpos : 0 ≤ ((7 / 4) - t) * (7 / 50) + (t - (3 / 2)) * (9 / 100) - ((7 / 4) - (3 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (3 / 2) (7 / 4) _ h0 h1 300 (by norm_num) 1272 2676 1386 7 (by push_cast; ring)
      rw [show ((7 / 4) - (3 / 2)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((7 / 4) - (3 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (7 / 4) - (3 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_3_2 knot_7_4
    (fun t h0 h1 => by
      have hp : 0 ≤ ((7 / 4) - (3 / 2)) * (16487 / 10000) * (1 + (t - (3 / 2)) + (t - (3 / 2)) ^ 2 / 2 + (t - (3 / 2)) ^ 3 / 6 + (t - (3 / 2)) ^ 4 / 24) - t * (((7 / 4) - t) * (109 / 100) + (t - (3 / 2)) * (6 / 5)) := by
        exact bern1_4 t (3 / 2) (7 / 4) _ h0 h1 960000 (by norm_num) 841728 1810944 1858368 1914608 1041943 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv4 (t r0 r1 r2 : ℝ) (h0 : (7 / 4) ≤ t) (h1 : t ≤ 2)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (7 / 4) 2 (3 / 4) (141 / 100) (9 / 100) (6 / 5) 1 (26 / 25) (9 / 25) (267 / 200) (21169 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 0 (3 / 4) ((7 / 4) - 1) (21169 / 10000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (2 - t) * (141 / 100) + (t - (7 / 4)) * (26 / 25) + (2 - (7 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        rcases le_total t (15 / 8) with htL0 | htR0
        · exact bern1_2 t (7 / 4) (15 / 8) _ h0 htL0 50 (by norm_num) 28 8 5 (by push_cast; ring)
        · exact bern1_2 t (15 / 8) 2 _ htR0 h1 50 (by norm_num) 5 12 32 (by push_cast; ring)
      have hpos : 0 ≤ (2 - t) * (141 / 100) + (t - (7 / 4)) * (26 / 25) - (2 - (7 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (7 / 4) 2 _ h0 h1 50 (by norm_num) 557 990 408 (by push_cast; ring)
      rw [show (2 - (7 / 4)) * |3 - 6 * t + 2 * t ^ 2| = |(2 - (7 / 4)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 - (7 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (2 - t) * (9 / 100) + (t - (7 / 4)) * (9 / 25) + (2 - (7 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (7 / 4) 2 _ h0 h1 300 (by norm_num) 857 4992 7488 3328 (by push_cast; ring)
      have hpos : 0 ≤ (2 - t) * (9 / 100) + (t - (7 / 4)) * (9 / 25) - (2 - (7 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (7 / 4) 2 _ h0 h1 300 (by norm_num) 7 192 288 128 (by push_cast; ring)
      rw [show (2 - (7 / 4)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |(2 - (7 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 - (7 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_7_4 knot_2
    (fun t h0 h1 => by
      have hp : 0 ≤ (2 - (7 / 4)) * (21169 / 10000) * (1 + (t - (7 / 4)) + (t - (7 / 4)) ^ 2 / 2 + (t - (7 / 4)) ^ 3 / 6 + (t - (7 / 4)) ^ 4 / 24) - t * ((2 - t) * (6 / 5) + (t - (7 / 4)) * (267 / 200)) := by
        exact bern1_4 t (7 / 4) 2 _ h0 h1 960000 (by norm_num) 1038336 3721728 6926016 7178896 2957441 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv5 (t r0 r1 r2 : ℝ) (h0 : 2 ≤ t) (h1 : t ≤ (5 / 2))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine 2 (5 / 2) 1 (26 / 25) (9 / 25) (267 / 200) (3 / 2) (1 / 2) (23 / 25) (69 / 40) (13591 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 1 0 (2 - 1) (13591 / 5000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((5 / 2) - t) * (26 / 25) + (t - 2) * (1 / 2) + ((5 / 2) - 2) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 2 (5 / 2) _ h0 h1 25 (by norm_num) 2 27 50 (by push_cast; ring)
      have hpos : 0 ≤ ((5 / 2) - t) * (26 / 25) + (t - 2) * (1 / 2) - ((5 / 2) - 2) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 2 (5 / 2) _ h0 h1 25 (by norm_num) 102 127 0 (by push_cast; ring)
      rw [show ((5 / 2) - 2) * |3 - 6 * t + 2 * t ^ 2| = |((5 / 2) - 2) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (5 / 2) - 2 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((5 / 2) - t) * (9 / 25) + (t - 2) * (23 / 25) + ((5 / 2) - 2) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 2 (5 / 2) _ h0 h1 150 (by norm_num) 416 1884 2520 1027 (by push_cast; ring)
      have hpos : 0 ≤ ((5 / 2) - t) * (9 / 25) + (t - 2) * (23 / 25) - ((5 / 2) - 2) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 2 (5 / 2) _ h0 h1 150 (by norm_num) 16 84 120 77 (by push_cast; ring)
      rw [show ((5 / 2) - 2) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((5 / 2) - 2) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (5 / 2) - 2 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_2 knot_5_2
    (fun t h0 h1 => by
      have hp : 0 ≤ ((5 / 2) - 2) * (13591 / 5000) * (1 + (t - 2) + (t - 2) ^ 2 / 2 + (t - 2) ^ 3 / 6 + (t - 2) ^ 4 / 24) - t * (((5 / 2) - t) * (267 / 200) + (t - 2) * (69 / 40)) := by
        exact bern1_4 t 2 (5 / 2) _ h0 h1 240000 (by norm_num) 92544 200448 324048 525656 323103 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv6 (t r0 r1 r2 : ℝ) (h0 : (5 / 2) ≤ t) (h1 : t ≤ (13 / 4))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (5 / 2) (13 / 4) (3 / 2) (1 / 2) (23 / 25) (69 / 40) (9 / 4) (37 / 8) (53 / 50) (14 / 5) (2801 / 625)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 1 (1 / 2) ((5 / 2) - 1) (2801 / 625) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((13 / 4) - t) * (1 / 2) + (t - (5 / 2)) * (37 / 8) + ((13 / 4) - (5 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (5 / 2) (13 / 4) _ h0 h1 6 (by norm_num) 8 73 74 (by push_cast; ring)
      have hpos : 0 ≤ ((13 / 4) - t) * (1 / 2) + (t - (5 / 2)) * (37 / 8) - ((13 / 4) - (5 / 2)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (5 / 2) (13 / 4) _ h0 h1 2 (by norm_num) 0 3 0 (by push_cast; ring)
      rw [show ((13 / 4) - (5 / 2)) * |3 - 6 * t + 2 * t ^ 2| = |((13 / 4) - (5 / 2)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (13 / 4) - (5 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((13 / 4) - t) * (23 / 25) + (t - (5 / 2)) * (53 / 50) + ((13 / 4) - (5 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (5 / 2) (13 / 4) _ h0 h1 2700 (by norm_num) 8216 28020 30042 9563 (by push_cast; ring)
      have hpos : 0 ≤ ((13 / 4) - t) * (23 / 25) + (t - (5 / 2)) * (53 / 50) - ((13 / 4) - (5 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        rcases le_total t (23 / 8) with htL0 | htR0
        · exact bern1_3 t (5 / 2) (23 / 8) _ h0 htL0 2700 (by norm_num) 4928 6672 1260 191 (by push_cast; ring)
        · rcases le_total t (49 / 16) with htL1 | htR1
          · exact bern1_3 t (23 / 8) (49 / 16) _ htR0 htL1 2700 (by norm_num) 1528 1836 8538 8905 (by push_cast; ring)
          · exact bern1_3 t (49 / 16) (13 / 4) _ htR1 h1 2700 (by norm_num) 8905 44892 74544 39232 (by push_cast; ring)
      rw [show ((13 / 4) - (5 / 2)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((13 / 4) - (5 / 2)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (13 / 4) - (5 / 2) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_5_2 knot_13_4
    (fun t h0 h1 => by
      have hp : 0 ≤ ((13 / 4) - (5 / 2)) * (2801 / 625) * (1 + (t - (5 / 2)) + (t - (5 / 2)) ^ 2 / 2 + (t - (5 / 2)) ^ 3 / 6 + (t - (5 / 2)) ^ 4 / 24) - t * (((13 / 4) - t) * (69 / 40) + (t - (5 / 2)) * (14 / 5)) := by
        rcases le_total t (23 / 8) with htL0 | htR0
        · exact bern1_4 t (5 / 2) (23 / 8) _ h0 htL0 540000 (by norm_num) 3463168 7503360 4056576 262432 321675 (by push_cast; ring)
        · exact bern1_4 t (23 / 8) (13 / 4) _ htR0 h1 540000 (by norm_num) 321675 2310968 10202184 15867360 7730096 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv7 (t r0 r1 r2 : ℝ) (h0 : (13 / 4) ≤ t) (h1 : t ≤ 4)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine (13 / 4) 4 (9 / 4) (37 / 8) (53 / 50) (14 / 5) 3 11 (7 / 20) (9 / 2) (94877 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 2 (1 / 4) ((13 / 4) - 1) (94877 / 10000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (4 - t) * (37 / 8) + (t - (13 / 4)) * 11 + (4 - (13 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (13 / 4) 4 _ h0 h1 6 (by norm_num) 74 241 176 (by push_cast; ring)
      have hpos : 0 ≤ (4 - t) * (37 / 8) + (t - (13 / 4)) * 11 - (4 - (13 / 4)) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t (13 / 4) 4 _ h0 h1 2 (by norm_num) 0 3 0 (by push_cast; ring)
      rw [show (4 - (13 / 4)) * |3 - 6 * t + 2 * t ^ 2| = |(4 - (13 / 4)) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 - (13 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (4 - t) * (53 / 50) + (t - (13 / 4)) * (7 / 20) + (4 - (13 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (13 / 4) 4 _ h0 h1 2700 (by norm_num) 9563 23256 14448 80 (by push_cast; ring)
      have hpos : 0 ≤ (4 - t) * (53 / 50) + (t - (13 / 4)) * (7 / 20) - (4 - (13 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t (13 / 4) 4 _ h0 h1 2700 (by norm_num) 613 456 2448 3280 (by push_cast; ring)
      rw [show (4 - (13 / 4)) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |(4 - (13 / 4)) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 - (13 / 4) by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_13_4 knot_4
    (fun t h0 h1 => by
      have hp : 0 ≤ (4 - (13 / 4)) * (94877 / 10000) * (1 + (t - (13 / 4)) + (t - (13 / 4)) ^ 2 / 2 + (t - (13 / 4)) ^ 3 / 6 + (t - (13 / 4)) ^ 4 / 24) - t * ((4 - t) * (14 / 5) + (t - (13 / 4)) * (9 / 2)) := by
        exact bern1_4 t (13 / 4) 4 _ h0 h1 8640000 (by norm_num) 7940096 21331456 44890944 71210192 42272287 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv8 (t r0 r1 r2 : ℝ) (h0 : 4 ≤ t) (h1 : t ≤ 5)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine 4 5 3 11 (7 / 20) (9 / 2) 4 23 (17 / 3) 10 (40171 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 3 0 (4 - 1) (40171 / 2000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (5 - t) * 11 + (t - 4) * 23 + (5 - 4) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 4 5 _ h0 h1 1 (by norm_num) 22 66 46 (by push_cast; ring)
      have hpos : 0 ≤ (5 - t) * 11 + (t - 4) * 23 - (5 - 4) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 4 5 _ h0 h1 1 (by norm_num) 0 2 0 (by push_cast; ring)
      rw [show (5 - 4) * |3 - 6 * t + 2 * t ^ 2| = |(5 - 4) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 5 - 4 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (5 - t) * (7 / 20) + (t - 4) * (17 / 3) + (5 - 4) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 4 5 _ h0 h1 60 (by norm_num) 1 142 161 0 (by push_cast; ring)
      have hpos : 0 ≤ (5 - t) * (7 / 20) + (t - 4) * (17 / 3) - (5 - 4) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 4 5 _ h0 h1 60 (by norm_num) 41 622 1241 680 (by push_cast; ring)
      rw [show (5 - 4) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |(5 - 4) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 5 - 4 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_4 knot_5
    (fun t h0 h1 => by
      have hp : 0 ≤ (5 - 4) * (40171 / 2000) * (1 + (t - 4) + (t - 4) ^ 2 / 2 + (t - 4) ^ 3 / 6 + (t - 4) ^ 4 / 24) - t * ((5 - t) * (9 / 2) + (t - 4) * 10) := by
        rcases le_total t (9 / 2) with htL0 | htR0
        · exact bern1_4 t 4 (9 / 2) _ h0 htL0 48000 (by norm_num) 1601664 3943488 3092688 1082936 372243 (by push_cast; ring)
        · exact bern1_4 t (9 / 2) 5 _ htR0 h1 48000 (by norm_num) 372243 1895008 5528904 7343808 3377840 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv9 (t r0 r1 r2 : ℝ) (h0 : 5 ≤ t) (h1 : t ≤ 6)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine 5 6 4 23 (17 / 3) 10 5 39 17 (108 / 5) (545981 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 4 0 (5 - 1) (545981 / 10000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (6 - t) * 23 + (t - 5) * 39 + (6 - 5) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 5 6 _ h0 h1 1 (by norm_num) 46 122 78 (by push_cast; ring)
      have hpos : 0 ≤ (6 - t) * 23 + (t - 5) * 39 - (6 - 5) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 5 6 _ h0 h1 1 (by norm_num) 0 2 0 (by push_cast; ring)
      rw [show (6 - 5) * |3 - 6 * t + 2 * t ^ 2| = |(6 - 5) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 - 5 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ (6 - t) * (17 / 3) + (t - 5) * 17 + (6 - 5) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 5 6 _ h0 h1 3 (by norm_num) 0 10 11 0 (by push_cast; ring)
      have hpos : 0 ≤ (6 - t) * (17 / 3) + (t - 5) * 17 - (6 - 5) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 5 6 _ h0 h1 3 (by norm_num) 34 160 227 102 (by push_cast; ring)
      rw [show (6 - 5) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |(6 - 5) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 6 - 5 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_5 knot_6
    (fun t h0 h1 => by
      have hp : 0 ≤ (6 - 5) * (545981 / 10000) * (1 + (t - 5) + (t - 5) ^ 2 / 2 + (t - 5) ^ 3 / 6 + (t - 5) ^ 4 / 24) - t * ((6 - t) * 10 + (t - 5) * (108 / 5)) := by
        exact bern1_4 t 5 6 _ h0 h1 240000 (by norm_num) 1103544 1197720 739668 4484276 4384765 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

private lemma iv10 (t r0 r1 r2 : ℝ) (h0 : 6 ≤ t) (h1 : t ≤ (15 / 2))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1) (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|) (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  refine piece_affine 6 (15 / 2) 5 39 17 (108 / 5) (13 / 2) (141 / 2) (397 / 8) 68 (1484131 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (exp_lb_pos 5 0 (6 - 1) (1484131 / 10000) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (fun t h0 h1 => by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((15 / 2) - t) * 39 + (t - 6) * (141 / 2) + ((15 / 2) - 6) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 6 (15 / 2) _ h0 h1 1 (by norm_num) 52 143 94 (by push_cast; ring)
      have hpos : 0 ≤ ((15 / 2) - t) * 39 + (t - 6) * (141 / 2) - ((15 / 2) - 6) * (3 - 6 * t + 2 * t ^ 2) := by
        exact bern1_2 t 6 (15 / 2) _ h0 h1 1 (by norm_num) 0 3 0 (by push_cast; ring)
      rw [show ((15 / 2) - 6) * |3 - 6 * t + 2 * t ^ 2| = |((15 / 2) - 6) * (3 - 6 * t + 2 * t ^ 2)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (15 / 2) - 6 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (fun t h0 h1 => by
      have hneg : 0 ≤ ((15 / 2) - t) * 17 + (t - 6) * (397 / 8) + ((15 / 2) - 6) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 6 (15 / 2) _ h0 h1 2 (by norm_num) 0 9 10 0 (by push_cast; ring)
      have hpos : 0 ≤ ((15 / 2) - t) * 17 + (t - 6) * (397 / 8) - ((15 / 2) - 6) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) := by
        exact bern1_3 t 6 (15 / 2) _ h0 h1 18 (by norm_num) 272 1257 1770 794 (by push_cast; ring)
      rw [show ((15 / 2) - 6) * |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = |((15 / 2) - 6) * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3)| by rw [abs_mul, abs_of_pos (show (0 : ℝ) < (15 / 2) - 6 by norm_num)]]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    knot_6 knot_15_2
    (fun t h0 h1 => by
      have hp : 0 ≤ ((15 / 2) - 6) * (1484131 / 10000) * (1 + (t - 6) + (t - 6) ^ 2 / 2 + (t - 6) ^ 3 / 6 + (t - 6) ^ 4 / 24) - t * (((15 / 2) - t) * (108 / 5) + (t - 6) * 68) := by
        rcases le_total t (27 / 4) with htL0 | htR0
        · exact bern1_4 t 6 (27 / 4) _ h0 htL0 4320000 (by norm_num) 385292288 638202368 101360832 42998576 234619361 (by push_cast; ring)
        · exact bern1_4 t (27 / 4) (15 / 2) _ htR0 h1 4320000 (by norm_num) 234619361 1833956312 5474234040 6759077600 2924252048 (by push_cast; ring)
      linarith)
    t r0 r1 r2 h0 h1 hr0a hr0b hr1a hr1b hr2a hr2b

-- ### Part 3: Middle band, tail, and global real inequality

private lemma pmid4 (t r0 r1 r2 : ℝ) (h0 : (3 / 4 : ℝ) ≤ t) (h1 : t ≤ (5 / 4 : ℝ))
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1)
    (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  have hu : |1 - t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : |3 - 6 * t + 2 * t ^ 2| ≤ 11 / 8 := by
    have q1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hr : |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| ≤ 1 / 3 := by
    have hr_lo : 0 ≤ (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) + 1 / 3 := by
      have : (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) + 1 / 3 = (4 - t) * (t - 1) ^ 2 / 3 := by ring
      rw [this]
      have : 0 ≤ 4 - t := by linarith
      positivity
    have hr_hi : 0 ≤ 1 / 3 - (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) :=
      bern1_3 t (3 / 4) (5 / 4) _ h0 h1 24 (by norm_num) 115 399 393 117 (by push_cast; ring)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have hs1 : 0 ≤ 1 - r1 ^ 2 := by nlinarith
  have hmono : Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤
      Phi4 (1 / 4) (11 / 8) (1 / 3) r0 r1 r2 := by
    set C0 := (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * r0 * r1 * r2) +
        (1 - r0 ^ 2) * r0 ^ 2 * r1 ^ 3
    set Cu := 2 * (1 - r0 ^ 2) * (1 - r1 ^ 2) * r0 * r2 +
        (1 - r0 ^ 2) * |1 - 3 * r0 ^ 2| * r1 ^ 2
    set CQ := (1 - r0 ^ 2) * r0 ^ 2 * r1
    set CR := r0 ^ 4
    have hCu : 0 ≤ Cu := by positivity
    have hCQ : 0 ≤ CQ := by positivity
    have hCR : 0 ≤ CR := by positivity
    have hsplit : ∀ u Q R : ℝ, Phi4 u Q R r0 r1 r2 = C0 + Cu * u + CQ * Q + CR * R := by
      intro u Q R; simp only [Phi4, C0, Cu, CQ, CR]; ring
    rw [hsplit, hsplit (1 / 4)]
    linarith [mul_le_mul_of_nonneg_left hu hCu, mul_le_mul_of_nonneg_left hq hCQ,
              mul_le_mul_of_nonneg_left hr hCR]
  have hle1 : Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ 1 :=
    hmono.trans (knot_mid r0 r1 r2 hr0a hr0b hr1a hr1b hr2a hr2b)
  have ht : 0 ≤ t := by linarith
  have he : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left hle1 ht
    _ ≤ Real.exp (t - 1) := by linarith

private lemma pbig4 (t r0 r1 r2 : ℝ) (h0 : (15 / 2 : ℝ) ≤ t)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1)
    (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
  have hu : |1 - t| = t - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  have hq : |3 - 6 * t + 2 * t ^ 2| = 2 * t ^ 2 - 6 * t + 3 := by
    rw [abs_of_nonneg (by nlinarith)]; ring
  have hr : |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| = t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1 := by
    have hneg : 1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 ≤ 0 := by
      have y0 : 0 ≤ t - 15 / 2 := by linarith
      have : -(1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) =
          397 / 8 + 117 / 4 * (t - 15 / 2) + 11 / 2 * (t - 15 / 2) ^ 2 +
            (t - 15 / 2) ^ 3 / 3 := by ring
      nlinarith [pow_nonneg y0 2, pow_nonneg y0 3]
    rw [abs_of_nonpos hneg]; ring
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have hs1 : 0 ≤ 1 - r1 ^ 2 := by nlinarith
  have hs0_le : 1 - r0 ^ 2 ≤ 1 := by nlinarith
  have hs1_le : 1 - r1 ^ 2 ≤ 1 := by nlinarith
  have hr0_s0 : (1 - r0 ^ 2) * r0 ≤ 2 / 5 := by
    nlinarith [sq_nonneg (r0 - 577 / 1000), mul_nonneg hr0a (sq_nonneg (r0 - 577 / 1000))]
  have hs0_r02 : (1 - r0 ^ 2) * r0 ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (r0 ^ 2 - 1 / 2)]
  have hs0_abs : (1 - r0 ^ 2) * |1 - 3 * r0 ^ 2| ≤ 1 := by
    rcases le_total (r0 ^ 2) (1 / 3) with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg r0]
    · rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (r0 ^ 2 - 2 / 3)]
  have hQ0 : 0 ≤ 2 * t ^ 2 - 6 * t + 3 := by nlinarith
  have hR0 : 0 ≤ t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1 := by
    have y0 : 0 ≤ t - 15 / 2 := by linarith
    have : t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1 =
        397 / 8 + 117 / 4 * (t - 15 / 2) + 11 / 2 * (t - 15 / 2) ^ 2 +
          (t - 15 / 2) ^ 3 / 3 := by ring
    nlinarith [pow_nonneg y0 2, pow_nonneg y0 3]
  have h1 : (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (t - 1 + r1)) * r2) ≤
      1 + 4 / 5 * t := by
    have ha : (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2) ≤ 1 := by
      have h01 : (1 - r0 ^ 2) * (1 - r1 ^ 2) ≤ 1 := mul_le_one₀ hs0_le hs1 hs1_le
      have h2le : 1 - (1 - r1) * r2 ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hr1b) (sq_nonneg r2)]
      have hmul := mul_le_mul_of_nonneg_left h2le (mul_nonneg hs0 hs1)
      linarith
    have hb : (1 - r0 ^ 2) * (1 - r1 ^ 2) * (2 * (r0 * (t - 1 + r1)) * r2) ≤ 4 / 5 * t := by
      have htr : t - 1 + r1 ≤ t := by linarith
      have ht0 : 0 ≤ t - 1 + r1 := by linarith
      have hmul1 : (1 - r0 ^ 2) * r0 * (t - 1 + r1) ≤ 2 / 5 * t :=
        mul_le_mul hr0_s0 htr ht0 (by norm_num)
      have hmul2 : (1 - r1 ^ 2) * r2 ≤ 1 := mul_le_one₀ hs1_le hr2a hr2b
      have hnn2 : 0 ≤ (1 - r1 ^ 2) * r2 := mul_nonneg hs1 hr2a
      have hprod := mul_le_mul hmul1 hmul2 hnn2 (by positivity)
      have heq : (1 - r0 ^ 2) * (1 - r1 ^ 2) * (2 * (r0 * (t - 1 + r1)) * r2) =
          2 * ((1 - r0 ^ 2) * r0 * (t - 1 + r1) * ((1 - r1 ^ 2) * r2)) := by ring
      linarith
    have hsplit : (1 - r0 ^ 2) * (1 - r1 ^ 2) *
        (1 - (1 - r1) * r2 ^ 2 + 2 * (r0 * (t - 1 + r1)) * r2) =
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - (1 - r1) * r2 ^ 2) +
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (2 * (r0 * (t - 1 + r1)) * r2) := by ring
    linarith
  have h2 : (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3 + (t - 1) * |1 - 3 * r0 ^ 2| * r1 ^ 2 +
      (2 * t ^ 2 - 6 * t + 3) * r0 ^ 2 * r1) ≤
      1 / 4 + (t - 1) + (2 * t ^ 2 - 6 * t + 3) / 4 := by
    have ha : (1 - r0 ^ 2) * r0 ^ 2 * r1 ^ 3 ≤ 1 / 4 := by
      have hpow : r1 ^ 3 ≤ 1 := pow_le_one₀ hr1a hr1b
      have hmul := mul_le_mul hs0_r02 hpow (pow_nonneg hr1a 3) (by norm_num)
      linarith
    have hb : (1 - r0 ^ 2) * ((t - 1) * |1 - 3 * r0 ^ 2| * r1 ^ 2) ≤ t - 1 := by
      have hpow : r1 ^ 2 ≤ 1 := by nlinarith
      have hstep : (1 - r0 ^ 2) * |1 - 3 * r0 ^ 2| * r1 ^ 2 ≤ 1 :=
        mul_le_one₀ hs0_abs (sq_nonneg r1) hpow
      have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ t - 1 by linarith)
      have heq : (1 - r0 ^ 2) * ((t - 1) * |1 - 3 * r0 ^ 2| * r1 ^ 2) =
          (t - 1) * ((1 - r0 ^ 2) * |1 - 3 * r0 ^ 2| * r1 ^ 2) := by ring
      linarith
    have hc : (1 - r0 ^ 2) * ((2 * t ^ 2 - 6 * t + 3) * r0 ^ 2 * r1) ≤
        (2 * t ^ 2 - 6 * t + 3) / 4 := by
      have hstep : (1 - r0 ^ 2) * r0 ^ 2 * r1 ≤ 1 / 4 := by
        have hmul := mul_le_mul hs0_r02 hr1b hr1a (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep hQ0
      have heq : (1 - r0 ^ 2) * ((2 * t ^ 2 - 6 * t + 3) * r0 ^ 2 * r1) =
          (2 * t ^ 2 - 6 * t + 3) * ((1 - r0 ^ 2) * r0 ^ 2 * r1) := by ring
      linarith
    have hsplit : (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3 + (t - 1) * |1 - 3 * r0 ^ 2| * r1 ^ 2 +
        (2 * t ^ 2 - 6 * t + 3) * r0 ^ 2 * r1) =
        (1 - r0 ^ 2) * r0 ^ 2 * r1 ^ 3 +
        (1 - r0 ^ 2) * ((t - 1) * |1 - 3 * r0 ^ 2| * r1 ^ 2) +
        (1 - r0 ^ 2) * ((2 * t ^ 2 - 6 * t + 3) * r0 ^ 2 * r1) := by ring
    linarith
  have h3 : (t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1) * r0 ^ 4 ≤ t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1 := by
    have hpow : r0 ^ 4 ≤ 1 := pow_le_one₀ hr0a hr0b
    have hmul := mul_le_mul_of_nonneg_left hpow hR0
    linarith
  have hphi : Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤
      1 / 4 + 9 / 5 * t + (2 * t ^ 2 - 6 * t + 3) / 4 + (t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1) := by
    simp only [Phi4]; rw [hu, hq, hr]; linarith
  have h664 : (664 : ℝ) ≤ Real.exp (13 / 2) :=
    exp_lb_pos 6 (1 / 2) (13 / 2) 664 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  set y := t - 15 / 2 with hy_def
  have hy0 : 0 ≤ y := by linarith
  have hexp_y : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy0 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    push_cast at hsum
    linarith
  have hpoly : t * (1 / 4 + 9 / 5 * t + (2 * t ^ 2 - 6 * t + 3) / 4 +
      (t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1)) ≤
      664 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) := by
    have hdiff : 664 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) -
        t * (1 / 4 + 9 / 5 * t + (2 * t ^ 2 - 6 * t + 3) / 4 +
          (t ^ 3 / 3 - 2 * t ^ 2 + 3 * t - 1)) =
        113 / 2 + 2441 / 8 * y + 4999 / 20 * y ^ 2 + 613 / 6 * y ^ 3 + 82 / 3 * y ^ 4 := by
      rw [hy_def]; ring
    have hnn : 0 ≤ 113 / 2 + 2441 / 8 * y + 4999 / 20 * y ^ 2 + 613 / 6 * y ^ 3 +
        82 / 3 * y ^ 4 := by positivity
    linarith
  have hexp : 664 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ≤ Real.exp (t - 1) := by
    rw [show t - 1 = 13 / 2 + y by rw [hy_def]; ring, Real.exp_add]
    exact mul_le_mul h664 hexp_y (by positivity) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hphi (by linarith)).trans (hpoly.trans hexp)

private lemma real4 (t r0 r1 r2 : ℝ) (ht : 0 < t)
    (hr0a : 0 ≤ r0) (hr0b : r0 ≤ 1) (hr1a : 0 ≤ r1) (hr1b : r1 ≤ 1)
    (hr2a : 0 ≤ r2) (hr2b : r2 ≤ 1) :
    Real.exp (-t) * (2 * t) *
      Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
        (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ 2 / Real.exp 1 := by
  have hmain : t * Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
      (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 ≤ Real.exp (t - 1) := by
    rcases le_or_gt t (1 / 2 : ℝ) with h | h
    · exact iv0 t r0 r1 r2 (by linarith) h hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (3 / 4 : ℝ) with h1 | h1
    · exact iv1 t r0 r1 r2 (by linarith) h1 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (5 / 4 : ℝ) with h2 | h2
    · exact pmid4 t r0 r1 r2 (by linarith) h2 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (3 / 2 : ℝ) with h3 | h3
    · exact iv2 t r0 r1 r2 (by linarith) h3 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (7 / 4 : ℝ) with h4 | h4
    · exact iv3 t r0 r1 r2 (by linarith) h4 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (2 : ℝ) with h5 | h5
    · exact iv4 t r0 r1 r2 (by linarith) h5 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (5 / 2 : ℝ) with h6 | h6
    · exact iv5 t r0 r1 r2 (by linarith) h6 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (13 / 4 : ℝ) with h7 | h7
    · exact iv6 t r0 r1 r2 (by linarith) h7 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (4 : ℝ) with h8 | h8
    · exact iv7 t r0 r1 r2 (by linarith) h8 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (5 : ℝ) with h9 | h9
    · exact iv8 t r0 r1 r2 (by linarith) h9 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (6 : ℝ) with h10 | h10
    · exact iv9 t r0 r1 r2 (by linarith) h10 hr0a hr0b hr1a hr1b hr2a hr2b
    rcases le_or_gt t (15 / 2 : ℝ) with h11 | h11
    · exact iv10 t r0 r1 r2 (by linarith) h11 hr0a hr0b hr1a hr1b hr2a hr2b
    exact pbig4 t r0 r1 r2 (by linarith) hr0a hr0b hr1a hr1b hr2a hr2b
  have hm : Real.exp (-t) * Real.exp (t - 1) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hE : 2 / Real.exp 1 = 2 * Real.exp (-1) := by rw [Real.exp_neg]; ring
  rw [hE, ← hm]
  nlinarith [mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-t)).le]

-- ### Part 4: Complex analysis, 3-step Schur algorithm, and 4th derivative bound

private lemma dmul3 {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) :
    deriv (deriv (deriv (fun z => u z * v z))) 0 =
      deriv (deriv (deriv u)) 0 * v 0 + 3 * (deriv (deriv u) 0 * deriv v 0) +
      3 * (deriv u 0 * deriv (deriv v) 0) + u 0 * deriv (deriv (deriv v)) 0 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu1 := hu.deriv isOpen_ball
  have hv1 := hv.deriv isOpen_ball
  have h1 : Set.EqOn (deriv (fun z => u z * v z))
      (fun z => deriv u z * v z + u z * deriv v z) (ball 0 1) := dmul hu hv
  have h2 : Set.EqOn (deriv (deriv (fun z => u z * v z)))
      (fun z => deriv (deriv u) z * v z + deriv u z * deriv v z +
        (deriv u z * deriv v z + u z * deriv (deriv v) z)) (ball 0 1) := by
    intro z hz
    rw [dcongr h1 hz]
    exact (((dat hu1 hz).hasDerivAt.mul (dat hv hz).hasDerivAt).add
      ((dat hu hz).hasDerivAt.mul (dat hv1 hz).hasDerivAt)).deriv
  rw [dcongr h2 m0]
  have hu2 := hu1.deriv isOpen_ball
  have hv2 := hv1.deriv isOpen_ball
  have hA := ((dat hu2 m0).hasDerivAt.mul (dat hv m0).hasDerivAt).add
    ((dat hu1 m0).hasDerivAt.mul (dat hv1 m0).hasDerivAt)
  have hB := ((dat hu1 m0).hasDerivAt.mul (dat hv1 m0).hasDerivAt).add
    ((dat hu m0).hasDerivAt.mul (dat hv2 m0).hasDerivAt)
  have hAB : HasDerivAt
      (fun z => deriv (deriv u) z * v z + deriv u z * deriv v z +
        (deriv u z * deriv v z + u z * deriv (deriv v) z))
      (deriv (deriv (deriv u)) 0 * v 0 + deriv (deriv u) 0 * deriv v 0 +
        (deriv (deriv u) 0 * deriv v 0 + deriv u 0 * deriv (deriv v) 0) +
        (deriv (deriv u) 0 * deriv v 0 + deriv u 0 * deriv (deriv v) 0 +
        (deriv u 0 * deriv (deriv v) 0 + u 0 * deriv (deriv (deriv v)) 0))) 0 :=
    hA.add hB
  rw [hAB.deriv]; ring

private lemma mob_disk_strict (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c w : ℂ) (hc : ‖c‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 2 * ρ / (1 + ρ ^ 2) := by
  have hρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have hd : 1 - starRingEnd ℂ c * w ≠ 0 := by
    intro h
    have h1 : starRingEnd ℂ c * w = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_conj, norm_one] at h2
    nlinarith [norm_nonneg c, norm_nonneg w]
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hd) hρ2]
  have hid : ‖1 - starRingEnd ℂ c * w‖ ^ 2 - ‖w - c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hden_ub : ‖1 - starRingEnd ℂ c * w‖ ≤ 1 + ρ ^ 2 := by
    calc ‖1 - starRingEnd ℂ c * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ c * w‖ := norm_sub_le _ _
      _ = 1 + ‖c‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + ρ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg w]
  have hden_sq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 ≤ (1 + ρ ^ 2) ^ 2 := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ c * w)]
  have hprod : (1 - ρ ^ 2) ^ 2 ≤ (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have hc2 : 1 - ρ ^ 2 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have hw2 : 1 - ρ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1r : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    nlinarith [mul_le_mul hc2 hw2 h1r (by linarith)]
  have key : (‖w - c‖ * (1 + ρ ^ 2)) ^ 2 ≤ (2 * ρ * ‖1 - starRingEnd ℂ c * w‖) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg (1 + ρ ^ 2)),
               mul_le_mul_of_nonneg_left hden_sq (sq_nonneg (1 - ρ ^ 2))]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

private lemma schur_step_strict (G : ℂ → ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ ρ) :
    ∃ K : ℂ → ℂ, DifferentiableOn ℂ K (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖K z‖ ≤ 2 * ρ / (1 + ρ ^ 2)) ∧
      deriv G 0 = K 0 * (1 - starRingEnd ℂ (G 0) * G 0) ∧
      deriv (deriv G) 0 = 2 * (deriv K 0 * (1 - starRingEnd ℂ (G 0) * G 0) -
        K 0 * (starRingEnd ℂ (G 0) * deriv G 0)) ∧
      deriv (deriv (deriv G)) 0 = 3 * (deriv (deriv K) 0 * (1 - starRingEnd ℂ (G 0) * G 0) -
        2 * (deriv K 0 * (starRingEnd ℂ (G 0) * deriv G 0)) -
        K 0 * (starRingEnd ℂ (G 0) * deriv (deriv G) 0)) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨β, hβ⟩ : ∃ β, β = G 0 := ⟨_, rfl⟩
  have hβρ : ‖β‖ ≤ ρ := by rw [hβ]; exact hb 0 m0
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ β * G z ≠ 0 := by
    intro z hz h
    have h1 : starRingEnd ℂ β * G z = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_conj, norm_one] at h2
    nlinarith [hb z hz, norm_nonneg (G z), norm_nonneg β]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun z => 1 - starRingEnd ℂ β * G z := ⟨_, rfl⟩
  have hQd : DifferentiableOn ℂ Q (ball 0 1) := by
    rw [hQ]; exact (hG.const_mul _).const_sub 1
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun z => (G z - β) / Q z := ⟨_, rfl⟩
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    rw [hH]; exact (hG.sub_const β).div hQd (fun z hz => by rw [hQ]; exact hden z hz)
  have hH0 : H 0 = 0 := by
    rw [hH]; show (G 0 - β) / Q 0 = 0; rw [← hβ, sub_self, zero_div]
  have hmaps : Set.MapsTo H (ball 0 1) (closedBall (H 0) (2 * ρ / (1 + ρ ^ 2))) := by
    intro z hz
    rw [hH0, mem_closedBall, dist_zero_right, hH, hQ]
    exact mob_disk_strict ρ hρ0 hρ1 β (G z) hβρ (hb z hz)
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = dslope H 0 := ⟨_, rfl⟩
  have hKd : DifferentiableOn ℂ K (ball 0 1) := by
    rw [hK]; exact (Complex.differentiableOn_dslope hD).2 hHd
  have hKb : ∀ z ∈ ball (0 : ℂ) 1, ‖K z‖ ≤ 2 * ρ / (1 + ρ ^ 2) := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hHd hmaps hz
    rw [hK]; simpa using this
  have hHK : ∀ z, H z = z * K z := by
    intro z
    have := sub_smul_dslope H 0 z
    rw [hH0, sub_zero, sub_zero, smul_eq_mul, ← hK] at this
    exact this.symm
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => K z * Q z := ⟨_, rfl⟩
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hKd.mul hQd
  have hid : Set.EqOn (fun z => G z - β) (fun z => z * P z) (ball (0 : ℂ) 1) := by
    intro z hz
    have h1 : (G z - β) / Q z = z * K z := by rw [← hHK z, hH]
    show G z - β = z * P z
    rw [hP, ← mul_assoc, ← h1, div_mul_cancel₀ _ (by rw [hQ]; exact hden z hz)]
  have d1 := zbase hPd hid
  have d2 := zstep 1 hPd d1
  have d3 := zstep (1 + 1) (hPd.deriv isOpen_ball) d2
  have eG : deriv (fun z => G z - β) = deriv G := by funext z; exact deriv_sub_const β
  rw [eG] at d1 d2 d3
  have hG1 : deriv G 0 = P 0 := by have := d1 m0; simp at this; exact this
  have hG2 : deriv (deriv G) 0 = 2 * deriv P 0 := by
    have := d2 m0; simp at this; rw [this]; ring
  have hG3 : deriv (deriv (deriv G)) 0 = 3 * deriv (deriv P) 0 := by
    have := d3 m0; simp at this; rw [this]; ring
  have hQ0 : Q 0 = 1 - starRingEnd ℂ β * β := by rw [hQ, hβ]
  have hQ1_eq : Set.EqOn (deriv Q) (fun z => -(starRingEnd ℂ β * deriv G z)) (ball 0 1) := by
    intro z hz
    rw [hQ]
    exact (((dat hG hz).hasDerivAt.const_mul _).const_sub 1).deriv
  have hQ1 : deriv Q 0 = -(starRingEnd ℂ β * deriv G 0) := hQ1_eq m0
  have hQ2 : deriv (deriv Q) 0 = -(starRingEnd ℂ β * deriv (deriv G) 0) := by
    rw [dcongr hQ1_eq m0]
    exact (((dat (hG.deriv isOpen_ball) m0).hasDerivAt.const_mul _).neg).deriv
  have hP0 : P 0 = K 0 * (1 - starRingEnd ℂ β * β) := by
    rw [hP]; show K 0 * Q 0 = _; rw [hQ0]
  have hP1 : deriv P 0 = deriv K 0 * (1 - starRingEnd ℂ β * β) -
      K 0 * (starRingEnd ℂ β * deriv G 0) := by
    rw [hP, dmul hKd hQd m0]; beta_reduce; rw [hQ0, hQ1]; ring
  have hP2 : deriv (deriv P) 0 = deriv (deriv K) 0 * (1 - starRingEnd ℂ β * β) -
      2 * (deriv K 0 * (starRingEnd ℂ β * deriv G 0)) -
      K 0 * (starRingEnd ℂ β * deriv (deriv G) 0) := by
    rw [hP, dmul2 hKd hQd, hQ0, hQ1, hQ2]; ring
  refine ⟨K, hKd, hKb, ?_, ?_, ?_⟩
  · rw [← hβ, hG1, hP0]
  · rw [← hβ, hG2, hP1]
  · rw [← hβ, hG3, hP2]

private lemma schur4_strict (G : ℂ → ℂ) (ρ t : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : 0 < t)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ ρ) :
    Real.exp (-t) * (2 * t) *
      ‖deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
        ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
        ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
        ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hρ_step : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 ≤ 2 * r / (1 + r ^ 2) ∧ 2 * r / (1 + r ^ 2) < 1 := by
    intro r hr0 hr1
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (1 - r)]
  obtain ⟨G1, hG1d, hG1b, hd1, hd2, hd3⟩ := schur_step_strict G ρ hρ0 hρ1 hG hb
  obtain ⟨hρ1a, hρ1b⟩ := hρ_step ρ hρ0 hρ1
  obtain ⟨G2, hG2d, hG2b, hd1_1, hd1_2, _⟩ := schur_step_strict G1 _ hρ1a hρ1b hG1d hG1b
  obtain ⟨hρ2a, hρ2b⟩ := hρ_step _ hρ1a hρ1b
  obtain ⟨G3, _, hG3b, hd2_1, _, _⟩ := schur_step_strict G2 _ hρ2a hρ2b hG2d hG2b
  obtain ⟨_, hρ3b⟩ := hρ_step _ hρ2a hρ2b
  set u0 := G 0
  set u1 := G1 0
  set u2 := G2 0
  set u3 := G3 0
  have hu0_le : ‖u0‖ ≤ 1 := (hb 0 m0).trans hρ1.le
  have hu1_le : ‖u1‖ ≤ 1 := (hG1b 0 m0).trans hρ1b.le
  have hu2_le : ‖u2‖ ≤ 1 := (hG2b 0 m0).trans hρ2b.le
  have hu3_le : ‖u3‖ ≤ 1 := (hG3b 0 m0).trans hρ3b.le
  have hconj_mul : ∀ u : ℂ, starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hid : deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
      ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
      ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
      ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4 =
      (((1 - ‖u0‖ ^ 2) * (1 - ‖u1‖ ^ 2) * (1 - ‖u2‖ ^ 2) : ℝ) : ℂ) * u3 +
      (((1 - ‖u0‖ ^ 2) * (1 - ‖u1‖ ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2) +
      (((1 - ‖u0‖ ^ 2) * (1 - ‖u1‖ ^ 2) : ℝ) : ℂ) *
        (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2) +
      (((1 - ‖u0‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3) +
      (((1 - ‖u0‖ ^ 2) * (1 - t) * (1 - 3 * ‖u0‖ ^ 2) : ℝ) : ℂ) * u1 ^ 2 +
      (((1 - ‖u0‖ ^ 2) * (3 - 6 * t + 2 * t ^ 2) : ℝ) : ℂ) * (u0 ^ 2 * u1) +
      ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * u0 ^ 4 := by
    rw [hd3, hd2, hd1, hd1_2, hd1_1, hd2_1]
    have c0 := hconj_mul u0
    have c1 := hconj_mul u1
    have c2 := hconj_mul u2
    push_cast at c0 c1 c2 ⊢
    rw [← c0, ← c1, ← c2]
    ring
  set r0 := ‖u0‖
  set r1 := ‖u1‖
  set r2 := ‖u2‖
  have hr0a : 0 ≤ r0 := norm_nonneg u0
  have hr1a : 0 ≤ r1 := norm_nonneg u1
  have hr2a : 0 ≤ r2 := norm_nonneg u2
  have hs0 : 0 ≤ 1 - r0 ^ 2 := by nlinarith
  have hs1 : 0 ≤ 1 - r1 ^ 2 := by nlinarith
  have hs2 : 0 ≤ 1 - r2 ^ 2 := by nlinarith
  have htri : ‖deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
      ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
      ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
      ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4‖ ≤
      Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
        (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 := by
    rw [hid]
    have t1 : ‖(((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3‖ ≤
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hu3_le
    have t2 : ‖(((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2)‖ =
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (r1 * r2 ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_mul, norm_neg, Complex.norm_conj, norm_pow]
    have t3 : ‖(((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
        (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2)‖ ≤
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (2 * (r0 * (|1 - t| + r1)) * r2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hmid : ‖((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1‖ ≤ r0 * (|1 - t| + r1) := by
        calc _ ≤ ‖((1 - t : ℝ) : ℂ) * u0‖ + ‖starRingEnd ℂ u0 * u1‖ := norm_sub_le _ _
          _ = |1 - t| * r0 + r0 * r1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj]
          _ = r0 * (|1 - t| + r1) := by ring
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2)) hr2a)
        (mul_nonneg hs0 hs1)]
    have t4 : ‖(((1 - r0 ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3)‖ =
        (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0,
          norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    have t5 : ‖(((1 - r0 ^ 2) * (1 - t) * (1 - 3 * r0 ^ 2) : ℝ) : ℂ) * u1 ^ 2‖ =
        (1 - r0 ^ 2) * (|1 - t| * |1 - 3 * r0 ^ 2| * r1 ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          abs_mul, abs_mul, abs_of_nonneg hs0]; ring
    have t6 : ‖(((1 - r0 ^ 2) * (3 - 6 * t + 2 * t ^ 2) : ℝ) : ℂ) * (u0 ^ 2 * u1)‖ =
        (1 - r0 ^ 2) * (|3 - 6 * t + 2 * t ^ 2| * r0 ^ 2 * r1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0,
          norm_mul, norm_pow]; ring
    have t7 : ‖((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * u0 ^ 4‖ =
        |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| * r0 ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hsum := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3 +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2) +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
         (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2) +
       (((1 - r0 ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3) +
       (((1 - r0 ^ 2) * (1 - t) * (1 - 3 * r0 ^ 2) : ℝ) : ℂ) * u1 ^ 2 +
       (((1 - r0 ^ 2) * (3 - 6 * t + 2 * t ^ 2) : ℝ) : ℂ) * (u0 ^ 2 * u1))
      (((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * u0 ^ 4)
    have h6 := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3 +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2) +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
         (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2) +
       (((1 - r0 ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3) +
       (((1 - r0 ^ 2) * (1 - t) * (1 - 3 * r0 ^ 2) : ℝ) : ℂ) * u1 ^ 2)
      ((((1 - r0 ^ 2) * (3 - 6 * t + 2 * t ^ 2) : ℝ) : ℂ) * (u0 ^ 2 * u1))
    have h5 := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3 +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2) +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
         (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2) +
       (((1 - r0 ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3))
      ((((1 - r0 ^ 2) * (1 - t) * (1 - 3 * r0 ^ 2) : ℝ) : ℂ) * u1 ^ 2)
    have h4 := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3 +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2) +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
         (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2))
      ((((1 - r0 ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ u0 ^ 2 * u1 ^ 3))
    have h3 := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3 +
       (((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2))
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) *
        (2 * (((1 - t : ℝ) : ℂ) * u0 - starRingEnd ℂ u0 * u1) * u2))
    have h2 := norm_add_le
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) : ℝ) : ℂ) * u3)
      ((((1 - r0 ^ 2) * (1 - r1 ^ 2) : ℝ) : ℂ) * (-(starRingEnd ℂ u1) * u2 ^ 2))
    have hphi_eq : (1 - r0 ^ 2) * (1 - r1 ^ 2) * (1 - r2 ^ 2) +
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (r1 * r2 ^ 2) +
        (1 - r0 ^ 2) * (1 - r1 ^ 2) * (2 * (r0 * (|1 - t| + r1)) * r2) +
        (1 - r0 ^ 2) * (r0 ^ 2 * r1 ^ 3) +
        (1 - r0 ^ 2) * (|1 - t| * |1 - 3 * r0 ^ 2| * r1 ^ 2) +
        (1 - r0 ^ 2) * (|3 - 6 * t + 2 * t ^ 2| * r0 ^ 2 * r1) +
        |1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3| * r0 ^ 4 =
        Phi4 (|1 - t|) (|3 - 6 * t + 2 * t ^ 2|)
          (|1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3|) r0 r1 r2 := by
      simp only [Phi4]; ring
    linarith
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans
    (real4 t r0 r1 r2 ht hr0a hu0_le hr1a hu1_le hr2a hu2_le)

private lemma schur4 (G : ℂ → ℂ) (t : ℝ) (ht : 0 < t)
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1) :
    Real.exp (-t) * (2 * t) *
      ‖deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
        ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
        ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
        ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4‖ ≤ 2 / Real.exp 1 := by
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      (fun r : ℝ => Real.exp (-t) * (2 * t) *
        ‖((r : ℂ) * deriv (deriv (deriv G)) 0) / 6 +
          ((1 - t : ℝ) : ℂ) * ((r : ℂ) * deriv G 0) ^ 2 +
          ((2 * (1 - t) : ℝ) : ℂ) * ((r : ℂ) * G 0) * (((r : ℂ) * deriv (deriv G) 0) / 2) +
          ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * ((r : ℂ) * G 0) ^ 2 * ((r : ℂ) * deriv G 0) +
          ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * ((r : ℂ) * G 0) ^ 4‖) r ≤
      (fun _ : ℝ => 2 / Real.exp 1) r := by
    intro r hr0 hr1
    obtain ⟨Gr, hGr⟩ : ∃ Gr : ℂ → ℂ, Gr = fun z => (r : ℂ) * G z := ⟨_, rfl⟩
    have h1 : DifferentiableOn ℂ Gr (ball 0 1) := by rw [hGr]; exact hG.const_mul _
    have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖Gr z‖ ≤ r := by
      intro z hz
      rw [hGr]
      show ‖(r : ℂ) * G z‖ ≤ r
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [hb z hz, norm_nonneg (G z)]
    have e0 : Gr 0 = (r : ℂ) * G 0 := by rw [hGr]
    have e1 : deriv Gr = fun z => (r : ℂ) * deriv G z := by
      rw [hGr]; exact deriv_const_mul_field' _
    have e2 : deriv (deriv Gr) = fun z => (r : ℂ) * deriv (deriv G) z := by
      rw [e1]; exact deriv_const_mul_field' _
    have e3 : deriv (deriv (deriv Gr)) = fun z => (r : ℂ) * deriv (deriv (deriv G)) z := by
      rw [e2]; exact deriv_const_mul_field' _
    have hsc := schur4_strict Gr r t hr0.le hr1 ht h1 h2
    rw [e3, e2, e1, e0] at hsc
    exact hsc
  have hlim := lim_one _ _ (by fun_prop) continuous_const key
  simpa only [Complex.ofReal_one, one_mul] using hlim

private theorem krzyz_four_strict (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 4 g 0 / 24‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  obtain ⟨a, ha_def⟩ : ∃ a, a = L 0 := ⟨_, rfl⟩
  have hare : a.re = Real.log ‖g 0‖ := by rw [ha_def, hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = a + starRingEnd ℂ a := ⟨_, rfl⟩
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun z => (L z - a) / (L z + starRingEnd ℂ a) :=
    ⟨_, rfl⟩
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    rw [hFdef]
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by
    rw [hFdef]; show (L 0 - a) / _ = 0; rw [← ha_def, sub_self, zero_div]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right, hFdef]
    exact mobius_le a (L z) ha (hre z hz)
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = dslope F 0 := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    rw [hGdef]; exact (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    rw [hGdef]; simpa using this
  have hFG : ∀ z, F z = z * G z := by
    intro z
    have := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul, ← hGdef] at this
    exact this.symm
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  obtain ⟨M, hM⟩ : ∃ M : ℂ → ℂ, M = fun z => L z - a := ⟨_, rfl⟩
  have hMd : DifferentiableOn ℂ M (ball 0 1) := by rw [hM]; exact hLd.sub_const a
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun z => G z * (M z + σ) := ⟨_, rfl⟩
  have hNd : DifferentiableOn ℂ (fun z => M z + σ) (ball 0 1) := hMd.add_const σ
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by rw [hP]; exact hGd.mul hNd
  have hid : Set.EqOn M (fun z => z * P z) (ball (0 : ℂ) 1) := by
    intro z hz
    have h1 := hFG z
    rw [hFdef] at h1
    have e : L z - a + σ = L z + starRingEnd ℂ a := by rw [hσ]; ring
    show M z = z * P z
    rw [hP, hM]
    show L z - a = z * (G z * (L z - a + σ))
    rw [e, ← mul_assoc, ← h1, div_mul_cancel₀ _ (hden z hz)]
  have d1 := zbase hPd hid
  have d2 := zstep 1 hPd d1
  have d3 := zstep (1 + 1) (hPd.deriv isOpen_ball) d2
  have d4 := zstep (1 + 1 + 1) ((hPd.deriv isOpen_ball).deriv isOpen_ball) d3
  have eM : deriv M = deriv L := by rw [hM]; funext z; exact deriv_sub_const a
  have eN : deriv (fun z => M z + σ) = deriv M := by funext z; exact deriv_add_const σ
  rw [eM] at d1 d2 d3 d4 eN
  have hM0 : M 0 = 0 := by rw [hM]; show L 0 - a = 0; rw [← ha_def, sub_self]
  have l1 : deriv L 0 = P 0 := by have := d1 m0; simp at this; exact this
  have l2 : deriv (deriv L) 0 = 2 * deriv P 0 := by
    have := d2 m0; simp at this; rw [this]; ring
  have l3 : deriv (deriv (deriv L)) 0 = 3 * deriv (deriv P) 0 := by
    have := d3 m0; simp at this; rw [this]; ring
  have l4 : deriv (deriv (deriv (deriv L))) 0 = 4 * deriv (deriv (deriv P)) 0 := by
    have := d4 m0; simp at this; rw [this]; ring
  have p0 : P 0 = G 0 * σ := by rw [hP]; simp [hM0]
  have p1 : deriv P 0 = deriv G 0 * σ + G 0 * deriv L 0 := by
    rw [hP, dmul hGd hNd m0, eN]; beta_reduce; rw [hM0, zero_add]
  have p2 : deriv (deriv P) 0 = deriv (deriv G) 0 * σ + 2 * (deriv G 0 * deriv L 0) +
      G 0 * deriv (deriv L) 0 := by
    rw [hP, dmul2 hGd hNd, eN, hM0, zero_add]
  have p3 : deriv (deriv (deriv P)) 0 = deriv (deriv (deriv G)) 0 * σ +
      3 * (deriv (deriv G) 0 * deriv L 0) + 3 * (deriv G 0 * deriv (deriv L) 0) +
      G 0 * deriv (deriv (deriv L)) 0 := by
    rw [hP, dmul3 hGd hNd, eN, hM0, zero_add]
  have hgexp : Set.EqOn g (fun z => Complex.exp (L z)) (ball (0 : ℂ) 1) := fun z hz => hexp z hz
  have hL1d := hLd.deriv isOpen_ball
  have g1 : Set.EqOn (deriv g) (fun z => g z * deriv L z) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [dcongr hgexp hz, ((dat hLd hz).hasDerivAt.cexp).deriv, ← hexp z hz]
  have g2 : deriv (deriv g) 0 = deriv g 0 * deriv L 0 + g 0 * deriv (deriv L) 0 := by
    rw [dcongr g1 m0, dmul hg hL1d m0]
  have g3 : deriv (deriv (deriv g)) 0 = deriv (deriv g) 0 * deriv L 0 +
      2 * (deriv g 0 * deriv (deriv L) 0) + g 0 * deriv (deriv (deriv L)) 0 := by
    rw [dcongr (dcongr g1) m0, dmul2 hg hL1d]
  have g4 : deriv (deriv (deriv (deriv g))) 0 = deriv (deriv (deriv g)) 0 * deriv L 0 +
      3 * (deriv (deriv g) 0 * deriv (deriv L) 0) +
      3 * (deriv g 0 * deriv (deriv (deriv L)) 0) +
      g 0 * deriv (deriv (deriv (deriv L))) 0 := by
    rw [dcongr (dcongr (dcongr g1)) m0, dmul3 hg hL1d]
  have g1' : deriv g 0 = g 0 * deriv L 0 := g1 m0
  have hσr : σ = ((2 * a.re : ℝ) : ℂ) := by rw [hσ, Complex.add_conj]
  set t := -a.re with ht_def
  have ht0 : 0 < t := by linarith
  have hE : iteratedDeriv 4 g 0 / 24 = g 0 * ((2 * a.re : ℝ) : ℂ) *
      (deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
        ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
        ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
        ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4) := by
    show iteratedDeriv (1 + 1 + 1 + 1) g 0 / 24 = _
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        g4, g3, g2, g1', l4, p3, l3, p2, l2, p1, l1, p0, ← hσr]
    have e1 : ((1 - t : ℝ) : ℂ) = 1 + σ / 2 := by rw [hσr, ht_def]; push_cast; ring
    have e2 : ((2 * (1 - t) : ℝ) : ℂ) = 2 + σ := by rw [hσr, ht_def]; push_cast; ring
    have e3 : ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) = 3 + 3 * σ + σ ^ 2 / 2 := by
      rw [hσr, ht_def]; push_cast; ring
    have e4 : ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) =
        1 + 3 * σ / 2 + σ ^ 2 / 2 + σ ^ 3 / 24 := by
      rw [hσr, ht_def]; push_cast; ring
    rw [e1, e2, e3, e4]; ring
  have hnorm : ‖iteratedDeriv 4 g 0 / 24‖ = Real.exp (-t) * (2 * t) *
      ‖deriv (deriv (deriv G)) 0 / 6 + ((1 - t : ℝ) : ℂ) * deriv G 0 ^ 2 +
        ((2 * (1 - t) : ℝ) : ℂ) * G 0 * (deriv (deriv G) 0 / 2) +
        ((3 - 6 * t + 2 * t ^ 2 : ℝ) : ℂ) * G 0 ^ 2 * deriv G 0 +
        ((1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3 : ℝ) : ℂ) * G 0 ^ 4‖ := by
    have hg0e : ‖g 0‖ = Real.exp (-t) := by rw [ht_def, neg_neg, hare, Real.exp_log hpos]
    rw [hE, norm_mul, norm_mul, hg0e, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith : 2 * a.re < 0)]
    have hn : -(2 * a.re) = 2 * t := by rw [ht_def]; ring
    rw [hn]
  rw [hnorm]
  exact schur4 G t ht0 hGd hGb

private theorem krzyz_n4 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) :
    ‖iteratedDeriv 4 f 0 / (Nat.factorial 4 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have h24 : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [h24]
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 → r * ‖iteratedDeriv 4 f 0 / 24‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    obtain ⟨g, hg_def⟩ : ∃ g : ℂ → ℂ, g = fun z => (r : ℂ) * f z := ⟨_, rfl⟩
    have hgd : DifferentiableOn ℂ g (ball 0 1) := by rw [hg_def]; exact hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      rw [hg_def]
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      rw [hg_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 4 g 0 = (r : ℂ) * iteratedDeriv 4 f 0 := by
      show iteratedDeriv (1 + 1 + 1 + 1) g 0 = (r : ℂ) * iteratedDeriv (1 + 1 + 1 + 1) f 0
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          hg_def, deriv_const_mul_field', deriv_const_mul_field',
          deriv_const_mul_field', deriv_const_mul_field']
    have h := krzyz_four_strict g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0] at h
    exact h
  by_contra hcon
  push Not at hcon
  set c := 2 / Real.exp 1
  have hc0 : 0 < c := by positivity
  set d := ‖iteratedDeriv 4 f 0 / 24‖
  have hd : 0 < d := lt_trans hc0 hcon
  have h := key ((c + d) / (2 * d)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)
  have hmul : (c + d) / (2 * d) * d = (c + d) / 2 := by field_simp
  rw [hmul] at h
  linarith

end Krzyz4

theorem mo_297054_R1_H1_case1Proof : OMA.R_mo_297054_R1_H1_R1.H1 := Krzyz4.krzyz_n4

end OMACombCase1


namespace OMACombCase2


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction of Krzyz conjecture at `n = 5` (`mo-297054.R1.H1.R1.H2`) to Schur parameters

This file reduces the fifth-coefficient Krzyz inequality `|f^(5)(0)/5!| ≤ 2/e` for holomorphic
nonvanishing functions `f : 𝔻 → 𝔻 \ {0}` to a purely algebraic inequality in the real parameter
`t = -Re(log f(0)) > 0` and the first four Schur parameters `(y0, y1, y2, y3)` with `0 ≤ y0 ≤ 1`
and `‖y1‖, ‖y2‖, ‖y3‖ ≤ 1`.

All complex analysis is proved here:
- Reduction from `‖f 0‖ ≤ 1` to `‖f 0‖ < 1` by radial scaling `r • f`, `r → 1⁻`.
- Rotation `z ↦ u * z` (`‖u‖ = 1`) making `G 0 = ‖G 0‖ ∈ [0, 1]` real and nonnegative.
- Exact 5th-order Taylor expansion of `f = exp L` with `L - a = z G (L - a + σ)` (`σ = -2t`).
- Four-step Schur algorithm on `r • G` (`0 < r < 1`) keeping all intermediate disks strictly inside
  the unit disk (`r ↦ 2r / (1 + r^2) < 1`), exact elimination of the fifth Schur parameter `y4`,
  and passage to the limit `r → 1⁻`.

What remains:
- `H1`: the exterior `t`-range (`t ≤ 11/10 ∨ 4 ≤ t`), where moduli-dominant bounds suffice.
- `H2`: the compact multiphase core (`11/10 < t ∧ t < 4`), corresponding to Samaris (2003).
-/

namespace OMA.R_mo_297054_R1_H1_R1_H2_R1

open Metric Complex
open OMA.R_mo_297054_R1 (holo_log mobius_le)
open OMA.R_mo_297054_R1_H1_R1 (lim_one)

/-- Exterior `t`-range (`t ≤ 11/10` or `4 ≤ t`) of the 4-parameter Schur bound for `n = 5`. -/
def H1 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 0 < t → (t ≤ 11 / 10 ∨ 4 ≤ t) →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

/-- Compact multiphase core (`11/10 < t < 4`) of the 4-parameter Schur bound for `n = 5`. -/
def H2 : Prop :=
  ∀ (t y0 : ℝ) (y1 y2 y3 : ℂ), 11 / 10 < t → t < 4 →
    0 ≤ y0 → y0 ≤ 1 → ‖y1‖ ≤ 1 → ‖y2‖ ≤ 1 → ‖y3‖ ≤ 1 →
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1)

section Helpers

private lemma contDiffAt_of_diffOn {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n u 0 :=
  ((hu.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt.of_le le_top

private lemma eqOn_iteratedDeriv {u v : ℂ → ℂ} (h : Set.EqOn u v (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n u 0 = iteratedDeriv n v 0 := by
  have hev : u =ᶠ[nhds (0 : ℂ)] v :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), h⟩
  exact hev.iteratedDeriv_eq n

private lemma iteratedDeriv_const_pos (c : ℂ) : ∀ n : ℕ, 0 < n →
    iteratedDeriv n (fun _ : ℂ => c) 0 = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℂ => c) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z c
  rw [hd]
  clear hn
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := by ext z; exact deriv_const z 0
    rw [h0]
    exact ih

private lemma iteratedDeriv_sub_const_pos (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z => f z - c) 0 = iteratedDeriv (k + 1) f 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z - c) = deriv f := by ext z; exact deriv_sub_const c
  rw [hd]

private lemma iteratedDeriv_add_const_pos (f : ℂ → ℂ) (c : ℂ) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun z => f z + c) 0 = iteratedDeriv n f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hd : deriv (fun z => f z + c) = deriv f := by ext z; exact deriv_add_const c
  rw [hd]

private lemma taylor_mul {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) (n : ℕ) :
    iteratedDeriv n (fun z => u z * v z) 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i u 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) v 0 / ((n - i).factorial : ℂ)) := by
  change iteratedDeriv n (u * v) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (contDiffAt_of_diffOn hu n) (contDiffAt_of_diffOn hv n), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcho : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  field_simp [hfn, hfi, hfni]
  linear_combination iteratedDeriv i u 0 * iteratedDeriv (n - i) v 0 * hcho

private lemma taylor_z_mul {u v : ℂ → ℂ} (hv : DifferentiableOn ℂ v (ball 0 1))
    (h : Set.EqOn u (fun z => z * v z) (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) u 0 / ((n + 1).factorial : ℂ) =
      iteratedDeriv n v 0 / (n.factorial : ℂ) := by
  rw [eqOn_iteratedDeriv h (n + 1)]
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (ball 0 1) := differentiableOn_id
  rw [taylor_mul hid hv (n + 1)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (fun z : ℂ => z) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (fun z : ℂ => z) 0 = 1 := by simp [iteratedDeriv_one]
  have hge2 : ∀ k : ℕ, iteratedDeriv (k + 2) (fun z : ℂ => z) 0 = 0 := by
    intro k
    rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ']
    have hd : deriv (fun z : ℂ => z) = fun _ => (1 : ℂ) := by ext z; simp
    rw [hd]
    exact iteratedDeriv_const_pos 1 (k + 1) (Nat.succ_pos k)
  have hrest : ∑ x ∈ Finset.range n,
      (iteratedDeriv (x + 1 + 1) (fun z : ℂ => z) 0 / ((x + 1 + 1).factorial : ℂ)) *
        (iteratedDeriv (n + 1 - (x + 1 + 1)) v 0 / ((n + 1 - (x + 1 + 1)).factorial : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [show x + 1 + 1 = x + 2 by omega, hge2 x]
    simp
  rw [hrest, h0, h1]
  simp

private lemma mob_strict_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {c w : ℂ}
    (hc : ‖c‖ ≤ r) (hw : ‖w‖ ≤ r) :
    1 - starRingEnd ℂ c * w ≠ 0 ∧
      ‖(w - c) / (1 - starRingEnd ℂ c * w)‖ ≤ 2 * r / (1 + r ^ 2) := by
  have hcw : ‖starRingEnd ℂ c * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg c, norm_nonneg w]
  have hne : 1 - starRingEnd ℂ c * w ≠ 0 := by
    intro h
    have : (1 : ℂ) = starRingEnd ℂ c * w := sub_eq_zero.mp h
    have := congrArg norm this
    simp only [norm_one] at this
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ c * w‖ := norm_pos_iff.mpr hne
  have hR_pos : 0 < 1 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos hR_pos]
  have hsq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 - ‖w - c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hden_le : ‖1 - starRingEnd ℂ c * w‖ ≤ 1 + r ^ 2 := by
    calc ‖1 - starRingEnd ℂ c * w‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ c * w‖ := norm_sub_le _ _
      _ = 1 + ‖c‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg w]
  have hprod : (1 - r ^ 2) ^ 2 ≤ (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    have h1 : 1 - r ^ 2 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have h2 : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith
    nlinarith
  have hmain : (1 + r ^ 2) ^ 2 * ‖w - c‖ ^ 2 ≤ (2 * r) ^ 2 * ‖1 - starRingEnd ℂ c * w‖ ^ 2 := by
    have hden_sq : ‖1 - starRingEnd ℂ c * w‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden_le 2
    nlinarith
  have hlhs : 0 ≤ ‖w - c‖ * (1 + r ^ 2) := by positivity
  have hrhs : 0 ≤ 2 * r * ‖1 - starRingEnd ℂ c * w‖ := by positivity
  nlinarith [sq_nonneg (‖w - c‖ * (1 + r ^ 2) - 2 * r * ‖1 - starRingEnd ℂ c * w‖)]

/-- One step of the Schur algorithm on a strictly bounded holomorphic function on the unit disk. -/
private lemma schur_step (H : ℂ → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hHb : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ r) :
    ∃ H' : ℂ → ℂ, DifferentiableOn ℂ H' (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖H' z‖ ≤ 2 * r / (1 + r ^ 2)) ∧
      Set.EqOn (fun z => H z - H 0)
        (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  set y := H 0
  have hy : ‖y‖ ≤ r := hHb 0 m0
  set R : ℝ := 2 * r / (1 + r ^ 2)
  set M : ℂ → ℂ := fun z => (H z - y) / (1 - starRingEnd ℂ y * H z)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ y * H z ≠ 0 :=
    fun z hz => (mob_strict_bound hr0 hr1 hy (hHb z hz)).1
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    (hH.sub_const y).div ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)) hne
  have hM0 : M 0 = 0 := by simp [M, y]
  have hmaps : Set.MapsTo M (ball 0 1) (closedBall (M 0) R) := by
    intro z hz
    rw [hM0, mem_closedBall, dist_zero_right]
    exact (mob_strict_bound hr0 hr1 hy (hHb z hz)).2
  refine ⟨dslope M 0, (Complex.differentiableOn_dslope hD).2 hMd, ?_, ?_⟩
  · intro z hz
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hMd hmaps hz
    simpa using h
  · intro z hz
    have hsub := sub_smul_dslope M 0 z
    rw [hM0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hmz : M z = z * dslope M 0 z := hsub.symm
    have hmul := congrArg (fun w => w * (1 - starRingEnd ℂ y * H z)) hmz
    dsimp only [M] at hmul
    rw [div_mul_cancel₀ _ (hne z hz)] at hmul
    dsimp only
    rw [hmul]
    ring

private lemma schur_taylor_step {H H' : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH' : DifferentiableOn ℂ H' (ball 0 1))
    (hid : Set.EqOn (fun z => H z - H 0)
      (fun z => z * (H' z * (1 - starRingEnd ℂ (H 0) * H z))) (ball (0 : ℂ) 1))
    (k : ℕ) :
    iteratedDeriv (k + 1) H 0 / ((k + 1).factorial : ℂ) =
      (((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ)) * (iteratedDeriv k H' 0 / (k.factorial : ℂ)) -
        starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
          (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
            (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ)) := by
  have hsub : iteratedDeriv (k + 1) (fun z => H z - H 0) 0 = iteratedDeriv (k + 1) H 0 :=
    iteratedDeriv_sub_const_pos H (H 0) k
  have hQ : DifferentiableOn ℂ (fun z => 1 - starRingEnd ℂ (H 0) * H z) (ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul hH)
  have hPQ : DifferentiableOn ℂ (fun z => H' z * (1 - starRingEnd ℂ (H 0) * H z)) (ball 0 1) :=
    hH'.mul hQ
  have h1 := taylor_z_mul hPQ hid k
  rw [hsub] at h1
  rw [h1, taylor_mul hH' hQ k, Finset.sum_range_succ]
  have hQ0 : iteratedDeriv 0 (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
      ((1 - ‖H 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [iteratedDeriv_zero]
    rw [Complex.conj_mul']
    push_cast; ring
  have hQpos : ∀ m : ℕ, 0 < m →
      iteratedDeriv m (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 =
        -starRingEnd ℂ (H 0) * iteratedDeriv m H 0 := by
    intro m hm
    have hconst : iteratedDeriv m (fun _ : ℂ => (1 : ℂ)) 0 = 0 :=
      iteratedDeriv_const_pos 1 m hm
    change iteratedDeriv m ((fun _ : ℂ => (1 : ℂ)) - (fun z => starRingEnd ℂ (H 0) * H z)) 0 = _
    rw [iteratedDeriv_sub (contDiffAt_const (c := (1 : ℂ)))
      ((contDiffAt_const (c := starRingEnd ℂ (H 0))).mul (contDiffAt_of_diffOn hH m))]
    rw [hconst, zero_sub, iteratedDeriv_const_mul_field (starRingEnd ℂ (H 0)) H]
    ring
  have hsum : ∑ i ∈ Finset.range k,
      (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
        (iteratedDeriv (k - i) (fun z => 1 - starRingEnd ℂ (H 0) * H z) 0 /
          ((k - i).factorial : ℂ)) =
      -(starRingEnd ℂ (H 0) * ∑ i ∈ Finset.range k,
        (iteratedDeriv i H' 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (k - i) H 0 / ((k - i).factorial : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [hQpos (k - i) (by omega)]
    ring
  rw [hsum, Nat.sub_self, hQ0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  ring

private lemma radius_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 2 * r / (1 + r ^ 2) ∧ 2 * r / (1 + r ^ 2) < 1 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden]
  nlinarith [sq_nonneg (1 - r)]

/-- Four-step Schur bound for a strictly bounded holomorphic function `H0` with real nonnegative `H0 0`. -/
private lemma schur_four_bound (h1 : H1) (h2 : H2) (t r : ℝ) (ht0 : 0 < t) (hr0 : 0 < r) (hr1 : r < 1)
    (H0 : ℂ → ℂ) (hH0d : DifferentiableOn ℂ H0 (ball 0 1))
    (hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r)
    (y0 : ℝ) (hy0_nonneg : 0 ≤ y0) (hy0_eq : H0 0 = (y0 : ℂ)) :
    let g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
    let g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
    let g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
    let g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
    let g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
    t * ‖g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖ ≤
      Real.exp (t - 1) := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨H1', hH1d, hH1b, hid0⟩ := schur_step H0 r hr0 hr1 hH0d hH0b
  obtain ⟨hr10, hr11⟩ := radius_lt_one hr0 hr1
  obtain ⟨H2', hH2d, hH2b, hid1⟩ := schur_step H1' _ hr10 hr11 hH1d hH1b
  obtain ⟨hr20, hr21⟩ := radius_lt_one hr10 hr11
  obtain ⟨H3', hH3d, hH3b, hid2⟩ := schur_step H2' _ hr20 hr21 hH2d hH2b
  obtain ⟨hr30, hr31⟩ := radius_lt_one hr20 hr21
  obtain ⟨H4', hH4d, hH4b, hid3⟩ := schur_step H3' _ hr30 hr31 hH3d hH3b
  obtain ⟨_, hr41⟩ := radius_lt_one hr30 hr31
  have hy0_le : y0 ≤ 1 := by
    have : ‖H0 0‖ ≤ r := hH0b 0 m0
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg] at this
    linarith
  set y1 := H1' 0
  set y2 := H2' 0
  set y3 := H3' 0
  set y4 := H4' 0
  have hy1_le : ‖y1‖ ≤ 1 := (hH1b 0 m0).trans hr11.le
  have hy2_le : ‖y2‖ ≤ 1 := (hH2b 0 m0).trans hr21.le
  have hy3_le : ‖y3‖ ≤ 1 := (hH3b 0 m0).trans hr31.le
  have hy4_le : ‖y4‖ ≤ 1 := (hH4b 0 m0).trans hr41.le
  have hH0_norm : ‖H0 0‖ = y0 := by
    rw [hy0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0_nonneg]
  have hH0_conj : starRingEnd ℂ (H0 0) = (y0 : ℂ) := by
    rw [hy0_eq, Complex.conj_ofReal]
  set g0 := iteratedDeriv 0 H0 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 H0 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 H0 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 H0 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 H0 0 / (Nat.factorial 4 : ℂ)
  set s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
  set s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
  set s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
  set s3 : ℂ := ((1 - ‖y3‖ ^ 2 : ℝ) : ℂ)
  set c0 : ℂ := (y0 : ℂ)
  set c1 : ℂ := starRingEnd ℂ y1
  set c2 : ℂ := starRingEnd ℂ y2
  have kh3_1 : iteratedDeriv 1 H3' 0 / (Nat.factorial 1 : ℂ) = s3 * y4 := by
    have h := schur_taylor_step hH3d hH4d hid3 0
    simpa [s3, y3, y4] using h
  have kh2_1 : iteratedDeriv 1 H2' 0 / (Nat.factorial 1 : ℂ) = s2 * y3 := by
    have h := schur_taylor_step hH2d hH3d hid2 0
    simpa [s2, y2, y3] using h
  have kh2_2 : iteratedDeriv 2 H2' 0 / (Nat.factorial 2 : ℂ) =
      s2 * (s3 * y4) - c2 * y3 * (s2 * y3) := by
    have h := schur_taylor_step hH2d hH3d hid2 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh3_1, kh2_1] at h
    dsimp only [s2, c2, y2, y3] at h ⊢
    rw [h]; ring
  have kh1_1 : iteratedDeriv 1 H1' 0 / (Nat.factorial 1 : ℂ) = s1 * y2 := by
    have h := schur_taylor_step hH1d hH2d hid1 0
    simpa [s1, y1, y2] using h
  have kh1_2 : iteratedDeriv 2 H1' 0 / (Nat.factorial 2 : ℂ) =
      s1 * (s2 * y3) - c1 * y2 * (s1 * y2) := by
    have h := schur_taylor_step hH1d hH2d hid1 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [kh2_1, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]; ring
  have kh1_3 : iteratedDeriv 3 H1' 0 / (Nat.factorial 3 : ℂ) =
      s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2)) := by
    have h := schur_taylor_step hH1d hH2d hid1 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [kh2_2, kh2_1, kh1_2, kh1_1] at h
    dsimp only [s1, c1, y1, y2] at h ⊢
    rw [h]
  have kg0 : g0 = (y0 : ℂ) := by simp [g0, hy0_eq, c0]
  have kg1 : g1 = s0 * y1 := by
    have h := schur_taylor_step hH0d hH1d hid0 0
    simpa [g1, s0, hH0_norm, y1] using h
  have kg2 : g2 = s0 * (s1 * y2) - c0 * y1 * g1 := by
    have h := schur_taylor_step hH0d hH1d hid0 1
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_1] at h
    change g2 = _ at h
    dsimp only [s0, c0, y1, g1] at h ⊢
    rw [h]; ring
  have kg3 : g3 = s0 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) - c0 * (y1 * g2 + (s1 * y2) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_2, kh1_1] at h
    change g3 = _ at h
    dsimp only [s0, c0, y1, g2, g1] at h ⊢
    rw [h]
  have kg4 : g4 = s0 * (s1 * (s2 * (s3 * y4) - c2 * y3 * (s2 * y3)) -
        c1 * (y2 * (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) + (s2 * y3) * (s1 * y2))) -
      c0 * (y1 * g3 + (s1 * y2) * g2 + (s1 * (s2 * y3) - c1 * y2 * (s1 * y2)) * g1) := by
    have h := schur_taylor_step hH0d hH1d hid0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [hH0_norm, hH0_conj, kh1_3, kh1_2, kh1_1] at h
    change g4 = _ at h
    dsimp only [s0, c0, y1, g3, g2, g1] at h ⊢
    rw [h]
  set h2_1 := s2 * y3
  set h2_2 := -(c2 * y3 * h2_1)
  set h1_1 := s1 * y2
  set h1_2 := s1 * h2_1 - c1 * y2 * h1_1
  set h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
  set g0' : ℂ := (y0 : ℂ)
  set g1' := s0 * y1
  set g2' := s0 * h1_1 - c0 * y1 * g1'
  set g3' := s0 * h1_2 - c0 * (y1 * g2' + h1_1 * g1')
  set g4' := s0 * h1_3 - c0 * (y1 * g3' + h1_1 * g2' + h1_2 * g1')
  set S' := g4' +
    ((2 * (1 - t) : ℝ) : ℂ) * (g0' * g3' + g1' * g2') +
    ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0' ^ 2 * g2' + g0' * g1' ^ 2) +
    ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0' ^ 3 * g1') +
    ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0' ^ 5
  have hbound :
      t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖) ≤
        Real.exp (t - 1) := by
    by_cases ht_ext : t ≤ 11 / 10 ∨ 4 ≤ t
    · exact h1 t y0 y1 y2 y3 ht0 ht_ext hy0_nonneg hy0_le hy1_le hy2_le hy3_le
    · push Not at ht_ext
      exact h2 t y0 y1 y2 y3 ht_ext.1 ht_ext.2 hy0_nonneg hy0_le hy1_le hy2_le hy3_le
  have hg0' : g0 = g0' := kg0
  have hg1' : g1 = g1' := kg1
  have hg2' : g2 = g2' := by rw [kg2, hg1']
  have hg3' : g3 = g3' := by rw [kg3, hg2', hg1']
  have hg4' : g4 = s0 * s1 * s2 * s3 * y4 + g4' := by
    rw [kg4, hg3', hg2', hg1']
    dsimp only [g4', h1_3, h1_2, h1_1, h2_2, h2_1]
    ring
  have hsplit : g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5 =
      s0 * s1 * s2 * s3 * y4 + S' := by
    rw [hg4', hg3', hg2', hg1', hg0']
    dsimp only [S']
    ring
  dsimp only
  rw [hsplit]
  have hnn0 : 0 ≤ 1 - y0 ^ 2 := by nlinarith
  have hnn1 : 0 ≤ 1 - ‖y1‖ ^ 2 := by nlinarith [norm_nonneg y1]
  have hnn2 : 0 ≤ 1 - ‖y2‖ ^ 2 := by nlinarith [norm_nonneg y2]
  have hnn3 : 0 ≤ 1 - ‖y3‖ ^ 2 := by nlinarith [norm_nonneg y3]
  have htri : ‖s0 * s1 * s2 * s3 * y4 + S'‖ ≤
      (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S'‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    simp only [s0, s1, s2, s3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn0,
      abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_of_nonneg hnn3]
    have hprod_nn : 0 ≤ (1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) := by
      positivity
    exact mul_le_of_le_one_right hprod_nn hy4_le
  exact (mul_le_mul_of_nonneg_left htri ht0.le).trans hbound

/-- Reduction of the strict `n = 5` Krzyz inequality (with real nonnegative `G 0`) to `H1` and `H2`. -/
private lemma krzyz_five_strict_rot (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1)
    (hGreal : ∀ L : ℂ → ℂ, L 0 = Complex.log (g 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g z / g z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L, hL0, hL, hexp⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  have hg0 : g 0 ≠ 0 := (hb 0 m0).1
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0 := by
    intro z hz
    have h := (hb z hz).2
    rw [hexp z hz, Complex.norm_exp] at h
    exact Real.exp_le_one_iff.mp h
  set a := L 0
  have hare : a.re = Real.log ‖g 0‖ := by rw [hL0, Complex.log_re]
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have ha : a.re < 0 := by rw [hare]; exact Real.log_neg hpos h0
  set σ := a + starRingEnd ℂ a
  have hden : ∀ z ∈ ball (0 : ℂ) 1, L z + starRingEnd ℂ a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  set F : ℂ → ℂ := fun z => (L z - a) / (L z + starRingEnd ℂ a)
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    exact (((hL z hz).sub_const a).div ((hL z hz).add_const _)
      (hden z hz)).differentiableAt.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F, a]
  have hmaps : Set.MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    intro z hz
    rw [hF0, mem_closedBall, dist_zero_right]
    exact mobius_le a (L z) ha (hre z hz)
  set G : ℂ → ℂ := dslope F 0
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (Complex.differentiableOn_dslope hD).2 hFd
  have hGb : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hFd hmaps hz
    simpa using this
  have hG0_im_re : (G 0).im = 0 ∧ 0 ≤ (G 0).re := hGreal L hL0 hL
  have hG0_eq : G 0 = ((G 0).re : ℂ) := Complex.ext rfl (by simpa using hG0_im_re.1)
  have hG0_nonneg : 0 ≤ (G 0).re := hG0_im_re.2
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  set M : ℂ → ℂ := fun z => L z - a
  have hMd : DifferentiableOn ℂ M (ball 0 1) := hLd.sub_const a
  set N : ℂ → ℂ := fun z => M z + σ
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hMd.add_const σ
  have hGNd : DifferentiableOn ℂ (fun z => G z * N z) (ball 0 1) := hGd.mul hNd
  have hidM : Set.EqOn M (fun z => z * (G z * N z)) (ball (0 : ℂ) 1) := by
    intro z hz
    have hsub := sub_smul_dslope F 0 z
    rw [hF0, sub_zero, sub_zero, smul_eq_mul] at hsub
    have hFG : F z = z * G z := hsub.symm
    have e : M z + σ = L z + starRingEnd ℂ a := by simp only [M, σ]; ring
    dsimp only [N]
    rw [e, ← mul_assoc, ← hFG]
    dsimp only [F, M]
    rw [div_mul_cancel₀ _ (hden z hz)]
  have hM0 : M 0 = 0 := by simp [M, a]
  have hN0 : N 0 = σ := by simp [N, hM0]
  have hNpos : ∀ k : ℕ, 0 < k → iteratedDeriv k N 0 = iteratedDeriv k M 0 := fun k hk =>
    iteratedDeriv_add_const_pos M σ hk
  set g0 := iteratedDeriv 0 G 0 / (Nat.factorial 0 : ℂ)
  set g1 := iteratedDeriv 1 G 0 / (Nat.factorial 1 : ℂ)
  set g2 := iteratedDeriv 2 G 0 / (Nat.factorial 2 : ℂ)
  set g3 := iteratedDeriv 3 G 0 / (Nat.factorial 3 : ℂ)
  set g4 := iteratedDeriv 4 G 0 / (Nat.factorial 4 : ℂ)
  set m1 := iteratedDeriv 1 M 0 / (Nat.factorial 1 : ℂ)
  set m2 := iteratedDeriv 2 M 0 / (Nat.factorial 2 : ℂ)
  set m3 := iteratedDeriv 3 M 0 / (Nat.factorial 3 : ℂ)
  set m4 := iteratedDeriv 4 M 0 / (Nat.factorial 4 : ℂ)
  set m5 := iteratedDeriv 5 M 0 / (Nat.factorial 5 : ℂ)
  have hm1 : m1 = g0 * σ := by
    have h := taylor_z_mul hGNd hidM 0
    rw [taylor_mul hGd hNd 0] at h
    simpa [m1, g0, hN0] using h
  have hm2 : m2 = g1 * σ + g0 * m1 := by
    have h := taylor_z_mul hGNd hidM 1
    rw [taylor_mul hGd hNd 1, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [m2, m1, g0, g1, hN0, hNpos 1 one_pos, add_comm] using h
  have hm3 : m3 = g2 * σ + g1 * m1 + g0 * m2 := by
    have h := taylor_z_mul hGNd hidM 2
    rw [taylor_mul hGd hNd 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, Nat.sub_zero, iteratedDeriv_zero, hN0,
      hNpos 1 one_pos, hNpos 2 two_pos, Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m3 = _ at h
    dsimp only [g0, g1, g2, m1, m2] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm4 : m4 = g3 * σ + g2 * m1 + g1 * m2 + g0 * m3 := by
    have h := taylor_z_mul hGNd hidM 3
    rw [taylor_mul hGd hNd 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, Nat.sub_zero,
      iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos, hNpos 3 (by omega),
      Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m4 = _ at h
    dsimp only [g0, g1, g2, g3, m1, m2, m3] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hm5 : m5 = g4 * σ + g3 * m1 + g2 * m2 + g1 * m3 + g0 * m4 := by
    have h := taylor_z_mul hGNd hidM 4
    rw [taylor_mul hGd hNd 4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_self, show 4 - 3 = 1 by rfl, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl,
      Nat.sub_zero, iteratedDeriv_zero, hN0, hNpos 1 one_pos, hNpos 2 two_pos,
      hNpos 3 (by omega), hNpos 4 (by omega), Nat.factorial_zero, Nat.cast_one, div_one] at h
    change m5 = _ at h
    dsimp only [g0, g1, g2, g3, g4, m1, m2, m3, m4] at h ⊢
    rw [h]; simp only [iteratedDeriv_zero]; ring
  have hgexp : Set.EqOn g (fun z => Complex.exp (L z)) (ball (0 : ℂ) 1) := fun z hz => hexp z hz
  have hM1d : DifferentiableOn ℂ (deriv M) (ball 0 1) := hMd.deriv isOpen_ball
  have hg' : Set.EqOn (deriv g) (fun z => g z * deriv M z) (ball (0 : ℂ) 1) := by
    intro z hz
    have hL' : deriv L z = deriv M z := (deriv_sub_const a).symm
    have hdg := ((hL z hz).cexp).deriv
    have hdg2 : deriv g z = deriv (fun w => Complex.exp (L w)) z :=
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, isOpen_ball.mem_nhds hz, hgexp⟩).deriv_eq
    rw [hdg2, hdg, ← hexp z hz, ← (hL z hz).deriv, hL']
  have hshift : ∀ k : ℕ, iteratedDeriv (k + 1) g 0 = iteratedDeriv k (deriv g) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  have hMshift : ∀ k : ℕ, iteratedDeriv (k + 1) M 0 = iteratedDeriv k (deriv M) 0 := fun _ => by
    rw [iteratedDeriv_succ']
  set a0 := iteratedDeriv 0 g 0 / (Nat.factorial 0 : ℂ)
  set a1 := iteratedDeriv 1 g 0 / (Nat.factorial 1 : ℂ)
  set a2 := iteratedDeriv 2 g 0 / (Nat.factorial 2 : ℂ)
  set a3 := iteratedDeriv 3 g 0 / (Nat.factorial 3 : ℂ)
  set a4 := iteratedDeriv 4 g 0 / (Nat.factorial 4 : ℂ)
  set a5 := iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)
  have ha_rec : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        ∑ i ∈ Finset.range (k + 1),
          (iteratedDeriv i g 0 / (i.factorial : ℂ)) *
            (((k - i + 1 : ℕ) : ℂ) *
              (iteratedDeriv (k - i + 1) M 0 / ((k - i + 1).factorial : ℂ))) := by
    intro k
    have hfac : ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℂ)) =
        iteratedDeriv k (deriv g) 0 / (k.factorial : ℂ) := by
      rw [hshift k, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hk1, hfk]
    rw [hfac, eqOn_iteratedDeriv hg' k, taylor_mul hg hM1d k]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hMshift (k - i), Nat.factorial_succ, Nat.cast_mul]
    have h1' : ((k - i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k - i)
    have h2' : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - i)
    field_simp [h1', h2']
  have ha1 : a1 = a0 * m1 := by
    have h := ha_rec 0
    rw [Finset.sum_range_one] at h
    simpa [a1, a0, m1] using h
  have ha2 : 2 * a2 = a0 * (2 * m2) + a1 * m1 := by
    have h := ha_rec 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a2, a1, a0, m2, m1] using h
  have ha3 : 3 * a3 = a0 * (3 * m3) + a1 * (2 * m2) + a2 * m1 := by
    have h := ha_rec 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a3, a2, a1, a0, m3, m2, m1] using h
  have ha4 : 4 * a4 = a0 * (4 * m4) + a1 * (3 * m3) + a2 * (2 * m2) + a3 * m1 := by
    have h := ha_rec 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    simpa [a4, a3, a2, a1, a0, m4, m3, m2, m1] using h
  have ha5 : 5 * a5 = a0 * (5 * m5) + a1 * (4 * m4) + a2 * (3 * m3) + a3 * (2 * m2) + a4 * m1 := by
    have h := ha_rec 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [a5, a4, a3, a2, a1, a0, m5, m4, m3, m2, m1] using h
  set t : ℝ := -a.re
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hσt : σ = ((-2 * t : ℝ) : ℂ) := by
    have h1' : σ = ((2 * a.re : ℝ) : ℂ) := Complex.add_conj a
    rw [h1']; dsimp [t]; push_cast; ring
  have ha0_eq : a0 = g 0 := by simp [a0]
  have ha5_eq : a5 = g 0 * ((-2 * t : ℝ) : ℂ) *
      (g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5) := by
    have hpoly : 5 * a5 = 5 * (a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5)) := by
      have ha2' : a2 = a0 * m2 + a1 * m1 / 2 := by linear_combination ha2 / 2
      have ha3' : a3 = a0 * m3 + a1 * (2 * m2) / 3 + a2 * m1 / 3 := by linear_combination ha3 / 3
      have ha4' : a4 = a0 * m4 + a1 * (3 * m3) / 4 + a2 * (2 * m2) / 4 + a3 * m1 / 4 := by
        linear_combination ha4 / 4
      rw [ha5, ha4', ha3', ha2', ha1, hm5, hm4, hm3, hm2, hm1]
      ring
    have h5 : a5 = a0 * σ *
        (g4 +
          (2 + σ) * (g0 * g3 + g1 * g2) +
          (3 + 3 * σ + σ ^ 2 / 2) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          (4 + 6 * σ + 2 * σ ^ 2 + σ ^ 3 / 6) * (g0 ^ 3 * g1) +
          (1 + 2 * σ + σ ^ 2 + σ ^ 3 / 6 + σ ^ 4 / 120) * g0 ^ 5) := by
      linear_combination hpoly / 5
    rw [h5, ha0_eq, hσt]
    push_cast
    ring
  have hS_rad : ∀ r : ℝ, 0 < r → r < 1 →
      t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖ ≤
      Real.exp (t - 1) := by
    intro r hr0 hr1
    set H0 : ℂ → ℂ := fun z => (r : ℂ) * G z
    have hH0d : DifferentiableOn ℂ H0 (ball 0 1) := hGd.const_mul (r : ℂ)
    have hH0b : ∀ z ∈ ball (0 : ℂ) 1, ‖H0 z‖ ≤ r := by
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [hGb z hz, norm_nonneg (G z)]
    have hscale : ∀ k : ℕ, iteratedDeriv k H0 0 / (k.factorial : ℂ) =
        (r : ℂ) * (iteratedDeriv k G 0 / (k.factorial : ℂ)) := by
      intro k
      dsimp [H0]
      rw [iteratedDeriv_const_mul_field (r : ℂ) G]
      ring
    have h4 := schur_four_bound h1 h2 t r ht0 hr0 hr1 H0 hH0d hH0b (r * (G 0).re)
      (mul_nonneg hr0.le hG0_nonneg) (by dsimp [H0]; rw [hG0_eq]; simp)
    dsimp only at h4
    rw [hscale 0, hscale 1, hscale 2, hscale 3, hscale 4] at h4
    exact h4
  have hS_lim := lim_one
    (fun r : ℝ => t * ‖(r : ℂ) * g4 +
        ((2 * (1 - t) : ℝ) : ℂ) * (((r : ℂ) * g0) * ((r : ℂ) * g3) + ((r : ℂ) * g1) * ((r : ℂ) * g2)) +
        ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 2 * ((r : ℂ) * g2) + ((r : ℂ) * g0) * ((r : ℂ) * g1) ^ 2) +
        ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (((r : ℂ) * g0) ^ 3 * ((r : ℂ) * g1)) +
        ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * ((r : ℂ) * g0) ^ 5‖)
    (fun _ : ℝ => Real.exp (t - 1))
    (by fun_prop) (by fun_prop) hS_rad
  simp only [Complex.ofReal_one, one_mul] at hS_lim
  have hg0e : ‖g 0‖ = Real.exp (-t) := by dsimp [t]; rw [neg_neg, hare, Real.exp_log hpos]
  change ‖a5‖ ≤ 2 / Real.exp 1
  rw [ha5_eq, norm_mul, norm_mul, hg0e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith : -2 * t < 0)]
  have hexp_id : Real.exp (-t) * Real.exp (t - 1) = 1 / Real.exp 1 := by
    rw [← Real.exp_add, show -t + (t - 1) = -1 by ring, Real.exp_neg, one_div]
  calc Real.exp (-t) * -(-2 * t) * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖
      = 2 * Real.exp (-t) * (t * ‖g4 +
          ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
          ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
          ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
          ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5‖) := by ring
    _ ≤ 2 * Real.exp (-t) * Real.exp (t - 1) := by gcongr
    _ = 2 / Real.exp 1 := by rw [mul_assoc, hexp_id]; ring

private lemma iteratedDeriv_comp_mul (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv n (fun w => f (u * w)) z = u ^ n * iteratedDeriv n f (u * z) := by
  induction n generalizing f with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hmap : Set.MapsTo (fun w : ℂ => u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hu, one_mul]; exact hw
    have hderiv_eq : Set.EqOn (deriv (fun w => f (u * w))) (fun w => u * deriv f (u * w)) (ball (0 : ℂ) 1) := by
      intro w hw
      have hfat : DifferentiableAt ℂ f (u * w) :=
        (hf (u * w) (hmap hw)).differentiableAt (isOpen_ball.mem_nhds (hmap hw))
      have hmul : HasDerivAt (fun t : ℂ => u * t) u w := by
        simpa using (hasDerivAt_id w).const_mul u
      have h1' : HasDerivAt (fun t => f (u * t)) (deriv f (u * w) * u) w :=
        hfat.hasDerivAt.comp w hmul
      rw [h1'.deriv]; ring
    have hev : deriv (fun w => f (u * w)) =ᶠ[nhds z] (fun w => u * deriv f (u * w)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hz, hderiv_eq⟩
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_const_mul_field u (fun w => deriv f (u * w)),
      ih (deriv f) (hf.deriv isOpen_ball) z hz, iteratedDeriv_succ', pow_succ]
    ring

/-- Remove the real-nonnegative `G 0` assumption by rotating the argument `z ↦ u * z`. -/
private lemma krzyz_five_strict (h1 : H1) (h2 : H2) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1) (h0 : ‖g 0‖ < 1) :
    ‖iteratedDeriv 5 g 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds m0
  obtain ⟨L0, hL00, hL0d, _⟩ := holo_log g hg (fun z hz => (hb z hz).1)
  set F0 : ℂ → ℂ := fun z => (L0 z - L0 0) / (L0 z + starRingEnd ℂ (L0 0))
  set w0 : ℂ := dslope F0 0 0
  set u : ℂ := if w0 = 0 then 1 else starRingEnd ℂ w0 / (‖w0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with hw
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hw), div_self (norm_pos_iff.mpr hw).ne']
  set g_rot : ℂ → ℂ := fun z => g (u * z)
  have hmap_u : Set.MapsTo (fun z : ℂ => u * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hu_norm, one_mul]; exact hz
  have hgd : DifferentiableOn ℂ g_rot (ball 0 1) :=
    hg.comp ((differentiableOn_const u).mul differentiableOn_id) hmap_u
  have hgb : ∀ z ∈ ball (0 : ℂ) 1, g_rot z ≠ 0 ∧ ‖g_rot z‖ ≤ 1 :=
    fun z hz => hb (u * z) (hmap_u hz)
  have hg0 : ‖g_rot 0‖ < 1 := by simpa [g_rot] using h0
  have hrot_real : ∀ L : ℂ → ℂ, L 0 = Complex.log (g_rot 0) →
      (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv g_rot z / g_rot z) z) →
      (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).im = 0 ∧
      0 ≤ (dslope (fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))) 0 0).re := by
    intro L hL0 hLd
    have hL_eq : ∀ z ∈ ball (0 : ℂ) 1, L z = L0 (u * z) := by
      have hdiff : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => L w - L0 (u * w)) 0 z := by
        intro z hz
        have hcomp : HasDerivAt (fun w => L0 (u * w)) ((deriv g (u * z) / g (u * z)) * u) z := by
          have h1' := hL0d (u * z) (hmap_u hz)
          have h2' : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          exact h1'.comp z h2'
        have hdg_rot : deriv g_rot z = u * deriv g (u * z) := by
          have hg_at : DifferentiableAt ℂ g (u * z) :=
            (hg (u * z) (hmap_u hz)).differentiableAt (isOpen_ball.mem_nhds (hmap_u hz))
          have hmul : HasDerivAt (fun w : ℂ => u * w) u z := by
            simpa using (hasDerivAt_id z).const_mul u
          have h1' : HasDerivAt g_rot (deriv g (u * z) * u) z :=
            hg_at.hasDerivAt.comp z hmul
          rw [h1'.deriv]; ring
        have hsub := (hLd z hz).sub hcomp
        exact hsub.congr_deriv (by rw [hdg_rot]; dsimp only [g_rot]; ring)
      intro z hz
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hdiff w hw).deriv) hz m0
      simp only [mul_zero] at this
      have h0eq : L 0 = L0 0 := by rw [hL0, hL00]; simp [g_rot]
      linear_combination this + h0eq
    set F_rot : ℂ → ℂ := fun z => (L z - L 0) / (L z + starRingEnd ℂ (L 0))
    have hF_eq : Set.EqOn F_rot (fun z => F0 (u * z)) (ball (0 : ℂ) 1) := by
      intro z hz
      dsimp only [F_rot, F0]
      rw [hL_eq z hz, hL_eq 0 m0, mul_zero]
    have hd_rot : dslope F_rot 0 0 = u * w0 := by
      rw [dslope_same, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 1, hD, hF_eq⟩).deriv_eq]
      have hF0d : DifferentiableAt ℂ F0 0 := by
        have hden0 : L0 0 + starRingEnd ℂ (L0 0) ≠ 0 := by
          have ha0 : (L0 0).re < 0 := by
            rw [hL00, Complex.log_re]
            exact Real.log_neg (norm_pos_iff.mpr (hb 0 m0).1) h0
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith
        exact (((hL0d 0 m0).sub_const (L0 0)).div ((hL0d 0 m0).add_const _) hden0).differentiableAt
      have hu0 : HasDerivAt (fun z : ℂ => u * z) u (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
      have hF0d' : HasDerivAt F0 (deriv F0 0) (u * 0) := by simpa using hF0d.hasDerivAt
      have hcomp : HasDerivAt (fun z => F0 (u * z)) (deriv F0 0 * u) (0 : ℂ) :=
        hF0d'.comp (0 : ℂ) hu0
      rw [hcomp.deriv, ← dslope_same]
      dsimp [w0]; ring
    rw [hd_rot]
    dsimp [u]
    split_ifs with hw
    · simp [hw]
    · have hmul : starRingEnd ℂ w0 / (‖w0‖ : ℂ) * w0 = (‖w0‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast (norm_pos_iff.mpr hw).ne')]
        ring
      rw [hmul]
      exact ⟨by simp, norm_nonneg w0⟩
  have hmain := krzyz_five_strict_rot h1 h2 g_rot hgd hgb hg0 hrot_real
  have hder : iteratedDeriv 5 g_rot 0 = u ^ 5 * iteratedDeriv 5 g 0 := by
    have := iteratedDeriv_comp_mul 5 u hu_norm g hg 0 m0
    simpa [g_rot] using this
  rw [hder, mul_div_assoc, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hmain
  exact hmain

end Helpers

theorem main : H1 → H2 → OMA.R_mo_297054_R1_H1_R1.H2 := by
  intro h1 h2 f hf hb
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 2 / Real.exp 1 := by
    intro r hr0 hr1
    set g : ℂ → ℂ := fun z => (r : ℂ) * f z
    have hgd : DifferentiableOn ℂ g (ball 0 1) := hf.const_mul _
    have hgb : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ ‖g z‖ ≤ 1 := by
      intro z hz
      refine ⟨mul_ne_zero (by exact_mod_cast hr0.ne') (hb z hz).1, ?_⟩
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb z hz).2, norm_nonneg (f z)]
    have hg0 : ‖g 0‖ < 1 := by
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [(hb 0 m0).2, norm_nonneg (f 0)]
    have hder : iteratedDeriv 5 g 0 = (r : ℂ) * iteratedDeriv 5 f 0 :=
      iteratedDeriv_const_mul_field (r : ℂ) f
    have h := krzyz_five_strict h1 h2 g hgd hgb hg0
    rw [hder, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h
    exact h
  have hlim := lim_one (fun r => r * ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖)
    (fun _ => 2 / Real.exp 1) (by fun_prop) (by fun_prop) key
  simpa using hlim

end OMA.R_mo_297054_R1_H1_R1_H2_R1


namespace OMACombCase1


-- Source of the Schur recurrence and target expression: merged reduction
-- reductions/mo-297054.R1.H1.R1.H2.R1.lean (Apache-2.0).
-- The five-state energy identity bounds the coefficient polynomial on the unit circle.

namespace Fifth

open Complex

private noncomputable def gap (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private lemma gap_nonneg {a : ℂ} (h : ‖a‖ ≤ 1) : 0 ≤ gap a := by
  dsimp [gap]
  nlinarith [norm_nonneg a]

private lemma split_energy (a x y : ℂ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * ‖x - starRingEnd ℂ a * y‖ ^ 2 =
      ‖x‖ ^ 2 + gap a * ‖y‖ ^ 2 := by
  simp only [gap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma split_extra (a x y : ℂ) (k : ℝ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * (‖x - starRingEnd ℂ a * y‖ ^ 2 + k) =
      ‖x‖ ^ 2 + gap a * (‖y‖ ^ 2 + k) := by
  linear_combination split_energy a x y

private structure V where
  x : ℂ
  y : ℂ
  z : ℂ
  u : ℂ
  w : ℂ

private noncomputable def energy (a b c d : ℂ) (p : V) : ℝ :=
  ‖p.x‖ ^ 2 + gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
    gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2)))

private noncomputable def step (a b c d e v : ℂ) (p : V) : V :=
  let x := p.x - starRingEnd ℂ a * p.y
  let y := x - starRingEnd ℂ b * p.z
  let z := y - starRingEnd ℂ c * p.u
  let u := z - starRingEnd ℂ d * p.w
  ⟨v * (a * p.x + (gap a : ℂ) * p.y), b * x + (gap b : ℂ) * p.z,
    c * y + (gap c : ℂ) * p.u, d * z + (gap d : ℂ) * p.w, e * u⟩

private lemma conserved (a b c d e v : ℂ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (p : V) :
    energy a b c d (step a b c d e v p) = energy a b c d p := by
  dsimp only [energy, step]
  rw [norm_mul v, hv, one_mul, norm_mul e, he, one_mul,
    split_energy, split_extra, split_extra, split_extra]

private noncomputable def initial : V := ⟨1, 0, 0, 0, 0⟩

private lemma iterate_bound (a b c d e v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖((step a b c d e v)^[n] initial).x‖ ≤ 1 := by
  have h (k : ℕ) : energy a b c d ((step a b c d e v)^[k] initial) = 1 := by
    induction k with
    | zero => simp [energy, initial]
    | succ k ih => rwa [Function.iterate_succ_apply', conserved a b c d e v he hv]
  have ha' := gap_nonneg ha
  have hb' := gap_nonneg hb
  have hc' := gap_nonneg hc
  have hd' := gap_nonneg hd
  have hrest (p : V) : 0 ≤ gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
      gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2))) := by positivity
  have hn := h n
  dsimp only [energy] at hn
  nlinarith [hrest ((step a b c d e v)^[n] initial)]

private noncomputable def val (A B C D E v : ℂ) := A + v * (B + v * (C + v * (D + v * E)))

private def coeffTest (x y z u w : ℝ) : Prop :=
  ∀ p q r s : ℝ, p^2 + q^2 = 1 → r^2 + s^2 = 1 →
    r*x + (r*p-s*q)*y + (r*(p^2-q^2)-s*(2*p*q))*z +
    (r*(p^3-3*p*q^2)-s*(3*p^2*q-q^3))*u +
    (r*(p^4-6*p^2*q^2+q^4)-s*(4*p^3*q-4*p*q^3))*w ≤ 1

private lemma re_test (A B C D E : ℂ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖val A B C D E v‖ ≤ 1) (m : ℂ) (hm : ‖m‖ = 1) :
    coeffTest (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re := by
  intro p q r s hv hu
  let v : ℂ := ⟨p,q⟩
  let u : ℂ := ⟨r,s⟩
  have hv' : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [v, sq] using hv
    nlinarith [norm_nonneg v]
  have hu' : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [u, sq] using hu
    nlinarith [norm_nonneg u]
  have hh (i j : ℂ) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
      (j * m * val A B C D E i).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    simpa only [norm_mul, hj, hm, one_mul] using h i hi
  have h₁ := hh v u hv' hu'
  have h₂ := hh (starRingEnd ℂ v) (starRingEnd ℂ u)
    ((Complex.norm_conj _).trans hv') ((Complex.norm_conj _).trans hu')
  simp only [val, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, v, u] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

private lemma phase (z : ℂ) : ∃ m : ℂ, ‖m‖ = 1 ∧ (m*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
    field_simp

private noncomputable def functional (t x y z u w : ℝ) : ℝ := x + (1-t)*y +
    (1-2*t+2*t^2/3)*z + (1-3*t+2*t^2-t^3/3)*u +
    (1-4*t+4*t^2-4*t^3/3+2*t^4/15)*w

private def bound (t : ℝ) : Prop :=
  ∀ x y z u w : ℝ, coeffTest x y z u w →
    t * functional t x y z u w ≤ Real.exp (t-1)

private noncomputable def tay (v : ℝ) : ℝ :=
  1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120

private lemma tay_exp {v : ℝ} (hv : 0 ≤ v) : tay v ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  dsimp [tay]
  linarith only [h]


set_option maxHeartbeats 3000000 in
private lemma geometry (t y0 : ℝ) (y1 y2 y3 : ℂ) (htest : bound t)
    (ha : 0 ≤ y0) (ha' : y0 ≤ 1) (hb : ‖y1‖ ≤ 1) (hc : ‖y2‖ ≤ 1) (hd : ‖y3‖ ≤ 1) :
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1) := by
  intro s0 s1 s2 c0 c1 c2 h2_1 h2_2 h1_1 h1_2 h1_3 g0 g1 g2 g3 g4 S
  let R := (1-y0^2)*(1-‖y1‖^2)*(1-‖y2‖^2)*(1-‖y3‖^2)
  obtain ⟨m, hm, hmS⟩ := phase S
  let e := starRingEnd ℂ m
  have he : ‖e‖ = 1 := (Complex.norm_conj _).trans hm
  have hme : m * e = 1 := by simp [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
  let A := (R : ℂ) * e + g4
  let B := 2 * (g0 * g3 + g1 * g2)
  let C := 3 * (g0^2 * g2 + g0 * g1^2)
  let D := 4 * (g0^3 * g1)
  let E := g0^5
  have haC : ‖(y0 : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ha] using ha'
  have hval (v : ℂ) (hv : ‖v‖ = 1) : ‖val A B C D E v‖ ≤ 1 := by
    have h := iterate_bound (y0 : ℂ) y1 y2 y3 e v haC hb hc hd he hv 5
    have hid : ((step (y0 : ℂ) y1 y2 y3 e v)^[5] initial).x = v * val A B C D E v := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step, initial,
        A, B, C, D, E, R, val, gap, s0, s1, s2, c0, c1, c2, h2_1, h2_2, h1_1, h1_2, h1_3, g0, g1, g2, g3, g4,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
      ring
    rwa [hid, norm_mul, hv, one_mul] at h
  have h := htest _ _ _ _ _ (re_test A B C D E hval m hm)
  have hid : functional t (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re =
      R + (m*S).re := by
    have hA : m*A = (R : ℂ) + m*g4 := by
      dsimp only [A]
      linear_combination (R : ℂ) * hme
    rw [hA]
    simp only [functional, B, C, D, E, S, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rwa [hid, hmS] at h


-- Each test below takes the average of two conjugate circle evaluations.
section CircleTests
variable {x y z u w : ℝ} (h : coeffTest x y z u w)
include h

private lemma atom0 : 0*x + (12/13)*y + (120/169)*z + (-828/2197)*u + (-28560/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 0 (-1) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-3/5)*y + (24/25)*z + (-117/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-21/29)*y + (840/841)*z + (-15939/24389)*u + (-68880/707281)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom4 : 1*x + (-1)*y + 1*z + (-1)*u + 1*w ≤ 1 := by
  have h₀ := h (-1) 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom5 : 1*x + 0*y + (-1)*z + 0*u + 1*w ≤ 1 := by
  have h₀ := h 0 1 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom6 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
  have h₀ := h 1 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom7 : 1*x + (-4/5)*y + (7/25)*z + (44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom8 : 1*x + (-3/5)*y + (-7/25)*z + (117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom9 : 1*x + (3/5)*y + (-7/25)*z + (-117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom10 : 1*x + (4/5)*y + (7/25)*z + (-44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : (4/5)*x + (12/13)*y + (116/845)*z + (-43044/54925)*u + (-3331004/3570125)*w ≤ 1 := by
  have h₀ := h (33/65) (56/65) (4/5) (-3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : (-5/13)*x + (220/221)*y + (-2075/3757)*z + (-30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-5/13)*x + (-33/65)*y + (323/325)*z + (-1113/1625)*u + (-1397/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-5/13)*x + (-21/221)*y + (2075/3757)*z + (-56181/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (-5/13)*x + (-220/221)*y + (-2075/3757)*z + (30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (5/13)*x + (220/221)*y + (2075/3757)*z + (-30380/63869)*u + (-1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (5/13)*x + (-352/377)*y + (9875/10933)*z + (-98968/317057)*u + (-4346155/9194653)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (12/13)*x + (152/377)*y + (-3708/10933)*z + (-283568/317057)*u + (-8791428/9194653)*w ≤ 1 := by
  have h₀ := h (21/29) (20/29) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (-8/17)*x + (-155/493)*y + (12928/14297)*z + (-386765/414613)*u + (4598152/12023777)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (-8/17) (15/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (15/17)*x + (240/289)*y + (-495/4913)*z + (-77280/83521)*u + (-1093425/1419857)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (15/17)*x + (416/425)*y + (10593/10625)*z + (248464/265625)*u + (5305647/6640625)*w ≤ 1 := by
  have h₀ := h (24/25) (7/25) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (15/17)*x + (455/697)*y + (-17025/28577)*z + (-1071305/1171657)*u + (9335535/48037937)*w ≤ 1 := by
  have h₀ := h (9/41) (40/41) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (-7/25)*x + (-3/5)*y + 1*z + (-3/5)*u + (-7/25)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (-7/25)*x + (-333/725)*y + (19873/21025)*z + (-554613/609725)*u + (6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-21/29) (20/29) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (-7/25)*x + (-357/1325)*y + (51793/70225)*z + (-3658557/3721925)*u + (183783593/197262025)*w ≤ 1 := by
  have h₀ := h (-45/53) (28/53) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (7/25)*x + (-644/725)*y + (19873/21025)*z + (-253316/609725)*u + (-6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (21/29)*x + (-17/145)*y + (-627/725)*z + (-3337/3625)*u + (-4347/18125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (21/29) (20/29) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom29 : (-9/41)*x + (-528/697)*y + (11049/11849)*z + (-24192/201433)*u + (-2806089/3424361)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom30 : (9/41)*x + (-187/205)*y + (897/1025)*z + (-707/5125)*u + (-18183/25625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom31 : (9/41)*x + (-1020/1189)*y + (33231/34481)*z + (-471420/999949)*u + (-9090471/28998521)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ (11/10)) : bound t := by
  intro x y z u w h
  have c0 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
    linarith only [atom6 h]
  have c1 : 1*x + (29/40)*y + (9/20)*z + (7/40)*u + (-1/10)*w ≤ 1 := by
    linarith only [atom6 h, atom7 h, atom8 h, atom9 h, atom10 h]
  have c2 : 1*x + (9/20)*y + (31/900)*z + (-37/150)*u + (-59/150)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom10 h]
  have c3 : 1*x + (7/40)*y + (-37/150)*z + (-4511/12000)*u + (-971/3000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom8 h, atom9 h, atom10 h]
  have c4 : 1*x + (-1/10)*y + (-59/150)*z + (-971/3000)*u + (-10459/75000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have hl : 0 ≤ t-0 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (11/10)-t := sub_nonneg.mpr ht₁
  have hb : functional t x y z u w ≤ 1 := by
    dsimp only [functional]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (10000/14641) * (t-0)^0 * ((11/10)-t)^4)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (40000/14641) * (t-0)^1 * ((11/10)-t)^3)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (60000/14641) * (t-0)^2 * ((11/10)-t)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (40000/14641) * (t-0)^3 * ((11/10)-t)^1)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (10000/14641) * (t-0)^4 * ((11/10)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4
  exact (mul_le_of_le_one_right ht₀ hb).trans (by linarith [Real.add_one_le_exp (t-1)])

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : 4 ≤ t) (ht₁ : t ≤ 9) : bound t := by
  intro x y z u w h
  have c0 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (251069/12500) := by
    linarith only [atom6 h, atom18 h, atom22 h, atom29 h, atom30 h]
  have c1 : 5*x + (-19)*y + (95/3)*z + (-41/3)*u + (-277/15)*w ≤ (251069/6250) := by
    linarith only [atom0 h, atom2 h, atom17 h, atom27 h, atom31 h]
  have c2 : 6*x + (-57/2)*y + (191/3)*z + (-107/2)*u + (-124/5)*w ≤ (4268173/50000) := by
    linarith only [atom3 h, atom12 h, atom14 h, atom19 h, atom24 h]
  have c3 : 7*x + (-81/2)*y + 119*z + (-325/2)*u + (111/5)*w ≤ (14813071/75000) := by
    linarith only [atom1 h, atom9 h, atom20 h, atom21 h, atom25 h]
  have c4 : 8*x + (-55)*y + 206*z + (-424)*u + (1696/5)*w ≤ (251069/480) := by
    linarith only [atom4 h, atom11 h, atom23 h, atom26 h, atom28 h]
  have c5 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (275422693/150000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-4 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 9-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (251069/12500) * tay (t-4) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (1/3125) * (t-4)^0 * (9-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (1/625) * (t-4)^1 * (9-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (2/625) * (t-4)^2 * (9-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (2/625) * (t-4)^3 * (9-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (1/625) * (t-4)^4 * (9-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (1/3125) * (t-4)^5 * (9-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((251069/12500) : ℝ) ≤ Real.exp (4-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (251069/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-4)+(4-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : 9 ≤ t) : bound t := by
  intro x y z u w h
  have c0 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (146475781/50000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have c1 : 1*x + (-17)*y + 127*z + (-539)*u + 1387*w ≤ (146475781/50000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c2 : 0*x + (-1)*y + 16*z + (-111)*u + 428*w ≤ (146475781/100000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c3 : 0*x + 0*y + (2/3)*z + (-10)*u + 64*w ≤ (146475781/300000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c4 : 0*x + 0*y + 0*z + (-1/3)*u + (14/3)*w ≤ (146475781/1200000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c5 : 0*x + 0*y + 0*z + 0*u + (2/15)*w ≤ (146475781/6000000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-9 := sub_nonneg.mpr ht₀
  have hb : t * functional t x y z u w ≤ (146475781/50000) * tay (t-9) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (t-9)^0)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (t-9)^1)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (t-9)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (t-9)^3)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (t-9)^4)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (t-9)^5)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((146475781/50000) : ℝ) ≤ Real.exp (9-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (146475781/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-9)+(9-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem mo_297054_R1_H1_R1_H2_case1Proof : OMA.R_mo_297054_R1_H1_R1_H2_R1.H1 := by
  intro t y0 y1 y2 y3 ht htr ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  rcases htr with h | h
  · exact interval0 t ht.le h
  · rcases le_total t 9 with h9 | h9
    · exact interval1 t h h9
    · exact interval2 t h9

end OMACombCase1


namespace OMACombCase2


-- Source of the Schur recurrence and target expression: merged reduction
-- reductions/mo-297054.R1.H1.R1.H2.R1.lean (Apache-2.0).
-- The five-state energy identity bounds the coefficient polynomial on the unit circle.

namespace Fifth

open Complex

private noncomputable def gap (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private lemma gap_nonneg {a : ℂ} (h : ‖a‖ ≤ 1) : 0 ≤ gap a := by
  dsimp [gap]
  nlinarith [norm_nonneg a]

private lemma split_energy (a x y : ℂ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * ‖x - starRingEnd ℂ a * y‖ ^ 2 =
      ‖x‖ ^ 2 + gap a * ‖y‖ ^ 2 := by
  simp only [gap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma split_extra (a x y : ℂ) (k : ℝ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * (‖x - starRingEnd ℂ a * y‖ ^ 2 + k) =
      ‖x‖ ^ 2 + gap a * (‖y‖ ^ 2 + k) := by
  linear_combination split_energy a x y

private structure V where
  x : ℂ
  y : ℂ
  z : ℂ
  u : ℂ
  w : ℂ

private noncomputable def energy (a b c d : ℂ) (p : V) : ℝ :=
  ‖p.x‖ ^ 2 + gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
    gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2)))

private noncomputable def step (a b c d e v : ℂ) (p : V) : V :=
  let x := p.x - starRingEnd ℂ a * p.y
  let y := x - starRingEnd ℂ b * p.z
  let z := y - starRingEnd ℂ c * p.u
  let u := z - starRingEnd ℂ d * p.w
  ⟨v * (a * p.x + (gap a : ℂ) * p.y), b * x + (gap b : ℂ) * p.z,
    c * y + (gap c : ℂ) * p.u, d * z + (gap d : ℂ) * p.w, e * u⟩

private lemma conserved (a b c d e v : ℂ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (p : V) :
    energy a b c d (step a b c d e v p) = energy a b c d p := by
  dsimp only [energy, step]
  rw [norm_mul v, hv, one_mul, norm_mul e, he, one_mul,
    split_energy, split_extra, split_extra, split_extra]

private noncomputable def initial : V := ⟨1, 0, 0, 0, 0⟩

private lemma iterate_bound (a b c d e v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖((step a b c d e v)^[n] initial).x‖ ≤ 1 := by
  have h (k : ℕ) : energy a b c d ((step a b c d e v)^[k] initial) = 1 := by
    induction k with
    | zero => simp [energy, initial]
    | succ k ih => rwa [Function.iterate_succ_apply', conserved a b c d e v he hv]
  have ha' := gap_nonneg ha
  have hb' := gap_nonneg hb
  have hc' := gap_nonneg hc
  have hd' := gap_nonneg hd
  have hrest (p : V) : 0 ≤ gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
      gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2))) := by positivity
  have hn := h n
  dsimp only [energy] at hn
  nlinarith [hrest ((step a b c d e v)^[n] initial)]

private noncomputable def val (A B C D E v : ℂ) := A + v * (B + v * (C + v * (D + v * E)))

private def coeffTest (x y z u w : ℝ) : Prop :=
  ∀ p q r s : ℝ, p^2 + q^2 = 1 → r^2 + s^2 = 1 →
    r*x + (r*p-s*q)*y + (r*(p^2-q^2)-s*(2*p*q))*z +
    (r*(p^3-3*p*q^2)-s*(3*p^2*q-q^3))*u +
    (r*(p^4-6*p^2*q^2+q^4)-s*(4*p^3*q-4*p*q^3))*w ≤ 1

private lemma re_test (A B C D E : ℂ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖val A B C D E v‖ ≤ 1) (m : ℂ) (hm : ‖m‖ = 1) :
    coeffTest (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re := by
  intro p q r s hv hu
  let v : ℂ := ⟨p,q⟩
  let u : ℂ := ⟨r,s⟩
  have hv' : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [v, sq] using hv
    nlinarith [norm_nonneg v]
  have hu' : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [u, sq] using hu
    nlinarith [norm_nonneg u]
  have hh (i j : ℂ) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
      (j * m * val A B C D E i).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    simpa only [norm_mul, hj, hm, one_mul] using h i hi
  have h₁ := hh v u hv' hu'
  have h₂ := hh (starRingEnd ℂ v) (starRingEnd ℂ u)
    ((Complex.norm_conj _).trans hv') ((Complex.norm_conj _).trans hu')
  simp only [val, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, v, u] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

private lemma phase (z : ℂ) : ∃ m : ℂ, ‖m‖ = 1 ∧ (m*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
    field_simp

private noncomputable def functional (t x y z u w : ℝ) : ℝ := x + (1-t)*y +
    (1-2*t+2*t^2/3)*z + (1-3*t+2*t^2-t^3/3)*u +
    (1-4*t+4*t^2-4*t^3/3+2*t^4/15)*w

private def bound (t : ℝ) : Prop :=
  ∀ x y z u w : ℝ, coeffTest x y z u w →
    t * functional t x y z u w ≤ Real.exp (t-1)

private noncomputable def tay (v : ℝ) : ℝ :=
  1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120

private lemma tay_exp {v : ℝ} (hv : 0 ≤ v) : tay v ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  dsimp [tay]
  linarith only [h]


set_option maxHeartbeats 3000000 in
private lemma geometry (t y0 : ℝ) (y1 y2 y3 : ℂ) (htest : bound t)
    (ha : 0 ≤ y0) (ha' : y0 ≤ 1) (hb : ‖y1‖ ≤ 1) (hc : ‖y2‖ ≤ 1) (hd : ‖y3‖ ≤ 1) :
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1) := by
  intro s0 s1 s2 c0 c1 c2 h2_1 h2_2 h1_1 h1_2 h1_3 g0 g1 g2 g3 g4 S
  let R := (1-y0^2)*(1-‖y1‖^2)*(1-‖y2‖^2)*(1-‖y3‖^2)
  obtain ⟨m, hm, hmS⟩ := phase S
  let e := starRingEnd ℂ m
  have he : ‖e‖ = 1 := (Complex.norm_conj _).trans hm
  have hme : m * e = 1 := by simp [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
  let A := (R : ℂ) * e + g4
  let B := 2 * (g0 * g3 + g1 * g2)
  let C := 3 * (g0^2 * g2 + g0 * g1^2)
  let D := 4 * (g0^3 * g1)
  let E := g0^5
  have haC : ‖(y0 : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ha] using ha'
  have hval (v : ℂ) (hv : ‖v‖ = 1) : ‖val A B C D E v‖ ≤ 1 := by
    have h := iterate_bound (y0 : ℂ) y1 y2 y3 e v haC hb hc hd he hv 5
    have hid : ((step (y0 : ℂ) y1 y2 y3 e v)^[5] initial).x = v * val A B C D E v := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step, initial,
        A, B, C, D, E, R, val, gap, s0, s1, s2, c0, c1, c2, h2_1, h2_2, h1_1, h1_2, h1_3, g0, g1, g2, g3, g4,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
      ring
    rwa [hid, norm_mul, hv, one_mul] at h
  have h := htest _ _ _ _ _ (re_test A B C D E hval m hm)
  have hid : functional t (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re =
      R + (m*S).re := by
    have hA : m*A = (R : ℂ) + m*g4 := by
      dsimp only [A]
      linear_combination (R : ℂ) * hme
    rw [hA]
    simp only [functional, B, C, D, E, S, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rwa [hid, hmS] at h


-- Each test below takes the average of two conjugate circle evaluations.
section CircleTests
variable {x y z u w : ℝ} (h : coeffTest x y z u w)
include h

private lemma atom0 : 0*x + (-1)*y + 0*z + 1*u + 0*w ≤ 1 := by
  have h₀ := h 0 1 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (-24/25)*z + (-44/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-3/5)*y + (-24/25)*z + (-117/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom4 : 1*x + (-1)*y + 1*z + (-1)*u + 1*w ≤ 1 := by
  have h₀ := h (-1) 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom5 : 1*x + 0*y + (-1)*z + 0*u + 1*w ≤ 1 := by
  have h₀ := h 0 1 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom6 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
  have h₀ := h 1 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom7 : 1*x + (-4/5)*y + (7/25)*z + (44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom8 : 1*x + (-3/5)*y + (-7/25)*z + (117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom9 : 1*x + (3/5)*y + (-7/25)*z + (-117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom10 : 1*x + (-12/13)*y + (119/169)*z + (-828/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (-12/13) (5/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : 1*x + (-15/17)*y + (161/289)*z + (-495/4913)*u + (-31679/83521)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : 1*x + (7/25)*y + (-527/625)*z + (-11753/15625)*u + (164833/390625)*w ≤ 1 := by
  have h₀ := h (7/25) (24/25) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-4/5)*x + (-3/5)*y + (4/5)*z + (3/5)*u + (-4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-3/5)*x + (-4/5)*y + (3/5)*z + (4/5)*u + (-3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (3/5)*x + (-4/5)*y + (-3/5)*z + (4/5)*u + (3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (3/5)*x + (-1)*y + (3/5)*z + (7/25)*u + (-117/125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (3/5)*x + (-7/25)*y + (-117/125)*z + (-527/625)*u + (-237/3125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (3/5)*x + (-33/65)*y + (-837/845)*z + (-2793/10985)*u + (113523/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (4/5)*x + (-3/5)*y + (-4/5)*z + (3/5)*u + (4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (4/5)*x + (-1)*y + (4/5)*z + (-7/25)*u + (-44/125)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (4/5)*x + (-24/25)*y + (44/125)*z + (336/625)*u + (-3116/3125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (4/5)*x + (-16/65)*y + (-836/845)*z + (-5656/10985)*u + (84724/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (12/13)*x + (-5/13)*y + (-12/13)*z + (5/13)*u + (12/13)*w ≤ 1 := by
  have h₀ := h 0 1 (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (12/13)*x + (-56/65)*y + (36/325)*z + (1184/1625)*u + (-8004/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (12/13)*x + (-120/169)*y + (-828/2197)*z + (28560/28561)*u + (-145668/371293)*w ≤ 1 := by
  have h₀ := h (-5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (12/13)*x + 0*y + (-12/13)*z + (-120/169)*u + (828/2197)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (12/13)*x + (21/221)*y + (-3132/3757)*z + (-56181/63869)*u + (6252/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : (11/10) ≤ t) (ht₁ : t ≤ (5/4)) : bound t := by
  intro x y z u w h
  have c0 : (11/10)*x + (-11/100)*y + (-649/1500)*z + (-10681/30000)*u + (-115049/750000)*w ≤ (110517/100000) := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have c1 : (113/100)*x + (-73/500)*y + (-6931/15000)*z + (-53921/150000)*u + (-40643/300000)*w ≤ (11383251/10000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (29/25)*x + (-737/4000)*y + (-29461/60000)*z + (-43231/120000)*u + (-13757/120000)*w ≤ (938178813/800000000) := by
    linarith only [atom7 h, atom8 h, atom13 h, atom27 h, atom28 h]
  have c3 : (119/100)*x + (-899/4000)*y + (-12463/24000)*z + (-8597/24000)*u + (-4367/48000)*w ≤ (19334838633/16000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c4 : (61/50)*x + (-107/400)*y + (-41/75)*z + (-6781/19200)*u + (-1241/19200)*w ≤ (797122318839/640000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c5 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (16435511451777/12800000000000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have hl : 0 ≤ t-(11/10) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/4)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (110517/100000) * tay (t-(11/10)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^0 * ((5/4)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^1 * ((5/4)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^2 * ((5/4)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^3 * ((5/4)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^4 * ((5/4)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^5 * ((5/4)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((110517/100000) : ℝ) ≤ Real.exp ((11/10)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (11/10)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (110517/100000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(11/10))+((11/10)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : (5/4) ≤ t) (ht₁ : t ≤ (3/2)) : bound t := by
  intro x y z u w h
  have c0 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (64201/50000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have c1 : (13/10)*x + (-31/80)*y + (-37/60)*z + (-1273/3840)*u + (47/3840)*w ≤ (1348221/1000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (27/20)*x + (-15/32)*y + (-631/960)*z + (-99/320)*u + (43/640)*w ≤ (22662953/16000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom24 h, atom27 h]
  have c3 : (7/5)*x + (-89/160)*y + (-111/160)*z + (-89/320)*u + (41/320)*w ≤ (285887053/192000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c4 : (29/20)*x + (-13/20)*y + (-29/40)*z + (-19/80)*u + (31/160)*w ≤ (801934691/512000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c5 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (10129697981/6144000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have hl : 0 ≤ t-(5/4) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (3/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (64201/50000) * tay (t-(5/4)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 1024 * (t-(5/4))^0 * ((3/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 5120 * (t-(5/4))^1 * ((3/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 10240 * (t-(5/4))^2 * ((3/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 10240 * (t-(5/4))^3 * ((3/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 5120 * (t-(5/4))^4 * ((3/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 1024 * (t-(5/4))^5 * ((3/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((64201/50000) : ℝ) ≤ Real.exp ((5/4)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/4)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (64201/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/4))+((5/4)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : (3/2) ≤ t) (ht₁ : t ≤ 2) : bound t := by
  intro x y z u w h
  have c0 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (20609/12500) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c1 : (8/5)*x + (-19/20)*y + (-4/5)*z + (-7/80)*u + (2/5)*w ≤ (226699/125000) := by
    linarith only [atom10 h, atom23 h, atom24 h, atom25 h, atom26 h]
  have c2 : (17/10)*x + (-47/40)*y + (-33/40)*z + (1/20)*u + (11/20)*w ≤ (1999073/1000000) := by
    linarith only [atom10 h, atom19 h, atom23 h, atom24 h, atom26 h]
  have c3 : (9/5)*x + (-57/40)*y + (-49/60)*z + (9/40)*u + (7/10)*w ≤ (13251587/6000000) := by
    linarith only [atom3 h, atom4 h, atom7 h, atom18 h, atom20 h]
  have c4 : (19/10)*x + (-17/10)*y + (-23/30)*z + (13/30)*u + (5/6)*w ≤ (58715041/24000000) := by
    linarith only [atom2 h, atom3 h, atom4 h, atom7 h, atom20 h]
  have c5 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (130475579/48000000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have hl : 0 ≤ t-(3/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 2-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (20609/12500) * tay (t-(3/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-(3/2))^0 * (2-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-(3/2))^1 * (2-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-(3/2))^2 * (2-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-(3/2))^3 * (2-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-(3/2))^4 * (2-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-(3/2))^5 * (2-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((20609/12500) : ℝ) ≤ Real.exp ((3/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (3/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (20609/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(3/2))+((3/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval3 (t : ℝ) (ht₀ : 2 ≤ t) (ht₁ : t ≤ (5/2)) : bound t := by
  intro x y z u w h
  have c0 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (67957/25000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have c1 : (21/10)*x + (-23/10)*y + (-17/30)*z + (9/10)*u + (31/30)*w ≤ (747527/250000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c2 : (11/5)*x + (-21/8)*y + (-5/12)*z + (139/120)*u + (11/10)*w ≤ (6591829/2000000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c3 : (23/10)*x + (-119/40)*y + (-5/24)*z + (43/30)*u + (67/60)*w ≤ (43696351/12000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c4 : (12/5)*x + (-67/20)*y + (1/15)*z + (137/80)*u + (16/15)*w ≤ (193609493/48000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c5 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (430235767/96000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have hl : 0 ≤ t-2 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (67957/25000) * tay (t-2) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-2)^0 * ((5/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-2)^1 * ((5/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-2)^2 * ((5/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-2)^3 * ((5/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-2)^4 * ((5/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-2)^5 * ((5/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((67957/25000) : ℝ) ≤ Real.exp (2-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (67957/25000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-2)+(2-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval4 (t : ℝ) (ht₀ : (5/2) ≤ t) (ht₁ : t ≤ 4) : bound t := by
  intro x y z u w h
  have c0 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (56021/12500) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c1 : (14/5)*x + (-99/20)*y + (22/15)*z + (667/240)*u + (11/20)*w ≤ (728273/125000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c2 : (31/10)*x + (-51/8)*y + (383/120)*z + (52/15)*u + (-11/20)*w ≤ (7674877/1000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c3 : (17/5)*x + (-321/40)*y + (349/60)*z + (431/120)*u + (-27/10)*w ≤ (20559707/2000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c4 : (37/10)*x + (-99/10)*y + (287/30)*z + (71/30)*u + (-59/10)*w ≤ (112658231/8000000) := by
    linarith only [atom6 h, atom14 h, atom15 h, atom17 h, atom21 h]
  have c5 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (319935931/16000000) := by
    linarith only [atom1 h, atom6 h, atom17 h]
  have hl : 0 ≤ t-(5/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 4-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (56021/12500) * tay (t-(5/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (32/243) * (t-(5/2))^0 * (4-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (160/243) * (t-(5/2))^1 * (4-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (320/243) * (t-(5/2))^2 * (4-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (320/243) * (t-(5/2))^3 * (4-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (160/243) * (t-(5/2))^4 * (4-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (32/243) * (t-(5/2))^5 * (4-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((56021/12500) : ℝ) ≤ Real.exp ((5/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (56021/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/2))+((5/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem mo_297054_R1_H1_R1_H2_case2Proof : OMA.R_mo_297054_R1_H1_R1_H2_R1.H2 := by
  intro t y0 y1 y2 y3 ht ht' ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  have lo := ht.le
  rcases le_total t ((5/4) : ℝ) with hi | lo
  · exact interval0 t lo hi
  rcases le_total t ((3/2) : ℝ) with hi | lo
  · exact interval1 t lo hi
  rcases le_total t (2 : ℝ) with hi | lo
  · exact interval2 t lo hi
  rcases le_total t ((5/2) : ℝ) with hi | lo
  · exact interval3 t lo hi
  exact interval4 t lo ht'.le

end OMACombCase2


theorem mo_297054_R1_H1_case2Proof : OMA.R_mo_297054_R1_H1_R1.H2 :=
  OMA.R_mo_297054_R1_H1_R1_H2_R1.main OMACombCase1.mo_297054_R1_H1_R1_H2_case1Proof OMACombCase2.mo_297054_R1_H1_R1_H2_case2Proof

end OMACombCase2


theorem OMA.solution : OMA.R_mo_297054_R1.H1 :=
  OMA.R_mo_297054_R1_H1_R1.main OMACombCase1.mo_297054_R1_H1_case1Proof OMACombCase2.mo_297054_R1_H1_case2Proof
