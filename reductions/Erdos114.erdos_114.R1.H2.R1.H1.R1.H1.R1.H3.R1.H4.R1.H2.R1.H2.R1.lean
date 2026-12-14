import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
(`cor:universal-length-bound`: `lemniscateLength Q ≤ 2π - 2π Γ(-1/n) / Γ((1 - 1/n)/2)²` for `3 ≤ n`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2` into three clean,
self-contained analytical leaves following Teng Zhang (arXiv:2611.12830, Sections 3 and 6):
- `H1` (`lem:mobius-deformation` + `eq:new-parseval` truncated at `k = 0`): for centered monic
  degree-`n` `Q` with critical values in `closedBall 0 1`, `lemniscateLength Q ≠ ⊤` and there
  exists a Mobius deformation family `P r t` with critical values in `closedBall 0 1`, integrable
  lengths on `(0, 2π)`, and the `k = 0` Parseval upper bound involving `₂F₁(a, a; 1; r²)`.
- `H2` (`lem:local-model` + `lem:critical-compactness` for `‖Q'(z)‖ ≤ 1` critical values):
  the integral of `max 0 ((1 - r²)^(-1/n) * (L(P r t) - L(X^n - 1)))` over `(0, 2π)` vanishes
  as `r → 1⁻`.
- `H3` (`lem:hypergeometric-connection` + model length `L(X^n - 1)`): as `u → 1⁻`,
  `(1 - u)^(-1/n) * L(X^n - 1) - 2π * ₂F₁(a, a; 1; u) → -2π Γ(-1/n) / Γ(b)²`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real

/-- Mobius deformation family `P` on `0 < r < 1` with critical values in `closedBall 0 1`,
finiteness of `lemniscateLength Q`, integrability of deformed lengths on `(0, 2π)`, and the
`k = 0` Parseval bound (`eq:new-parseval`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1) →
    ∃ P : ℝ → ℝ → ℂ[X],
      lemniscateLength Q ≠ ⊤ ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          (∀ y : ℂ, (P r t).derivative.IsRoot y → ‖(P r t).eval y‖ ≤ 1) ∧
          (∀ y : ℂ, (P r t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
            (P r t).eval y = (Q.eval z - (r : ℂ) * cexp (-(t : ℂ) * I)) /
              (1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z))) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) ∧
        (lemniscateLength Q).toReal ≤
          2 * π + (1 - r ^ 2) ^ (-x) *
            ((1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (lemniscateLength (P r t)).toReal) -
          2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
            (r ^ 2) ^ j)

/-- Excess-length vanishing (`lem:local-model` combined with `lem:critical-compactness` for
polynomials with critical values in `closedBall 0 1`): the integral of the positive part
`max 0 ((1 - r²)^(-1/n) * (L(P r t) - L(X^n - 1)))` over `(0, 2π)` tends to `0` as `r → 1⁻`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n;
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1) →
    ∀ P : ℝ → ℝ → ℂ[X],
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          (∀ y : ℂ, (P r t).derivative.IsRoot y → ‖(P r t).eval y‖ ≤ 1) ∧
          (∀ y : ℂ, (P r t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
            (P r t).eval y = (Q.eval z - (r : ℂ) * cexp (-(t : ℂ) * I)) /
              (1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z))) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π))) →
      Tendsto (fun r : ℝ => ∫ t in Ioo 0 (2 * π),
          max 0 ((1 - r ^ 2) ^ (-x) *
            ((lemniscateLength (P r t)).toReal -
              (lemniscateLength (X ^ n - 1)).toReal)))
        (nhdsWithin 1 (Iio 1)) (nhds 0)

/-- Hypergeometric connection asymptotic plus exact model lemniscate length
(`lem:hypergeometric-connection` combined with `L(X^n - 1) = 2^x B(1/2, x/2)`):
as `u → 1⁻`, `(1 - u)^(-x) * L(X^n - 1) - 2π * ₂F₁(a, a; 1; u) → -2π Γ(-x) / Γ(b)^2`. -/
def H3 : Prop :=
  (∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
  Tendsto (fun u : ℝ =>
      (1 - u) ^ (-x) * (lemniscateLength (X ^ n - 1)).toReal -
      2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j)
    (nhdsWithin 1 (Iio 1))
    (nhds (-2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2))) ∧
  (∀ n : ℕ, 2 ≤ n →
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ (n : ℝ) / π)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn6 Q hQ hdQ hcQ hcrit
  have hn : 3 ≤ n := by omega
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  set L₀ : ℝ := (lemniscateLength (X ^ n - 1)).toReal
  set U : ℝ := 2 * π - 2 * π * Real.Gamma (-(1 / (n : ℝ))) /
    Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
  obtain ⟨P, hQ_fin, hP_all⟩ := h1 n hn Q hQ hdQ hcQ hcrit
  have hQ_le_U : (lemniscateLength Q).toReal ≤ U := by
   refine le_of_forall_pos_le_add fun ε hε => ?_
   have hHyp := h3.1 n hn
   obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hHyp (ε / 2) (half_pos hε)
   have hLoc := h2 n hn Q hQ hdQ hcQ hcrit P fun r hr => ⟨(hP_all r hr).1, (hP_all r hr).2.1⟩
   obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLoc (π * ε) (mul_pos Real.pi_pos hε)
   set r₁ : ℝ := max (1 / 2 : ℝ) (1 - δ₁ / 2)
   set r₂ : ℝ := max (1 / 2 : ℝ) (1 - δ₂ / 2)
   have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) 1 :=
     ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
   have hr₂_mem : r₂ ∈ Ioo (0 : ℝ) 1 :=
     ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
   set r_max : ℝ := max r₁ r₂
   have hr_max_lt1 : r_max < 1 := max_lt hr₁_mem.2 hr₂_mem.2
   set r : ℝ := (r_max + 1) / 2
   have hr_gt1 : r₁ < r := by
     have : r₁ ≤ r_max := le_max_left _ _
     dsimp only [r]; linarith
   have hr_gt2 : r₂ < r := by
     have : r₂ ≤ r_max := le_max_right _ _
     dsimp only [r]; linarith
   have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hr₁_mem.1 hr_gt1, by dsimp only [r]; linarith⟩
   have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_mem.1, hr_mem.2]
   have hr2_dist1 : dist (r ^ 2) 1 < δ₁ := by
     have hgt : 1 - δ₁ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt1
     rw [Real.dist_eq, abs_of_neg (by linarith)]
     nlinarith [hr_mem.2, hgt]
   have hHyp_r := hδ₁ hr2_lt hr2_dist1
   rw [Real.dist_eq] at hHyp_r
   have hHyp_ub :
       (1 - r ^ 2) ^ (-x) * L₀ -
       2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
         (r ^ 2) ^ j ≤
       -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 + ε / 2 := by
     linarith [(abs_lt.mp hHyp_r).2]
   have hr_dist2 : dist r 1 < δ₂ := by
     have hgt : 1 - δ₂ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt2
     rw [Real.dist_eq, abs_of_neg (by linarith [hr_mem.2])]
     linarith
   have hLoc_r := hδ₂ hr_mem.2 hr_dist2
   rw [Real.dist_eq, sub_zero] at hLoc_r
   have hLoc_ub :
       ∫ t in Ioo (0 : ℝ) (2 * π), max 0 ((1 - r ^ 2) ^ (-x) *
         ((lemniscateLength (P r t)).toReal - L₀)) ≤ π * ε :=
     (le_abs_self _).trans hLoc_r.le
   have hP_int : IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) :=
     (hP_all r hr_mem).2.1
   have hfin_vol : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * π))) :=
     ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
   have hdiff_int : IntegrableOn
       (fun t => (1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀))
       (Ioo (0 : ℝ) (2 * π)) :=
     (hP_int.sub (integrable_const L₀)).const_mul _
   have hmax_int : IntegrableOn
       (fun t => max 0 ((1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀)))
       (Ioo (0 : ℝ) (2 * π)) :=
     (integrable_const (0 : ℝ)).sup hdiff_int
   have hmono_int :
       ∫ t in Ioo (0 : ℝ) (2 * π), (1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀) ≤
       π * ε :=
     (setIntegral_mono_on hdiff_int hmax_int measurableSet_Ioo fun _ _ => le_max_right _ _).trans hLoc_ub
   have hpi_pos : (0 : ℝ) < 2 * π := by positivity
   have hInt_eq :
       (1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (1 - r ^ 2) ^ (-x) *
         ((lemniscateLength (P r t)).toReal - L₀) =
       (1 - r ^ 2) ^ (-x) *
         ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) -
       (1 - r ^ 2) ^ (-x) * L₀ := by
     rw [integral_const_mul, integral_sub hP_int (integrable_const L₀), setIntegral_const, smul_eq_mul]
     have hvol : volume.real (Ioo (0 : ℝ) (2 * π)) = 2 * π := by
       rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hpi_pos.le]
     rw [hvol]
     field_simp [hpi_pos.ne']
   have hmean_ub :
       (1 - r ^ 2) ^ (-x) *
         ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) -
       (1 - r ^ 2) ^ (-x) * L₀ ≤ ε / 2 := by
     rw [← hInt_eq]
     have h1 := mul_le_mul_of_nonneg_left hmono_int (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
     have h2 : (1 / (2 * π)) * (π * ε) = ε / 2 := by
       field_simp [Real.pi_pos.ne']
     exact h1.trans_eq h2
   have hParseval := (hP_all r hr_mem).2.2
   have hneg : -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 =
       -(2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2) := by ring
   rw [hneg] at hHyp_ub
   dsimp only [x, a, b, L₀, U] at hParseval hmean_ub hHyp_ub ⊢
   linarith
  have hU_bd : U ≤ 2 * π + 2 * (n : ℝ) := by
    have hsq := h3.2 n (by omega : 2 ≤ n)
    have hmul := mul_le_mul_of_nonneg_left hsq Real.two_pi_pos.le
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    have heq1 : U = 2 * π + 2 * π * (-(Real.Gamma (-x) / Real.Gamma b ^ 2)) := by
      dsimp only [U, x, b]; ring
    have heq2 : 2 * π * ((n : ℝ) / π) = 2 * (n : ℝ) := by field_simp [hpi_ne]
    linarith
  rw [← ENNReal.ofReal_toReal hQ_fin]
  exact ENNReal.ofReal_le_ofReal (hQ_le_U.trans hU_bd)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
