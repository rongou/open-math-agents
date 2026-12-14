import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H1.R1.H1 (`prop:new-mass` H1:
`lem:mobius-deformation` + `eq:new-parseval` + `lem:exterior-coefficients` at `k = 1` +
`lem:hypergeometric-connection`).

We split H1 into three clean, self-contained analytical leaves:
- H1 (`lem:mobius-deformation` + `eq:new-parseval` truncated at `k = 0, 1`): existence of the
  boundary Mobius family `F` and normalized interior family `P(r, t)` on `|β| < 1`, finiteness
  of `lemniscateLength q`, coefficient convergence as `r → 1⁻`, integrability of deformed
  lengths, and the pre-limit Parseval lower bound keeping the `k = 0` and `k = 1` energies with
  explicit `A_1(z) = (1 / 2) * Q_q'(z)`.
- H2 (`lem:exterior-coefficients` at `k = 1`): weighted exterior Parseval lower bound relating
  the `k = 1` energy `∫_{∂E_1(q)} |(1/2) Q_q'(z)|^2 dμH[1] - 2π a^2` to `2π b^2 |h_n(q)|^2`,
  expressed via the exterior contour integral for `h_n(q)`.
- H3 (`lem:hypergeometric-connection` + model length `lemniscateLength (X ^ n - 1)`): as
  `u → 1⁻`, `(1 - u)^(-x) * L(X^n - 1) - 2π * ₂F₁(a, a; 1; u) → -2π Γ(-x) / Γ(b)^2`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real

/-- Mobius deformation family `(F, P)` on `|β| < 1` with boundary critical values, coefficient
convergence at non-exceptional directions, integrability of deformed lemniscate lengths, and
the pre-limit Parseval lower bound (`eq:new-parseval`) retaining the `k = 0` and `k = 1`
terms with `A_1(z) = (1/2) Q_q'(z)` where `q^2 = q' Q_q + R_q`, `deg R_q ≤ n - 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∃ z w, q.derivative.IsRoot z ∧ q.derivative.IsRoot w ∧ q.eval z ≠ q.eval w) →
    ∃ (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]),
      lemniscateLength q ≠ ⊤ ∧
      (∀ t : ℝ, (∀ z, q.derivative.IsRoot z → cexp (t * I) * q.eval z ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧
        (∀ z, q.derivative.IsRoot z → ∃ y, (F t).derivative.IsRoot y ∧
          (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) ∧
        ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
          ((P r t).comp (C (((1 - r ^ 2) ^ x : ℝ) : ℂ) * X) +
            C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y, (P r t).derivative.IsRoot y → ∃ z, q.derivative.IsRoot z ∧
            (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) ∧
        (lemniscateLength q).toReal +
          ((∫ z in {z : ℂ | ‖q.eval z‖ = 1},
              ‖(1 / 2 : ℂ) *
                (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
                ∂(μH[1])) - 2 * π * a ^ 2) * r ^ 2 ≤
          2 * π + (1 - r ^ 2) ^ (-x) *
            ((1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (lemniscateLength (P r t)).toReal) -
          2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
            (r ^ 2) ^ j)

/-- Weighted exterior Parseval lower bound at `k = 1` (`lem:exterior-coefficients` at `k = 1`):
for `A_1(z) = (1/2) Q_q'(z)`, the excess weighted energy `∫_{∂E_1(q)} |A_1|^2 dμH[1] - 2π a^2`
is bounded below by `2π b^2 |h_n(q)|^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∃ z w, q.derivative.IsRoot z ∧ q.derivative.IsRoot w ∧ q.eval z ≠ q.eval w) →
    2 * π * b ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * π)) ^ 2 ≤
    (∫ z in {z : ℂ | ‖q.eval z‖ = 1},
      ‖(1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
        ∂(μH[1])) - 2 * π * a ^ 2

/-- Hypergeometric connection asymptotic plus exact model lemniscate length
(`lem:hypergeometric-connection` combined with `L(X^n - 1) = 2^x B(1/2, x/2)`):
as `u → 1⁻`, `(1 - u)^(-x) * L(X^n - 1) - 2π * ₂F₁(a, a; 1; u) → -2π Γ(-x) / Γ(b)^2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
  Tendsto (fun u : ℝ =>
      (1 - u) ^ (-x) * (lemniscateLength (X ^ n - 1)).toReal -
      2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j)
    (nhdsWithin 1 (Iio 1))
    (nhds (-2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn
  dsimp only
  intro q hqm hqd hqc hqcrit hqdist
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  obtain ⟨F, P, hq_fin, hF, hP_all⟩ := h1 n hn q hqm hqd hqc hqcrit hqdist
  have hE1 : 2 * π * b ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * π)) ^ 2 ≤
    (∫ z in {z : ℂ | ‖q.eval z‖ = 1},
      ‖(1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
        ∂(μH[1])) - 2 * π * a ^ 2 :=
    h2 n hn q hqm hqd hqc hqcrit hqdist
  have hHyp := h3 n hn
  refine ⟨F, P, hq_fin, hF, fun r hr => ⟨(hP_all r hr).1, (hP_all r hr).2.1⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hHyp ε hε
  set r₀ : ℝ := max (1 / 2 : ℝ) (1 - δ / 2)
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    exact max_lt (by norm_num) (by linarith)
  refine ⟨r₀, hr₀_mem, fun r hr => ?_⟩
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hr₀_mem.1 hr.1, hr.2⟩
  have hr_gt_sub : 1 - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_mem.1, hr_mem.2]
  have hr2_dist : dist (r ^ 2) 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    nlinarith [hr_mem.2, hr_gt_sub]
  have hHyp_r := hδ hr2_lt hr2_dist
  rw [Real.dist_eq] at hHyp_r
  have hHyp_ub :
      (1 - r ^ 2) ^ (-x) * (lemniscateLength (X ^ n - 1)).toReal -
      2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
        (r ^ 2) ^ j ≤
      -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 + ε := by
    linarith [(abs_lt.mp hHyp_r).2]
  have hInt : IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) :=
    (hP_all r hr_mem).2.1
  have hParseval := (hP_all r hr_mem).2.2
  have hE1_r : 2 * π * b ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * π)) ^ 2 * r ^ 2 ≤
    ((∫ z in {z : ℂ | ‖q.eval z‖ = 1},
      ‖(1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
        ∂(μH[1])) - 2 * π * a ^ 2) * r ^ 2 :=
    mul_le_mul_of_nonneg_right hE1 (sq_nonneg r)
  have hpi_pos : (0 : ℝ) < 2 * π := by positivity
  have hInt_eq :
      (1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (1 - r ^ 2) ^ (-x) *
        ((lemniscateLength (X ^ n - 1)).toReal - (lemniscateLength (P r t)).toReal) =
      (1 - r ^ 2) ^ (-x) * (lemniscateLength (X ^ n - 1)).toReal -
      (1 - r ^ 2) ^ (-x) *
        ((1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (lemniscateLength (P r t)).toReal) := by
    rw [integral_const_mul]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * π))) :=
      ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    have hconst_int : IntegrableOn (fun _ : ℝ => (lemniscateLength (X ^ n - 1)).toReal)
        (Ioo 0 (2 * π)) := integrable_const _
    rw [integral_sub hconst_int hInt, setIntegral_const, smul_eq_mul]
    have hvol : volume.real (Ioo (0 : ℝ) (2 * π)) = 2 * π := by
      rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hpi_pos.le]
    rw [hvol]
    field_simp [hpi_pos.ne']
  have hneg : -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 =
      -(2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2) := by ring
  rw [hneg] at hHyp_ub
  dsimp only [x, a, b] at hE1_r hInt_eq hHyp_ub ⊢
  linarith [hParseval, hE1_r, hInt_eq, hHyp_ub]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
