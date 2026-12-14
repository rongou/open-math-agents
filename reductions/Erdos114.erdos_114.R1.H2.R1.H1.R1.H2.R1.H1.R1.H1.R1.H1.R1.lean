import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
(`lem:mobius-deformation` + `eq:new-parseval` truncated at `k = 0, 1`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1` into two self-contained analytical leaves (< 450 KiB each):
- `H1`: Complex Mobius deformation ODE, boundary limit `F t` (`r → 1⁻`), interior family `P r t`,
  exterior flow `Φ_t` on `1 < ‖q.eval z‖ < s`, and the disk Parseval power series with `A₁ = (1/2) Q_q'`.
- `H2`: Geometric lemniscate length finiteness/continuity, `R → 1⁺` weighted boundary integral
  lower bound for `‖A₁‖^2`, and the pre-limit Parseval lower bound keeping `k = 0` and `k = 1`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real

/-- Complex Mobius deformation family `(F, P)` with boundary limit `F t` at regular directions,
interior critical-value transport `P r t`, and exterior flow/Parseval specification. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∃ (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]),
      (∀ t : ℝ, (∀ z, q.derivative.IsRoot z → cexp (t * I) * q.eval z ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧
        (∀ z, q.derivative.IsRoot z → ∃ y, (F t).derivative.IsRoot y ∧
          (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) ∧
        ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) * ((P r t).comp (C (((1 - r ^ 2) ^ x : ℝ) : ℂ) * X) + C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y, (P r t).derivative.IsRoot y → ∃ z, q.derivative.IsRoot z ∧
            (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
        (∀ m : Fin n, Continuous fun t : ℝ => (P r t).coeff m) ∧
        ∃ (s : ℝ) (Φ : ℝ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]), 1 < s ∧ r * s < 1 ∧
          (∀ t : ℝ, InjOn (Φ t) {z : ℂ | ‖q.eval z‖ < s}) ∧
          (∀ t : ℝ, ∀ z : ℂ, ‖q.eval z‖ < s → (P r t).eval ((((1 - r ^ 2) ^ x : ℝ) : ℂ) * Φ t z) = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
          (∀ t : ℝ, ∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s → DifferentiableAt ℂ (Φ t) z) ∧
          ContinuousOn (fun p : ℝ × ℂ => deriv (Φ p.1) p.2) (univ ×ˢ {z : ℂ | 1 < ‖q.eval z‖ ∧ ‖q.eval z‖ < s}) ∧
          A_poly 0 = 1 ∧
          A_poly 1 = C (1 / 2 : ℂ) * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative ∧
          (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧ ‖(A_poly k).coeff (n * k)‖ ^ 2 = ((∏ i ∈ Finset.range k, ((1 + x) / 2 + (i : ℝ))) / (k.factorial : ℝ)) ^ 2) ∧
          (∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s → HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖deriv (Φ t) z‖)))

/-- From a Mobius deformation family `P`, conclude `lemniscateLength q ≠ ⊤`,
integrability of `(lemniscateLength (P r t)).toReal`, and the `k = 0, 1` pre-limit Parseval bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ P : ℝ → ℝ → ℂ[X],
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n) ∧
        (∀ m : Fin n, Continuous fun t : ℝ => (P r t).coeff m) ∧
        ∃ (s : ℝ) (Φ : ℝ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]), 1 < s ∧ r * s < 1 ∧
          (∀ t : ℝ, InjOn (Φ t) {z : ℂ | ‖q.eval z‖ < s}) ∧
          (∀ t : ℝ, ∀ z : ℂ, ‖q.eval z‖ < s → (P r t).eval ((((1 - r ^ 2) ^ x : ℝ) : ℂ) * Φ t z) = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
          (∀ t : ℝ, ∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s → DifferentiableAt ℂ (Φ t) z) ∧
          ContinuousOn (fun p : ℝ × ℂ => deriv (Φ p.1) p.2) (univ ×ˢ {z : ℂ | 1 < ‖q.eval z‖ ∧ ‖q.eval z‖ < s}) ∧
          A_poly 0 = 1 ∧
          A_poly 1 = C (1 / 2 : ℂ) * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative ∧
          (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧ ‖(A_poly k).coeff (n * k)‖ ^ 2 = ((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ)) ^ 2) ∧
          (∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s → HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖deriv (Φ t) z‖))) →
      lemniscateLength q ≠ ⊤ ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) ∧
        (lemniscateLength q).toReal + ((∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖(1 / 2 : ℂ) * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2 ∂(μH[1])) - 2 * π * a ^ 2) * r ^ 2 ≤
          2 * π + (1 - r ^ 2) ^ (-x) * ((1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (lemniscateLength (P r t)).toReal) - 2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * (r ^ 2) ^ j

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn
  dsimp only
  intro q hqm hqd hqc hqcrit _hqdist
  obtain ⟨F, P, hF, hP⟩ := h1 n hn q hqm hqd hqc hqcrit
  obtain ⟨hq_fin, hP_rest⟩ := h2 n hn q hqm hqd hqc hqcrit P
    fun r hr => ⟨fun t => ⟨((hP r hr).1 t).1, ((hP r hr).1 t).2.1⟩, (hP r hr).2⟩
  refine ⟨F, P, hq_fin, hF, fun r hr => ⟨(hP r hr).1, (hP_rest r hr).1, (hP_rest r hr).2⟩⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
