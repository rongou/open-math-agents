import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
(Universal Exterior Coefficient Bound `|h_n(Q)| ≤ sqrt(-Γ(-1/n) / Γ((1 - 1/n)/2)²)` for `3 ≤ n`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2` for `3 ≤ n` into:
- `H1` (`lem:exterior-parseval`, Kuznetsova–Tkachev): for centered monic degree-`n` `Q`
  with critical values in `closedBall 0 1`, `2π (1 + |h_n(Q)|²) ≤ lemniscateLength Q`.
- `H2` (`cor:universal-length-bound`): `lemniscateLength Q ≤ 2π - 2π Γ(-1/n) / Γ((1 - 1/n)/2)²`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set

/-- Exterior Parseval lower bound on lemniscate length via the degree-`n` exterior coefficient (`3 ≤ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2)) ≤
    Erdos114.lemniscateLength Q

/-- Universal upper bound on lemniscate length for centered monic polynomials with critical values
in the closed unit disk (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn Q hQ hdQ hcQ hcrit
  have hlow := h1 n hn Q hQ hdQ hcQ hcrit
  have hhigh := h2 n hn Q hQ hdQ hcQ hcrit
  have hle : ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
        Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) :=
    le_trans hlow hhigh
  set y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)
  set g : ℝ := Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hy_nonneg : 0 ≤ y := div_nonneg (norm_nonneg _) h2pi_pos.le
  have ha_pos : 0 < 2 * Real.pi * (1 + y ^ 2) := by positivity
  have hreal : 2 * Real.pi * (1 + y ^ 2) ≤ 2 * Real.pi - 2 * Real.pi * g := by
    have hb_nonneg : 0 ≤ 2 * Real.pi - 2 * Real.pi * g := by
      by_contra hb_neg
      push Not at hb_neg
      have hzero : ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) = 0 :=
        ENNReal.ofReal_of_nonpos hb_neg.le
      have hpos : (0 : ENNReal) < ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) :=
        ENNReal.ofReal_pos.mpr ha_pos
      have hle' : ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) ≤
          ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) := by
        simpa [y, g, mul_div_assoc] using hle
      rw [hzero] at hle'
      exact not_lt_of_ge hle' hpos
    have hle' : ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * g) := by
      simpa [y, g, mul_div_assoc] using hle
    exact (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle'
  have hy_sq : y ^ 2 ≤ -g := by
    have hmul : 2 * Real.pi * y ^ 2 ≤ 2 * Real.pi * (-g) := by linarith
    exact le_of_mul_le_mul_left hmul h2pi_pos
  have hsqrt : Real.sqrt (y ^ 2) ≤ Real.sqrt (-g) := Real.sqrt_le_sqrt hy_sq
  rwa [Real.sqrt_sq hy_nonneg] at hsqrt

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
