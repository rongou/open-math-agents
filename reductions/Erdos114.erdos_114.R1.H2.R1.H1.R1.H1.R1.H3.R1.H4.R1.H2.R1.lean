import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
Reduction of `Erdos114.erdos_114.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2` into two leaves:
- `H1`: Given the universal closed-disk lemniscate length bound `2π + 2n` for centered monic
  degree-`n` (`6 ≤ n`) polynomials with critical values in `closedBall 0 1`, prove `P 1` has
  exterior inverse coefficients `h (j + 2)` with `∑' j, ‖h (j + 2)‖ ^ 2 ≤ n / π` and the
  fibre-average identity `eq:curvature-fibre-average`.
- `H2`: Universal closed-disk lemniscate length bound `lemniscateLength Q ≤ ENNReal.ofReal (2π + 2n)`
  for `6 ≤ n`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

open Polynomial MeasureTheory Set

def H1 : Prop :=
  (∀ n : ℕ, 6 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ))) →
  ∀ n : ℕ, 6 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (1 / 1000 : ℝ) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ,
      Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2) ∧
      (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ θ : ℝ,
        S (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ))

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
