import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1
(B_2 holomorphic Moebius family F_beta on |beta| < 2/5 + exterior inverse expansion h_j(beta)
and fibre-average identity on |beta| <= 1/3 for all rho > 3/2).

Split into two independent, self-contained leaves:

- H1 (holomorphic Moebius ODE continuation F_beta on |beta| < 2/5): given monic centered
  degree-n F (n >= 28) with real critical values in [-1, 1] and the real Moebius flow P on
  [0, 1] with P 0 = F and P'(s) = i tau (P(s)^2 % P'(s)) for 0 < tau <= 1 / (128 n^2), there
  exists a holomorphic polynomial family F_beta on ball 0 (2/5) with F_0 = F, F_(i tau) = P 1,
  F_beta monic of degree n on ball 0 (2/5), all critical values of F_beta in closedBall 0 (5/3)
  for beta in ball 0 (2/5), and all critical values of F_beta in closedBall 0 (3/2) for beta in
  closedBall 0 (1/3).
- H2 (holomorphic exterior inverse expansion and fibre-average identity): for any degree-n
  (n >= 2) monic polynomial family F_beta holomorphic on ball 0 (2/5) whose critical values lie
  in closedBall 0 (5/3) on ball 0 (2/5) and in closedBall 0 (3/2) on closedBall 0 (1/3), there
  exist functions h_(j+2) holomorphic on ball 0 (2/5) such that for all beta in closedBall 0 (1/3)
  and rho > 3/2, sum_{j >= 0} |h_(j+2)(beta)| rho^(-(j+2)/n) converges and the fibre-average
  identity S (F_beta) (rho e^(i theta)) holds.

The main theorem obtains F_beta from H1, passes it to H2, and restricts the monic/degree-n
property from ball 0 (2/5) to closedBall 0 (1/3).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Polynomial

/-- Holomorphic Moebius ODE continuation F_beta on |beta| < 2/5 matching F at 0 and P 1 at i tau,
with critical values bounded by 5/3 on ball 0 (2/5) and by 3/2 on closedBall 0 (1/3). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    ∃ Fβ : ℂ → ℂ[X],
      Fβ 0 = F ∧
      Fβ (Complex.I * (τ : ℂ)) = P 1 ∧
      (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), (Fβ β).Monic ∧ (Fβ β).natDegree = n) ∧
      (∀ k : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff k) (Metric.ball (0 : ℂ) (2 / 5))) ∧
      (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
        ‖(Fβ β).eval x‖ ≤ 5 / 3) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
        ‖(Fβ β).eval x‖ ≤ 3 / 2)

/-- Holomorphic exterior inverse expansion h_(j+2) on |beta| < 2/5 and fibre-average identity on
|beta| <= 1/3 for all rho > 3/2, for any holomorphic monic degree-n polynomial family on
ball 0 (2/5) with critical values bounded by 5/3 on ball 0 (2/5) and by 3/2 on closedBall 0 (1/3). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Fβ : ℂ → ℂ[X],
    (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), (Fβ β).Monic ∧ (Fβ β).natDegree = n) →
    (∀ k : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff k) (Metric.ball (0 : ℂ) (2 / 5))) →
    (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
      ‖(Fβ β).eval x‖ ≤ 5 / 3) →
    (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
      ‖(Fβ β).eval x‖ ≤ 3 / 2) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ → ℂ,
      (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ →
        Summable (fun j : ℕ =>
          ‖h (j + 2) β‖ * ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ ρ : ℝ, (3 / 2 : ℝ) < ρ → ∀ θ : ℝ,
        S (Fβ β) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) β *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨Fβ, hF0, hF1, hFβ_md, hFβ_diff, hcrit_ball, hcrit_closed⟩ :=
    h1 n hn τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨h, hh_diff, hh_summ, hh_fibre⟩ :=
    h2 n (by omega) Fβ hFβ_md hFβ_diff hcrit_ball hcrit_closed
  refine ⟨Fβ, h, hF0, hF1, ?_, hh_diff, hh_summ, hh_fibre⟩
  intro β hβ
  exact hFβ_md β (Metric.closedBall_subset_ball (by norm_num) hβ)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
