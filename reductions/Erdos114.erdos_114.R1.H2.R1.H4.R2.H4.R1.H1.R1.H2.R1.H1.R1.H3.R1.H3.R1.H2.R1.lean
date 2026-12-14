import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
(lem:curvature256 Step 2, eq:curvature-straight-bound with R = 3, b_0 = 1/3, c = 3/2).

Split the analytic straight-tail bound into two independent leaves:

- H1 (holomorphic exterior inverse expansion and Parseval energy bound on |beta| <= 1/3):
  for the Moebius deformation F_beta starting from F = P 0 with F_(i tau) = P 1, there exist
  functions h_j(beta) (j >= 2), holomorphic on the open disk |beta| < 2/5, satisfying the
  exterior Parseval energy bound sum_{j >= 2} |h_j(beta)|^2 (3/2)^(-2 j / n) <= n / pi on
  |beta| <= 1/3 (eq:curvature-exterior-energy) and the combined fibre-average identity
  S Q r + S Q (-r) = (r^(1/n - 1) / n) sum_{nu < 2n} |1 + sum_{j >= 2} h_j(beta) r^(-j/n)
  exp(-i j pi nu / n)|^2 for all r > 3 at beta = 0 (Q = F) and beta = i tau (Q = P 1)
  (eq:curvature-fibre-average for theta = 0, pi).
- H2 (Hilbert-space decomposition and Cauchy bound on |beta| <= 1/3):
  for any family h_j(beta) (j >= 2) holomorphic on |beta| < 2/5 and satisfying the exterior
  Parseval energy bound on |beta| <= 1/3, expanding the fibre average into
  4 Re g(beta) + ||V_beta||_K^2 (eq:curvature-straight-excess) and applying Cauchy estimates
  on |beta| <= 1/3 bounds the radial difference integral over r > 3 by
  (4 A + 2 B_tail) tau / (1/3 - tau) <= 4 n^2 tau (eq:curvature-straight-bound).

The main theorem obtains h from H1, rewrites the integrand on Set.Ioi 3 via the fibre-average
identities, and applies H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open Polynomial MeasureTheory Set

/-- Holomorphic exterior inverse expansion, exterior Parseval energy bound on |beta| <= 1/3,
and combined fibre-average identities at beta = 0 (F) and beta = i tau (P 1). -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ h : ℕ → ℂ → ℂ,
      (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) ∧
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3),
        Summable (fun j : ℕ =>
          ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ∧
        (∑' j : ℕ,
          ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ≤
          (n : ℝ) / Real.pi) ∧
      (∀ r : ℝ, 3 < r →
        S F r + S F (-r) =
          (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin (2 * n),
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) 0 *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2) ∧
      (∀ r : ℝ, 3 < r →
        S (P 1) r + S (P 1) (-r) =
          (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin (2 * n),
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) (Complex.I * (τ : ℂ)) *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2)

/-- Pure analytic straight-tail bound via Hilbert-space decomposition and Cauchy estimates
on |beta| <= 1/3. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (h : ℕ → ℂ → ℂ),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) →
    (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3),
      Summable (fun j : ℕ =>
        ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ∧
      (∑' j : ℕ,
        ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ≤
        (n : ℝ) / Real.pi) →
    let T : ℂ → ℝ → ℝ := fun β r =>
      (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin (2 * n),
          ‖(1 : ℂ) + ∑' j : ℕ,
            h (j + 2) β *
              ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2
    ∫ r in Set.Ioi (3 : ℝ), (T (Complex.I * (τ : ℂ)) r - T 0 r) ≤
      4 * (n : ℝ) ^ 2 * τ

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨h, hdiff, henergy, hF_eq, hP1_eq⟩ :=
    h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hbound := h2 n hn hn15 τ h hτ hτ0 hdiff henergy
  dsimp only at hF_eq hP1_eq hbound ⊢
  have heq :
      (∫ r in Set.Ioi (3 : ℝ),
        ((((P 1 - C (r : ℂ)).roots.map (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum -
          ((F - C (r : ℂ)).roots.map (fun z => (‖F.derivative.eval z‖)⁻¹)).sum) +
         (((P 1 - C ((-r : ℝ) : ℂ)).roots.map (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum -
          ((F - C ((-r : ℝ) : ℂ)).roots.map (fun z => (‖F.derivative.eval z‖)⁻¹)).sum))) =
      ∫ r in Set.Ioi (3 : ℝ),
        (((r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin (2 * n),
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) (Complex.I * (τ : ℂ)) *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2) -
         ((r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin (2 * n),
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) 0 *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have h1r := hP1_eq r hr
    have h0r := hF_eq r hr
    linarith
  rw [heq]
  exact hbound

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
