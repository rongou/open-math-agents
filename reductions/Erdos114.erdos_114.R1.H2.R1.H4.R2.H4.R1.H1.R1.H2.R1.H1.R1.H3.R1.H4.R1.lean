import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4 (lem:curvature256 Step 3,
eq:curve-first256 and the bound for v > 1: curved tails on J = R \ [-3, 3]).

Put G = P 1 = F_(i tau), s = 3 / sqrt(1 + 9 tau^2), and S Q w = sum_{Q(z) = w} |Q'(z)|^(-1).
Split the curved-tail bracket I_G(M(J)) - I_G(J) into three independent leaves:

- H1 (Crofton arc-length identity on curved and straight tails): using eq:curvature-arm-parametrization
  M(r) = rho exp(i arcsin(tau rho)), M(-r) = rho exp(i (pi - arcsin(tau rho))), and
  |dM(+- r)| = d rho / sqrt(1 - tau^2 rho^2), the Crofton bracket
  D(N (X^n) Jr - N G Jr - N (X^n) (M(Jr)) + N G (M(Jr))) equals the curved-ray excess integral
  over rho in (s, 1/tau) minus the straight-ray excess integral over r in (3, infty).
- H2 (exterior inverse expansion and Parseval energy bound for G = P 1): since every critical
  value of G lies in the closed unit disk, there exist exterior inverse coefficients h_j (j >= 2)
  satisfying sum_{j >= 2} |h_j|^2 <= n / pi (eq:exterior-parseval and eq:universal-length-bound)
  and the fibre-average identity eq:curvature-fibre-average for all rho > 1 and real theta.
- H3 (pure analytic curved-tail bound): for any sequence h_j (j >= 2) with
  sum_{j >= 2} |h_j|^2 <= n / pi, expanding the fibre average into pairs j = k (mod n) bounds the
  v <= 1 contribution by 2 |h_n| B(1/(2n), 1/2) tau^(1 - 1/n) <= 8 n^(3/2) tau^(1 - 1/n)
  (eq:curve-first256) and the v > 1 contribution via lem:curvature-one-arm by
  2 tau s^(1 + 1/n) (H^2 T + 2 H A) <= 39 n^2 tau.

The main theorem rewrites the Crofton bracket by H1, substitutes the fibre-average expansion from
H2 on both curved and straight tails, and applies H3.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

open Polynomial MeasureTheory Set

/-- Crofton arc-length identity on curved and straight tails (eq:curvature-arm-parametrization):
the curved-tail Crofton bracket equals the curved-ray excess integral minus the straight-ray
excess integral. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    D (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h +
        N (P 1) (Mb '' Jr) θ h) =
      (∫ ρ in Set.Ioo s τ⁻¹,
        ((S (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) -
            ρ ^ (1 / (n : ℝ) - 1)) +
         (S (P 1) ((ρ : ℂ) * Complex.exp
            (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            ρ ^ (1 / (n : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      (∫ r in Set.Ioi (3 : ℝ),
        ((S (P 1) (r : ℂ) - r ^ (1 / (n : ℝ) - 1)) +
         (S (P 1) ((-r : ℝ) : ℂ) - r ^ (1 / (n : ℝ) - 1))))

/-- Exterior inverse expansion, Parseval energy bound (eq:exterior-parseval), and fibre-average
identity (eq:curvature-fibre-average) for G = P 1 on |w| > 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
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

/-- Pure analytic curved-tail bound (eq:curve-first256 and the v > 1 bound via
lem:curvature-one-arm): the curved-ray excess integral minus the straight-ray excess integral is
at most 39 n^2 tau + 8 n^(3/2) tau^(1 - 1/n). -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (h : ℕ → ℂ),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2) →
    (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi →
    let E : ℝ → ℝ → ℝ := fun ρ θ =>
      (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ,
            h (j + 2) *
              ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                  (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
      ρ ^ (1 / (n : ℝ) - 1)
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (∫ ρ in Set.Ioo s τ⁻¹,
      (E ρ (Real.arcsin (τ * ρ)) + E ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
    (∫ r in Set.Ioi (3 : ℝ), (E r 0 + E r Real.pi)) ≤
      39 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e1 := h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨h, hsumm, henergy, hfibre⟩ := h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hbound := h3 n hn hn15 τ h hτ hτ0 hsumm henergy
  dsimp only at e1 hfibre hbound ⊢
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ_half : τ ≤ 1 / 2 := by
    apply hτ0.trans
    interval_cases n <;> norm_num
  have hsq_lt : Real.sqrt (1 + 9 * τ ^ 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hs_gt_one : 1 < 3 / Real.sqrt (1 + 9 * τ ^ 2) := by
    rw [one_lt_div (Real.sqrt_pos.mpr (by positivity))]
    exact hsq_lt
  have h_curved :
      (∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹,
        ((((P 1 - C ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ)))).roots.map
            (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum - ρ ^ (1 / (n : ℝ) - 1)) +
         (((P 1 - C ((ρ : ℂ) * Complex.exp
            (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))).roots.map
            (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum - ρ ^ (1 / (n : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
      (∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹,
        ((((ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) *
                      (Real.arcsin (τ * ρ) + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
            ρ ^ (1 / (n : ℝ) - 1)) +
         ((ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) *
                      ((Real.pi - Real.arcsin (τ * ρ)) + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
            ρ ^ (1 / (n : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro ρ hρ
    have hρ1 : 1 < ρ := hs_gt_one.trans hρ.1
    dsimp only
    rw [hfibre ρ hρ1 (Real.arcsin (τ * ρ)),
        hfibre ρ hρ1 (Real.pi - Real.arcsin (τ * ρ))]
  have h_straight :
      (∫ r in Set.Ioi (3 : ℝ),
        ((((P 1 - C (r : ℂ)).roots.map
            (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum - r ^ (1 / (n : ℝ) - 1)) +
         (((P 1 - C ((-r : ℝ) : ℂ)).roots.map
            (fun z => (‖(P 1).derivative.eval z‖)⁻¹)).sum - r ^ (1 / (n : ℝ) - 1)))) =
      (∫ r in Set.Ioi (3 : ℝ),
        (((r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) *
                      ((0 : ℝ) + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
            r ^ (1 / (n : ℝ) - 1)) +
         ((r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) *
                      (Real.pi + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
            r ^ (1 / (n : ℝ) - 1)))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr1 : 1 < r := by linarith [Set.mem_Ioi.mp hr]
    have h0 := hfibre r hr1 0
    have hpi := hfibre r hr1 Real.pi
    have harg0 : (r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = (r : ℂ) := by
      simp
    have hargpi : (r : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-r : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      simp
    rw [harg0] at h0
    rw [hargpi] at hpi
    dsimp only
    rw [h0, hpi]
  rw [e1, h_curved, h_straight]
  exact hbound

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
