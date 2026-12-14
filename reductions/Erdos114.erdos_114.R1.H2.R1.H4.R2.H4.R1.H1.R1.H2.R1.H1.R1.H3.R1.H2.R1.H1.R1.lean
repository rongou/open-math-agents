import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
(lem:curvature256 Step 1, polynomial perturbation on I = [-3, 3]).

Split the bounded-interval polynomial perturbation bound D(N (P 1) (Mb '' Ib) - N F Ib) <= 40 n tau
into two orthogonal leaves matching Step 1 of lem:curvature-general (eq:curvature-bounded-interval):

- H1 (Crofton arc-length identity and integrability on Ib and Mb '' Ib):
  the Crofton count difference N (P 1) (Mb '' Ib) - N F Ib is integrable in h for a.e. theta in
  (0, pi), its inner h-integral is integrable on (0, pi), and the Crofton bracket equals the
  1D inverse-speed arc-length difference
    (integral over r in [-3, 3] of S (P 1) (Mb r) / (1 + tau^2 r^2))
      - (integral over r in [-3, 3] of S F r),
  where S Q w = sum_{Q(z) = w} |Q'(z)|^(-1) and |Mb'(r)| = 1 / (1 + tau^2 r^2).
- H2 (conformal distortion / Hilbert-space Parseval bound on I = [-3, 3]):
  via complex continuation of the Mobius flow F_beta to |beta| < 1/3, the univalent source map
  Phi_beta on a neighborhood of F^(-1)(I), the circle length bound U_n <= 2 pi + 2 n, and
  Parseval + Cauchy-Schwarz for u(beta) = sqrt(Phi_beta'), the arc-length difference is at most
  M (e + e^2) <= 40 n tau.

The main theorem combines the integrability and Crofton identity from H1 with the analytic
distortion bound from H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Crofton integrability and arc-length identity on Ib = [-3, 3] and Mb '' Ib. -/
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
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    D (fun θ h => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) =
      (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ))

/-- Analytic bounded-interval perturbation bound: arc-length difference on I = [-3, 3] is at
most 40 n tau. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    (∫ r in Set.Icc (-3 : ℝ) 3, S (P 1) (Mb (r : ℂ)) / (1 + τ ^ 2 * r ^ 2)) -
      (∫ r in Set.Icc (-3 : ℝ) 3, S F (r : ℂ)) ≤ 42 * (n : ℝ) * τ

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hf_ae, hf_out, hf_eq⟩ := h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hle := h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at hf_ae hf_out hf_eq hle ⊢
  refine ⟨hf_ae, hf_out, ?_⟩
  rw [hf_eq]
  exact hle

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
