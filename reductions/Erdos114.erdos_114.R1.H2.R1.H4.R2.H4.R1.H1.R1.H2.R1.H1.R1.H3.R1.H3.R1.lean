import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3 (lem:curvature256 Step 2,
eq:curvature-straight-bound: straight tails on J = R \ [-3, 3]).

For a monic polynomial Q of degree n with all critical values in the closed unit disk, every real
value r with |r| > 3 is a regular value of Q, and the inverse speed S Q r is the sum of
|Q'(z)|^(-1) over the roots z of Q(z) = r. Put G = P 1 = F_(i tau).

- H1 (Crofton identity on straight rays J): the Crofton bracket D(N G Jr - N F Jr) equals the
  one-dimensional integral of (S G r - S F r) + (S G (-r) - S F (-r)) over r in (3, infty).
- H2 (analytic straight-tail bound eq:curvature-straight-bound with R = 3, b_0 = 1/3, c = 3/2):
  via the exterior inverse expansion f_beta(w), the Hilbert-space decomposition
  I_(F_beta)(J) = 4 Re g(beta) + ||V_beta||_K^2, the exterior Parseval energy bound H^2 <= n/pi,
  and Cauchy coefficient estimates on |beta| <= 1/3, the inverse-speed difference integral over
  r > 3 is at most (4 A + 2 B_tail) tau / (b_0 - tau) <= 4 n^2 tau.

The main theorem rewrites the Crofton bracket by H1 and applies H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1

open Polynomial MeasureTheory Set

/-- Crofton identity on the straight rays J: the Crofton bracket equals the inverse-speed
difference integral over r > 3. -/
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
    let S : ℂ[X] → ℝ → ℝ := fun Q r =>
      ((Q - C (r : ℂ)).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) =
      ∫ r in Set.Ioi (3 : ℝ), ((S (P 1) r - S F r) + (S (P 1) (-r) - S F (-r)))

/-- Analytic straight-tail bound eq:curvature-straight-bound: the inverse-speed difference
integral over r > 3 is at most 4 n^2 tau. -/
def H2 : Prop :=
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
    ∫ r in Set.Ioi (3 : ℝ), ((S (P 1) r - S F r) + (S (P 1) (-r) - S F (-r))) ≤
      4 * (n : ℝ) ^ 2 * τ

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e1 := h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have e2 := h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at e1 e2 ⊢
  rw [e1]
  exact e2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
