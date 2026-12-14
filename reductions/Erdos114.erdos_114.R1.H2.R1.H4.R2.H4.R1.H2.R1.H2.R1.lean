import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2 (short-arc normalization and the
curvature bound eq:curvature256).

The link between q and F is the Moebius deformation eq:new-flow of lem:mobius-deformation.
For a monic F of degree n write F^2 = F' Q_F + R_F with deg R_F at most n - 2, so R_F is
F ^ 2 % derivative F. The deformation solves d/d beta F_beta = R_(F_beta), F_0 = F. Along the
segment beta = i s tau, 0 at most s at most 1, put P s = F_(i s tau). Then P solves
d/ds P s = i tau R_(P s), stays monic of degree n, and P 1 = F_(i tau). The ODE is polynomial in
the coefficients, so it has a unique solution on [0, 1] with P 0 = F.

- H1 (lem:short-arc-normalization): rotate a farthest pair of critical values of q to
  exp(+-i gamma) and put tau = tan(gamma/2). Then 0 < tau, and tau is at most sin gamma, which is
  at most 1/(128 n^2). The centered monic F = q_(-i tau) has real critical values in [-1, 1],
  including both endpoints. The forward deformation P of F on [0, 1] gives
  1 + 2 i tau (P 1)(z / sigma) for an n-th root sigma of 2 i tau. This is q up to a target rotation
  and a source rotation and translation, so it has the same lemniscate length as q.
- H2 (lem:curvature256, which needs only n at least 6 and tau at most 1/1000): for every such
  F, tau, P and sigma, the line deficit Delta(F, R) minus (2 tau)^(-1/n) times the length gap of
  the polynomial 1 + 2 i tau (P 1)(z / sigma) to z^n - 1 is at most
  64 n^2 tau + 8 n^(3/2) tau^(1 - 1/n).

The main theorem chains H1 and H2 and rewrites the length of q.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set

/-- Short-arc normalization: tau, F, the deformation P of F, and the length identity for q. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)) →
    ∃ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
      σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
      Erdos114.lemniscateLength q = Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))

/-- The curvature bound eq:curvature256 along the deformation of F. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ n = 2 * Complex.I * (τ : ℂ) →
    ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
      (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) ≤
      64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hn q hq hdq hunit hmulti hsmall
  obtain ⟨τ, F, P, σ, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hσ, hlen⟩ :=
    h1 n hn q hq hdq hunit hmulti hsmall
  refine ⟨τ, F, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, ?_⟩
  rw [hlen]
  exact h2 n hn τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1
