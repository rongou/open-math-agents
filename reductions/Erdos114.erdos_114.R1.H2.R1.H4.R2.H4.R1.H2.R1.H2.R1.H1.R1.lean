import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H1 (lem:short-arc-normalization).

Write M_beta(v) = v / (1 - beta v) for the Moebius flow, so 1 + 2 i tau M_(i tau)(r) equals
(1 + i tau r) / (1 - i tau r). For r in [-1, 1] this runs over the short arc from exp(-i gamma)
to exp(i gamma), where tau = tan(gamma/2).

- H1 (arc geometry and length invariance): rotate the target so that a farthest pair of critical
  values of q goes to exp(+-i gamma). The chord is 2 sin gamma, at most 1/(64 n^2), and
  tau = tan(gamma/2) is at most sin gamma. A source rotation and translation then gives a
  centered monic G with q equal to 1 + 2 i tau G(z / sigma) up to these rigid motions, where
  sigma ^ n = 2 i tau. The critical values of G are the M_(i tau)(r) with r in [-1, 1], and both
  endpoints occur. Rigid motions of source and target keep the lemniscate length.
- H2 (Moebius continuation, lem:mobius-deformation): the critical values of G lie in the closed
  unit disk and tau is less than 1. The deformation of G runs back to beta = -i tau with no pole,
  since M_(-i s tau)(M_(i tau)(r)) = M_(i (1 - s) tau)(r). Put F = G_(-i tau) and
  P s = G_(-i (1 - s) tau). Then P 0 = F, P 1 = G, d/ds P s = i tau R_(P s), and the critical
  values of F are the r, including both endpoints.

The main theorem chains H1 and H2 and rewrites P 1 = G in the length identity.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Arc geometry: tau, the centered monic G with critical values on the short arc, sigma. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)) →
    ∃ (τ : ℝ) (G : ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
      G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
        G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) ∧
      (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) ∧
      (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) ∧
      σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
      Erdos114.lemniscateLength q = Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))

/-- Moebius continuation: F with real critical values and its deformation P from F to G. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ (τ : ℝ) (G : ℂ[X]), 0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
    (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) →
    (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) →
    (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) →
    ∃ (F : ℂ[X]) (P : ℝ → ℂ[X]), F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
      P 1 = G

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn q hq hdq hunit hmulti hsmall
  obtain ⟨τ, G, σ, hτ, hτ0, hGm, hGd, hGc, hGcv, hGp, hGn, hσ, hlen⟩ :=
    h1 n hn q hq hdq hunit hmulti hsmall
  obtain ⟨F, P, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hP1⟩ :=
    h2 n hn τ G hτ hτ0 hGm hGd hGc hGcv hGp hGn
  refine ⟨τ, F, P, σ, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hσ, ?_⟩
  rw [hlen, hP1]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H1_R1
