import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 2 * (if n = 10 then (1 / 4401 : ℝ) else if n = 11 then 2 / 15609 else 1 / (128 * (n : ℝ) ^ 2))) →
    ∃ (τ : ℝ) (G : ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) ∧
      G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
        G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) ∧
      (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) ∧
      (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) ∧
      σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
      Erdos114.lemniscateLength q = Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (G : ℂ[X]), 0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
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

def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hn15 q hq hdq hunit hmulti hsmall
  obtain ⟨τ, G, σ, hτ, hτ0, hGm, hGd, hGc, hGcv, hGp, hGn, hσ, hlen⟩ :=
    h1 n hn hn15 q hq hdq hunit hmulti hsmall
  obtain ⟨F, P, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hflow, hP1⟩ :=
    h2 n hn hn15 τ G hτ hτ0 hGm hGd hGc hGcv hGp hGn
  refine ⟨τ, F, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, ?_⟩
  rw [hlen, ← hP1]
  exact h3 n hn hn15 τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1
