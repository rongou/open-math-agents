import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of Short-Arc Normalization and Three-Bracket Crofton Split (`5 ≤ n ≤ 7`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H1` into two leaves:
* `H1`: Short-arc normalization (existence of `τ, F, P, σ`) and lemniscate finiteness.
* `H2`: Crofton length identity and `ℝ = Ib ∪ Jr` three-bracket decomposition.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set Complex
open scoped ENNReal

/-- Short-arc normalization and lemniscate length finiteness for `5 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∃ x y, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ if n = 5 then (1/36:ℝ) else if n = 6 then 2/107 else 2/151) →
    ∃ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
      0 < τ ∧ τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) ∧ (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧ (P 1).coeff (n - 1) = 0 ∧
      (∀ x, (P 1).derivative.IsRoot x → ∃ r : ℝ, |r| ≤ 1 ∧ (P 1).eval x = (r:ℂ)/(1 - I*(τ:ℂ)*(r:ℂ))) ∧
      (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) ∧
      σ^n = 2 * I * (τ:ℂ) ∧
      Erdos114.lemniscateLength p = Erdos114.lemniscateLength (1 + C (2*I*(τ:ℂ)) * (P 1).comp (C σ⁻¹ * X)) ∧
      Erdos114.lemniscateLength p ≠ ⊤ ∧ Erdos114.lemniscateLength (X^n - 1) ≠ ⊤

/-- Crofton length identity and three-bracket decomposition for `5 ≤ n ≤ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Icc (0:ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (I * (τ:ℂ) * ((P s)^2 % derivative (P s)).coeff k) (Icc 0 1) s) →
    σ^n = 2 * I * (τ:ℂ) →
    let N := fun (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) => (({x : ℝ | Q.eval (Complex.exp ((θ:ℂ)*I)*((x:ℂ)+(h:ℂ)*I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g => (1/2:ℝ) * ∫ θ in Ioo (0:ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - I * (τ:ℂ) * w)
    D (fun θ h => (n:ℝ) - N F {w | w.im = 0} θ h) -
      (2*τ)^(-(1/(n:ℝ))) * ((Erdos114.lemniscateLength (X^n - 1)).toReal -
        (Erdos114.lemniscateLength (1 + C (2*I*(τ:ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) =
      D (fun θ h => N (X^n) Ib θ h - N F Ib θ h - N (X^n) (Mb '' Ib) θ h + N (P 1) (Mb '' Ib) θ h) +
      D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
      D (fun θ h => N (X^n) Jr θ h - N (P 1) Jr θ h - N (X^n) (Mb '' Jr) θ h + N (P 1) (Mb '' Jr) θ h)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn5 hn7 p hp hdp hcp hunit htwo hsmall
  obtain ⟨τ, F, P, σ, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hP1c, hP1cv, hflow, hσ, hlen, hpfin, hmodfin⟩ :=
    h1 n hn5 hn7 p hp hdp hcp hunit htwo hsmall
  have hsplit := h2 n hn5 hn7 τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  dsimp only at hsplit
  rw [← hlen] at hsplit
  exact ⟨τ, F, P, hτ, hτ0, hFm, hFd, hFc, hFre, hp1, hm1, hP0, hP1c, hP1cv, hflow, hpfin, hmodfin, hsplit⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H1_R1
