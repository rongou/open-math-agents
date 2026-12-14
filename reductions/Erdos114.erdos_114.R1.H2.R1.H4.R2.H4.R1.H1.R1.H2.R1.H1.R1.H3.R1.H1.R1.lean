import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1 (eq:curvature-decomposition).

Split the curvature decomposition into two clean steps:

- H1 (Crofton length identity for lemniscates): for any monic polynomial G of degree n and
  sigma^n = 2 i tau, the scaled lemniscate length difference
  (2 tau)^(-1/n) (ell(X^n - 1) - ell(1 + 2 i tau G(X / sigma))) equals the Crofton integral
  D(N (X^n) (M(R)) - N G (M(R))), where M(w) = w / (1 - i tau w) maps R onto the punctured circle
  |1 + 2 i tau w| = 1 \ {i / tau}.
- H2 (algebraic partition R = I u J inside D): splitting R into Ib = [-3, 3] and Jr = R \ [-3, 3]
  (and M(R) into M(Ib) and M(Jr)), using N (X^n) R = n a.e. and integrability of the brackets,
  decomposes D(n - N F R) - D(N (X^n) (M(R)) - N (P 1) (M(R))) into the sum of the three brackets
  B1 + B2 + B3.

The main theorem applies H1 to G = P 1 and rewrites the left side into H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Crofton length identity: the scaled lemniscate length difference equals the Crofton bracket
on the punctured circle M(R). -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (G : ℂ[X]) (σ : ℂ),
    0 < τ → G.Monic → G.natDegree = n → σ ^ n = 2 * Complex.I * (τ : ℂ) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Rset : Set ℂ := {w | w.im = 0}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))).toReal) =
      D (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N G (Mb '' Rset) θ h)

/-- Algebraic partition R = Ib u Jr inside the Crofton functional D giving B1 + B2 + B3. -/
def H2 : Prop :=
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
    let Rset : Set ℂ := {w | w.im = 0}
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    D (fun θ h => (n : ℝ) - N F Rset θ h) -
      D (fun θ h => N (X ^ n) (Mb '' Rset) θ h - N (P 1) (Mb '' Rset) θ h) =
      D (fun θ h => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h) +
      D (fun θ h => N (P 1) Jr θ h - N F Jr θ h) +
      D (fun θ h => N (X ^ n) Jr θ h - N (P 1) Jr θ h - N (X ^ n) (Mb '' Jr) θ h +
        N (P 1) (Mb '' Jr) θ h)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n hn hn15 τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  have hP1 := hflow 1 ⟨zero_le_one, le_rfl⟩
  have e1 := h1 n hn hn15 τ (P 1) σ hτ hP1.1 hP1.2.1 hσ
  have e2 := h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  dsimp only at e1 e2 ⊢
  rw [e1]
  exact e2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
