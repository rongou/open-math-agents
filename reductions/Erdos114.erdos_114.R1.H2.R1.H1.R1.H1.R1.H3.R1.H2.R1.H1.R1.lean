import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1
(`lem:curvature256` Step 1, eq:curvature-bounded-interval: `I_G(M(I)) - I_F(I) ≤ 40 n τ`)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1` into two clean leaves
following Teng Zhang (arXiv:2611.12830, Section 6, Step 1, lines 2368–2507):
- `H1`: Using the circle-critical-value lemniscate length bound `H2`, holomorphically continue
  `(F_β, Φ_β)` on `‖β‖ < 1 / 3`, apply `H2` to the circle-normalized polynomial
  `T⁻¹ (F_β(T^(1/n) z) - w₀)` over `M_β(ℝ)`, deduce the Hilbert-space Parseval bound
  `∑ ‖u_k‖² (1/3)^(2k) ≤ M` for `u(β) = √(Φ_β')` on `F⁻¹([-3, 3])`, and conclude via
  Cauchy–Schwarz at `β = i τ` that `D(N (P 1) (Mb '' Ib) - N F Ib) ≤ M (e + e²) ≤ 40 n τ`.
- `H2`: For every monic degree-`n` polynomial (`6 ≤ n`) with all critical values on the unit
  circle, `Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ))`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set

/-- Circle-critical-value universal length bound (`6 ≤ n`): follows by centering `Q` and
combining `cor:universal-length-bound` (`≤ U_n`) with `U_n ≤ 2π + 2n` (`-Γ(-1/n)/Γ(b)² ≤ n/π`). -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ c : ℂ, Q.derivative.IsRoot c → ‖Q.eval c‖ = 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ))

/-- Bounded-interval Crofton perturbation bound (`≤ 40 n τ`) given the circle-critical-value
length bound via the holomorphic Möbius continuation `u(β) = √(Φ_β')` on `‖β‖ < 1 / 3`. -/
def H1 : Prop :=
  (∀ n : ℕ, 6 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ c : ℂ, Q.derivative.IsRoot c → ‖Q.eval c‖ = 1) →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ))) →
  ∀ n : ℕ, 6 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
    0 < τ → τ ≤ (1 / 1000 : ℝ) →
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
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    D (fun θ h => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) ≤ 40 * (n : ℝ) * τ

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
