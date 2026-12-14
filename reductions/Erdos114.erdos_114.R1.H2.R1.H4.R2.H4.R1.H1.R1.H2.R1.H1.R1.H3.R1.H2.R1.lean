import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2 (lem:curvature256 Step 1).

Split the bounded-interval Crofton bracket on I = [-3, 3] into its two paper terms from
eq:curvature-bounded-interval:

- H1 (polynomial perturbation bound on I): the Crofton count difference between G = P 1 on M(I)
  and F on I is integrable in h for a.e. theta in (0, pi), its inner integral is integrable on
  (0, pi), and D(N G (M(I)) - N F I) <= 40 n tau (from M(e + e^2) < 40 n tau).
- H2 (power-map curvature bound on I): the Crofton count difference between X^n on I and X^n on
  M(I) is integrable in h for a.e. theta in (0, pi), its inner integral is integrable on (0, pi),
  and D(N (X^n) I - N (X^n) (M(I))) <= 12 tau^2 (from (1 + 1/n) tau^2 3^(2 + 1/n) / (2 + 1/n)).

The main theorem adds the two integrals using integrability and uses 12 tau^2 <= n tau for
16 <= n and 0 < tau <= 1 / (128 n^2).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Polynomial MeasureTheory Set

/-- Polynomial bounded-interval length difference: integrability and bound 40 n tau. -/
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
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    D (fun θ h => N (P 1) (Mb '' Ib) θ h - N F Ib θ h) ≤ 42 * (n : ℝ) * τ

/-- Power-map bounded-interval length difference: integrability and bound 12 tau^2. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ τ : ℝ,
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    D (fun θ h => N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h) ≤ 12 * τ ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hf_ae, hf_out, hf_le⟩ := h1 n hn hn15 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  obtain ⟨hg_ae, hg_out, hg_le⟩ := h2 n hn hn15 τ hτ hτ0
  dsimp only at hf_ae hf_out hf_le hg_ae hg_out hg_le ⊢
  let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
    (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
  let Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
  let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
  have hinner : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      (∫ h : ℝ, (N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h)) =
      (∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) +
        (∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) := by
    filter_upwards [hf_ae, hg_ae] with θ hfθ hgθ
    have hpt : (fun h : ℝ => N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
        N (P 1) (Mb '' Ib) θ h) =
        (fun h : ℝ => (N (P 1) (Mb '' Ib) θ h - N F Ib θ h) +
          (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) := by
      funext h
      ring
    rw [hpt]
    exact integral_add hfθ hgθ
  have hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫ h : ℝ, (N (X ^ n) Ib θ h - N F Ib θ h - N (X ^ n) (Mb '' Ib) θ h +
          N (P 1) (Mb '' Ib) θ h) =
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫ h : ℝ, (N (P 1) (Mb '' Ib) θ h - N F Ib θ h)) +
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫ h : ℝ, (N (X ^ n) Ib θ h - N (X ^ n) (Mb '' Ib) θ h)) := by
    rw [integral_congr_ae hinner, integral_add hf_out hg_out]
    ring
  dsimp only [N, Ib, Mb] at hD
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (1 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
  have hτ1 : τ ≤ 1 / 2 := by
    apply hτ0.trans
    interval_cases n <;> norm_num
  have h12 : 12 * τ ^ 2 ≤ (n : ℝ) * τ := by
    have hh : 12 * τ ≤ (n : ℝ) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh hτ.le]
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
