import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H1.R1.H2 (`lem:circle-line-limit`
+ `lem:new-crofton`).

We split the circle-to-line limit into two self-contained, independent analytical leaves:
- H1 (`lem:circle-line-limit` clipped convergence + uniform tail bound): for every `ε > 0`,
  there exists `R₀ > 0` such that for all `R ≥ R₀`, eventually as `r → 1⁻`, the scaled
  lemniscate length difference `(1 - r^2)^(-1/n) * (L_0 - L(P r))` is within `ε` of the
  truncated line length deficit
  `2 * n * R^(1/n) - μH[1] {w : ℂ | Re(e^{it} F_t(w)) = -1/2 ∧ |Im(e^{it} F_t(w))| ≤ R}`.
- H2 (`lem:new-crofton`): as `R → ∞`, the truncated line length deficit converges to the
  Crofton line deficit `(1/2) * ∫_0^π ∫_ℝ (n - N(F_t, t, θ, h)) dh dθ`.

Combining H1 and H2 via the triangle inequality yields `Tendsto` to the Crofton line deficit.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real

/-- Clipped circle-to-line convergence plus uniform tail control (`lem:circle-line-limit`):
for every `ε > 0`, there is `R₀ > 0` such that for every `R ≥ R₀`, eventually as `r → 1⁻`
the scaled lemniscate length difference is within `ε` of the truncated line deficit at height `R`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (t : ℝ) (F_t : ℂ[X]) (P : ℝ → ℂ[X]),
    F_t.Monic → F_t.natDegree = n →
    (∀ r ∈ Ioo (0 : ℝ) 1, (P r).Monic ∧ (P r).natDegree = n ∧
      ∀ y, (P r).derivative.IsRoot y → ‖(P r).eval y‖ = 1) →
    (∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C (r * cexp (-t * I)))).coeff k)
      (nhdsWithin 1 (Iio 1)) (nhds (F_t.coeff k))) →
    ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ r in nhdsWithin 1 (Iio 1),
      |(1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
          ((lemniscateLength (X ^ n - 1)).toReal -
            (lemniscateLength (P r)).toReal) -
        (2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
          (μH[1] {w : ℂ | (cexp (t * I) * F_t.eval w).re = -1 / 2 ∧
            |(cexp (t * I) * F_t.eval w).im| ≤ R}).toReal)| ≤ ε

/-- Crofton formula for the truncated line length deficit (`lem:new-crofton`):
for every monic degree-`n` polynomial `F_t`, the truncated line deficit converges as `R → ∞`
to `(1/2) * ∫_0^π ∫_ℝ (n - N(F_t, t, θ, h)) dh dθ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (t : ℝ) (F_t : ℂ[X]),
    F_t.Monic → F_t.natDegree = n →
    Tendsto (fun R : ℝ =>
        2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
          (μH[1] {w : ℂ | (cexp (t * I) * F_t.eval w).re = -1 / 2 ∧
            |(cexp (t * I) * F_t.eval w).im| ≤ R}).toReal)
      atTop
      (nhds ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (cexp (t * I) * F_t.eval (cexp (θ * I) *
          ((x : ℂ) + (h : ℂ) * I))).re = -1 / 2}).ncard : ℝ))))

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn t F_t P hFm hFd hP hconv
  set A : ℝ → ℝ := fun r => (1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
    ((lemniscateLength (X ^ n - 1)).toReal - (lemniscateLength (P r)).toReal)
  set B : ℝ → ℝ := fun R => 2 * (n : ℝ) * R ^ (1 / (n : ℝ)) -
    (μH[1] {w : ℂ | (cexp (t * I) * F_t.eval w).re = -1 / 2 ∧
      |(cexp (t * I) * F_t.eval w).im| ≤ R}).toReal
  set D : ℝ := (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (cexp (t * I) * F_t.eval (cexp (θ * I) *
      ((x : ℂ) + (h : ℂ) * I))).re = -1 / 2}).ncard : ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 3 := by linarith
  have hB : Tendsto B atTop (nhds D) := h2 n hn t F_t hFm hFd
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hB) (ε / 3) hδ
  obtain ⟨R₀, _, hR₀⟩ := h1 n hn t F_t P hFm hFd hP hconv (ε / 3) hδ
  set R : ℝ := max R₀ R₁
  have hBD : |B R - D| < ε / 3 := by
    simpa [Real.dist_eq] using hR₁ R (le_max_right R₀ R₁)
  filter_upwards [hR₀ R (le_max_left R₀ R₁)] with r hr
  have hr1 : |A r - B R| ≤ ε / 3 := hr
  rw [Real.dist_eq]
  calc |A r - D|
      = |(A r - B R) + (B R - D)| := by ring_nf
    _ ≤ |A r - B R| + |B R - D| := abs_add_le _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
