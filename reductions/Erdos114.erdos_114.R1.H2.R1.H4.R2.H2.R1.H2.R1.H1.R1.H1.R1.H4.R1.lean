import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology

/-!
# Quartic chart certificates: split by sheet

One hypothesis per chart sheet 0, 1, 2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-- Sheet 0 chart bound for t ∈ [0, 1] (Zhang, `QuarticCertificates.Branch0`). -/
def H1 : Prop :=
  ∀ Δ : ℂ → ℂ → ℝ,
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        let u : ℂ := ζ / (‖ζ‖ : ℂ)
        let v : ℂ := Complex.exp ((θ : ℂ) * I)
        let E : ℂ := u⁻¹ * v ^ 4
        let J : ℂ := u⁻¹ * (-1 - ζ ^ 2 / 3) * v ^ 2
        let c : ℝ := (u⁻¹ * (2 * ζ / 3 - 2 * ζ ^ 3 / 27) * v ^ 1).im
        if 0 < (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
            h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 + 4 * h ^ 2 * ((E * star J).re - h ^ 2))
        then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)) →
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀) →
    ∀ t ∈ Icc ((0 : ℝ) / 128) ((128 : ℝ) / 128), ∀ w₀ : ℂ,
      ((t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0 →
      (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖((t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ))‖))) * Δ ((t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) w₀

/-- Sheet 1 chart bound for t ∈ [0, 1] (Zhang, `QuarticCertificates.Branch1`). -/
def H2 : Prop :=
  ∀ Δ : ℂ → ℂ → ℝ,
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        let u : ℂ := ζ / (‖ζ‖ : ℂ)
        let v : ℂ := Complex.exp ((θ : ℂ) * I)
        let E : ℂ := u⁻¹ * v ^ 4
        let J : ℂ := u⁻¹ * (-1 - ζ ^ 2 / 3) * v ^ 2
        let c : ℝ := (u⁻¹ * (2 * ζ / 3 - 2 * ζ ^ 3 / 27) * v ^ 1).im
        if 0 < (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
            h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 + 4 * h ^ 2 * ((E * star J).re - h ^ 2))
        then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)) →
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀) →
    ∀ t ∈ Icc ((0 : ℝ) / 128) ((128 : ℝ) / 128), ∀ w₀ : ℂ,
      ((t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0 →
      (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖((t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ))‖))) * Δ ((t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) w₀

/-- Sheet 2 chart bound for t ∈ [0, 1] (Zhang, `QuarticCertificates.Branch2`). -/
def H3 : Prop :=
  ∀ Δ : ℂ → ℂ → ℝ,
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        let u : ℂ := ζ / (‖ζ‖ : ℂ)
        let v : ℂ := Complex.exp ((θ : ℂ) * I)
        let E : ℂ := u⁻¹ * v ^ 4
        let J : ℂ := u⁻¹ * (-1 - ζ ^ 2 / 3) * v ^ 2
        let c : ℝ := (u⁻¹ * (2 * ζ / 3 - 2 * ζ ^ 3 / 27) * v ^ 1).im
        if 0 < (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
            h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 + 4 * h ^ 2 * ((E * star J).re - h ^ 2))
        then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)) →
    (∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀) →
    ∀ t ∈ Icc ((0 : ℝ) / 128) ((128 : ℝ) / 128), ∀ w₀ : ℂ,
      (-(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0 →
      (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖(-(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ))‖))) * Δ (-(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) w₀

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4
  intro Δ hA hB t ht ζ w₀ hch hζ0
  have ht' : t ∈ Icc ((0 : ℝ) / 128) ((128 : ℝ) / 128) := by
    norm_num at ht ⊢; exact ht
  rcases hch with rfl | rfl | rfl
  · exact h1 Δ hA hB t ht' w₀ hζ0
  · exact h2 Δ hA hB t ht' w₀ hζ0
  · exact h3 Δ hA hB t ht' w₀ hζ0

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
