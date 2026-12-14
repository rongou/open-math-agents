import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology

/-!
# Quartic chart certificates: geometry inputs and certified bound

Splits the certified chart comparison into the cubic-slice area bound, the sign of the
affine line deficit, nonvanishing of the charts, and the interval certificates, which are
stated for an arbitrary deficit functional `Δ` satisfying the first two bounds.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-- Cubic-slice area bound (Zhang, `cubic_line_area_bound` for `quarticCentered ζ`). -/
def H1 : Prop :=
  ∀ ζ w₀ : ℂ, ζ ≠ 0 →
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        let u : ℂ := ζ / (‖ζ‖ : ℂ)
        let v : ℂ := Complex.exp ((θ : ℂ) * I)
        let E : ℂ := u⁻¹ * v ^ 4
        let J : ℂ := u⁻¹ * (-1 - ζ ^ 2 / 3) * v ^ 2
        let c : ℝ := (u⁻¹ * (2 * ζ / 3 - 2 * ζ ^ 3 / 27) * v ^ 1).im
        if 0 < (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
            h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 + 4 * h ^ 2 * ((E * star J).re - h ^ 2))
        then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
            C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)).eval ⁻¹'
          ((fun x : ℝ => w₀ + ζ / (‖ζ‖ : ℂ) * (x : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal))

/-- Nonnegative affine line deficit (Zhang, `affineLineDeficit_nonneg`). -/
def H2 : Prop :=
  ∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
            C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)).eval ⁻¹'
          ((fun x : ℝ => w₀ + ζ / (‖ζ‖ : ℂ) * (x : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)

/-- The three closed charts avoid zero (Zhang, `quarticChartValue_ne_zero`). -/
def H3 : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0 ∧ ((t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0 ∧ (-(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) ≠ 0

/-- Certified chart bound for every deficit functional with the area and sign bounds (Zhang, `QuarticCertificates.Branch0/1/2`). -/
def H4 : Prop :=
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
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ w₀ : ℂ,
      (ζ = (t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨ ζ = (t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨ ζ = -(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) →
      ζ ≠ 0 → (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) * Δ ζ w₀

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro g1 g2 nz s
  unfold H1 at g1
  unfold H2 at g2
  unfold H3 at nz
  unfold H4 at s
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1.H1
  intro t ht ζ w₀ D hch hD
  have hζ0 : ζ ≠ 0 := by
    rcases hch with rfl | rfl | rfl
    · exact (nz t ht).1
    · exact (nz t ht).2.1
    · exact (nz t ht).2.2
  have key := s _ g1 g2 t ht ζ w₀ hch hζ0
  rwa [hD.limUnder_eq] at key

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1
