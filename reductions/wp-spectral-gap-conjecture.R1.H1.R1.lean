import OMAReductions.R_wp_spectral_gap_conjecture_R1
import Mathlib

namespace OMA.R_wp_spectral_gap_conjecture_R1_H1_R1

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

/-- Existence of an explicit non-commuting p = 5 Lubotzky–Phillips–Sarnak Golden-Gate pair
in SU(2) such that every open neighborhood has positive product Haar measure. -/
def H1 : Prop :=
  ∃ U₀ : Fin 2 → SU2,
    U₀ 0 * U₀ 1 ≠ U₀ 1 * U₀ 0 ∧
    (U₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 + 2 * Complex.I) / Real.sqrt 5 ∧
    (U₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 2 / Real.sqrt 5 ∧
    ∀ (μ : Measure SU2), μ.IsHaarMeasure → IsProbabilityMeasure μ →
      ∀ (O : Set (Fin 2 → SU2)), IsOpen O → U₀ ∈ O →
        0 < (Measure.pi (fun _ : Fin 2 => μ)) O

/-- Bourgain–Gamburd open-neighborhood spectral-gap stability around an explicit
non-commuting p = 5 LPS pair in SU(2). -/
def H2 : Prop :=
  ∀ (U₀ : Fin 2 → SU2),
    U₀ 0 * U₀ 1 ≠ U₀ 1 * U₀ 0 →
    (U₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 + 2 * Complex.I) / Real.sqrt 5 →
    (U₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 2 / Real.sqrt 5 →
    ∀ (μ : Measure SU2), μ.IsHaarMeasure → IsProbabilityMeasure μ →
      ∃ (O : Set (Fin 2 → SU2)), IsOpen O ∧ U₀ ∈ O ∧ O ⊆ {U | HasSpectralGap μ U}

theorem main : H1 → H2 → OMA.R_wp_spectral_gap_conjecture_R1.H1 := by
  intro h1 h2 μ hHaar hProb
  obtain ⟨U₀, hnc, h00, h01, hpos⟩ := h1
  obtain ⟨O, hO_open, hU₀, hO_sub⟩ := h2 U₀ hnc h00 h01 μ hHaar hProb
  exact lt_of_lt_of_le (hpos μ hHaar hProb O hO_open hU₀) (measure_mono hO_sub)

end

end OMA.R_wp_spectral_gap_conjecture_R1_H1_R1
