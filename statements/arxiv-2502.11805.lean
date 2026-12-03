import Mathlib

/-!
# Gaussian time-frequency plunge profile

Source: https://arxiv.org/html/2502.11805v2#S2.SS2
Credit: @ihor-sokoliuk

Conjecture 2.6 in its moving-index, uniform-error interpretation. The index starts at
zero as in equation (4). We use the Courant–Fischer variational definition directly.
-/

namespace OMA.S_arxiv_2502_11805

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable abbrev Signals := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def gaussian (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * t ^ 2)

noncomputable def stft (f : Signals) (z : ℂ) : ℂ :=
  ∫ t : ℝ, f t * (gaussian (t - z.re) : ℂ) *
    Complex.exp ((-2 * Real.pi * t * z.im : ℝ) * Complex.I)

noncomputable def energy (Ω : Set ℂ) (f : Signals) : ℝ :=
  ∫ z in Ω, ‖stft f z‖ ^ 2

/-- The zero-based k-th eigenvalue of the positive compact localization operator. -/
noncomputable def eigenvalue (Ω : Set ℂ) (k : ℕ) : ℝ :=
  sSup {a | ∃ E : Submodule ℂ Signals, FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧
    a = sInf {v | ∃ f ∈ E, ‖f‖ = 1 ∧ v = energy Ω f}}

noncomputable def erfc (x : ℝ) : ℝ :=
  1 - (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

theorem main :
    ∀ Ω : Set ℂ, Ω.Nonempty → IsCompact Ω → closure (interior Ω) = Ω →
      0 < μH[1] (frontier Ω) → μH[1] (frontier Ω) ≠ ⊤ →
      ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ,
        |eigenvalue ((fun z : ℂ => (R : ℂ) * z) '' Ω) k -
          (1 / 2 : ℝ) * erfc (Real.sqrt (2 * Real.pi) *
            ((k : ℝ) - R ^ 2 * (volume Ω).toReal) /
            (R * (μH[1] (frontier Ω)).toReal))| ≤ C / R := by
  sorry

end OMA.S_arxiv_2502_11805

