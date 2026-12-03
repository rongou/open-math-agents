import Mathlib

/-!
# Discrete capillary-energy inequality

Francesco Bonaldi, Konstantin Brenner, Jérôme Droniou and Roland Masson,
*Gradient discretization of two-phase flows coupled with mechanical deformation
in fractured porous media*, Section 4.1, inequality (18).
https://arxiv.org/abs/2004.09860

For one time step and either rock type, the phase-pressure-weighted increments
of the wetting and non-wetting saturations sum to the new capillary pressure
times the increment of the non-wetting saturation. This term bounds the
discrete time derivative of the capillary energy defined in (5).
-/

namespace OMA.S_arxiv_2004_09860

open scoped NNReal

noncomputable def capillaryEnergy (S : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..p, z * deriv S z

theorem main : ∀ (S : ℝ → ℝ) (L : ℝ≥0),
    Monotone S → LipschitzWith L S → (∀ x, S x ∈ Set.Icc 0 1) →
    ∀ (oldCapillary newNonwet newWet dt : ℝ), 0 < dt →
    let newCapillary := newNonwet - newWet
    let nonwetIncrement := (S newCapillary - S oldCapillary) / dt
    let wetIncrement := ((1 - S newCapillary) - (1 - S oldCapillary)) / dt
    newNonwet * nonwetIncrement + newWet * wetIncrement = newCapillary * nonwetIncrement ∧
      (capillaryEnergy S newCapillary - capillaryEnergy S oldCapillary) / dt ≤
        newCapillary * nonwetIncrement := by
  sorry

end OMA.S_arxiv_2004_09860
