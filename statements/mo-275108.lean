import Mathlib

/-!
# Fourier support of the restricted paraboloid extension

MathOverflow question 275108 asks for the Fourier support of the unlocalized
three-dimensional extension after fixing the second spatial coordinate.
https://mathoverflow.net/questions/275108

The claim is stated by testing the distributional Fourier transform against Schwartz
functions vanishing on the one-sided parabolic slab. The phase is split using the
exponential addition formula. For strip width C / K and K ≥ 1, the slab thickness
C² / K is a constant multiple of K⁻¹ as in the question.
-/

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace OMA.S_mo_275108

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def strip (C K : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.2 < C / K}

noncomputable def frequency (p : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 ![p.1, p.1 ^ 2 + p.2 ^ 2]

def slab (δ : ℝ) : Set Plane :=
  {w | w 0 ∈ Set.Icc 0 1 ∧ w 1 - (w 0) ^ 2 ∈ Set.Icc 0 δ}

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * t) * Complex.I)

noncomputable def extension (C K y : ℝ) (g : ℝ × ℝ → ℂ) (q : Plane) : ℂ :=
  ∫ p in strip C K, g p * phase (p.2 * y) * phase (inner ℝ q (frequency p))

theorem main : ∀ (C K y : ℝ), 0 < C → 1 ≤ K → ∀ (g : ℝ × ℝ → ℂ),
    IntegrableOn g (strip C K) → ∀ (φ : 𝓢(Plane, ℂ)),
    (∀ w ∈ slab (C ^ 2 / K), φ w = 0) →
    ∫ q, (𝓕 φ) q * extension C K y g q = 0 := by
  sorry

end OMA.S_mo_275108
