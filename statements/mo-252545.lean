import Mathlib

/-!
# Local root number calculation

Source: https://mathoverflow.net/questions/252545, asked by chluo.
Credit: @evnsnclr

For a discrete-series parameter from the real Weil group to the complex symplectic
group, the root number at one half is the product of the signs with exponents
given by the Harish-Chandra entries plus one half.

The source writes a strictly decreasing list of positive half-integers starting
at a₁ and ending at aₙ. The rank n is positive, and an entry aⱼ is encoded by
the natural number kⱼ with aⱼ = kⱼ + 1/2. Thus 2aⱼ = 2kⱼ + 1 and
aⱼ + 1/2 = kⱼ + 1. Lean indexes the entries by Fin n.

For the source's map from W_ℝ to Sp(2n)(ℂ), use the presentation of W_ℝ by
ℂˣ and j with j² = -1 and j z j⁻¹ = conj(z). Continuity on ℂˣ gives continuity
on both cosets. Mathlib uses the standard split symplectic basis. The source's
remark gives the restriction of each summand as diagonal with entries
(z/conj(z)) raised to ±aⱼ. In polar coordinates these characters are
(z/‖z‖) raised to ±(2kⱼ + 1), so the normal form uses integer powers.

The remark takes the direct sum in the standard 2n-dimensional representation,
computes the epsilon factors using Knapp, and multiplies them over the irreducible
summands. Use the standard additive character x ↦ exp(2πix)
from Knapp (1.5) with his formula (3.7) for the two-dimensional constituents.
For a positive angular weight l, its multiplicity in the restriction to ℂˣ
counts the constituents of type (l, 0) in Knapp (3.3). Each contributes i^(l+1).
The epsilon factor is constant in s in this normalization.
https://math.stonybrook.edu/~aknapp/pdf-files/motives.pdf

For the numerical checks, counted positive-weight eigenvalues in the diagonal
normal forms at z = 0.6 + 0.8i. Compared Knapp's product with the proposed
Harish-Chandra signs for tuples (1/2), (3/2), (5/2, 1/2), and (7/2, 5/2, 3/2).
The two products agreed, giving -1, 1, 1, and -1, respectively.
-/

namespace OMA.S_mo_252545

open scoped BigOperators

abbrev Sp (n : ℕ) := Matrix.symplecticGroup (Fin n) ℂ

abbrev Coordinates (n : ℕ) := Fin n ⊕ Fin n

/-- A continuous symplectic representation of the real Weil group, specified
by the images of its complex subgroup and its generator j. -/
structure SymplecticWeilRepresentation (n : ℕ) where
  onComplex : ℂˣ →* Sp n
  onJ : Sp n
  continuous_onComplex :
    Continuous (fun z : ℂˣ => (onComplex z : Matrix (Coordinates n) (Coordinates n) ℂ))
  onJ_sq : onJ ^ 2 = onComplex (-1)
  onJ_conjugates : ∀ z : ℂˣ,
    onJ * onComplex z * onJ⁻¹ = onComplex (Units.map (starRingEnd ℂ).toMonoidHom z)

/-- The phase z / |z| of a nonzero complex number. -/
noncomputable def phase (z : ℂˣ) : ℂ :=
  (z : ℂ) / (‖(z : ℂ)‖ : ℂ)

/-- The restriction to the complex subgroup in the symplectic weight basis. -/
noncomputable def complexNormalForm {n : ℕ} (k : Fin n → ℕ) (z : ℂˣ) :
    Matrix (Coordinates n) (Coordinates n) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun j => phase z ^ (2 * k j + 1))
    (fun j => (phase z ^ (2 * k j + 1))⁻¹))

/-- The discrete-series normal form with Harish-Chandra entries kⱼ + 1/2. -/
def HasHarishChandraParameter {n : ℕ} (φ : SymplecticWeilRepresentation n)
    (k : Fin n → ℕ) : Prop :=
  StrictAnti k ∧ ∃ P : Sp n, ∀ z : ℂˣ,
    (P⁻¹ * φ.onComplex z * P : Sp n).val = complexNormalForm k z

/-- The subspace on which ℂˣ acts by the angular character of weight l. -/
noncomputable def angularWeightSpace {n : ℕ} (φ : SymplecticWeilRepresentation n)
    (l : ℕ) : Submodule ℂ (Coordinates n → ℂ) :=
  ⨅ z : ℂˣ, LinearMap.ker
    ((φ.onComplex z).val.mulVecLin - (phase z ^ l) • LinearMap.id)

/-- The root number at one half, using Knapp's (3.7) for the irreducible
two-dimensional constituents. The finite product uses positive weights l = m + 1. -/
noncomputable def rootNumber {n : ℕ} (φ : SymplecticWeilRepresentation n)
    {k : Fin n → ℕ} (_ : HasHarishChandraParameter φ k) : ℂ :=
  ∏ᶠ m : ℕ, Complex.I ^ ((m + 2) * Module.finrank ℂ (angularWeightSpace φ (m + 1)))

theorem main :
    ∀ {n : ℕ+} (φ : SymplecticWeilRepresentation n) (k : Fin (n : ℕ) → ℕ)
      (hφ : HasHarishChandraParameter φ k),
    rootNumber φ hφ = ∏ j, (-1 : ℂ) ^ (k j + 1) := by
  sorry

end OMA.S_mo_252545
