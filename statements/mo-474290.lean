import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# MathOverflow 474290: Generalized Stokes's theorem and the relationship of volume to surface area of objects of arbitrary genus

For a bounded smooth body `S ⊂ ℝ^{m+1}` with boundary `M = ∂S` and shape operator
`A : M → Matrix (Fin m) (Fin m) ℝ`, the normal offset (`r`-parallel) volume for small `r`
is given by Weyl's tube formula
`V(r) = V₀ + ∫ t in 0..r, ∫ p, det(I + t • A(p)) dμ(p)`.

We formalize why `V'(0) = |∂S|` holds in arbitrary dimension independently of topology/genus,
and precisely where the genus `g` enters (at the third derivative in dimension 3 via Gauss-Bonnet):
1. **General `m`-dimensional tube Jacobian**: For every `m : ℕ` and `A : Matrix (Fin m) (Fin m) ℝ`,
   `det(1 + 0 • A) = 1` and `HasDerivAt (fun t => (1 + t • A).det) A.trace 0`.
2. **Arbitrary-dimension Weyl tube first and second derivatives**: For any finite measure space
   `(M, μ)` and bounded measurable shape-operator field `A : M → Matrix (Fin m) (Fin m) ℝ`,
   `HasDerivAt (tubeVolume V₀ μ A) (μ.real Set.univ) 0` (independent of `A` and genus) and
   `HasDerivAt (tubeArea μ A) (∫ p, (A p).trace ∂μ) 0`.
3. **Exact 3D (`m = 2`) Weyl-Steiner cubic and Gauss-Bonnet genus term**: For `m = 2`,
   `tubeVolume V₀ μ A r = V₀ + μ.real Set.univ * r + (∫ tr A) / 2 * r^2 + (∫ det A) / 3 * r^3`,
   so whenever Gauss-Bonnet gives `∫ p, (A p).det ∂μ = 4π(1 - g)`, the third derivative at `0`
   is `8π(1 - g)`.
4. **Canonical bodies from MO 474290 (circle, sphere `g = 0`, torus `g = 1`) and homothetic
   scaling**: Direct verification of the derivatives for the disk, sphere, torus, and homothetic
   scaling `r ↦ r^n * V₀`.
-/

namespace OMA.S_mo_474290

open MeasureTheory

/-- Integrated Weyl tube Jacobian `t ↦ ∫ p, det(I + t • A(p)) dμ(p)` at normal offset `t`. -/
noncomputable def tubeArea {M : Type*} [MeasurableSpace M] {m : ℕ}
    (μ : Measure M) (A : M → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : ℝ :=
  ∫ p, (1 + t • A p).det ∂μ

/-- Parallel-offset (`r`-tube) volume `V₀ + ∫ t in 0..r, tubeArea μ A t`. -/
noncomputable def tubeVolume {M : Type*} [MeasurableSpace M] {m : ℕ}
    (V₀ : ℝ) (μ : Measure M) (A : M → Matrix (Fin m) (Fin m) ℝ) (r : ℝ) : ℝ :=
  V₀ + ∫ t in (0 : ℝ)..r, tubeArea μ A t

theorem main :
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      (1 + (0 : ℝ) • A).det = 1 ∧
      HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0) ∧
    (∀ {M : Type} [MeasurableSpace M] {m : ℕ} (μ : Measure M) [IsFiniteMeasure μ]
      (V₀ : ℝ) (A : M → Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, AEStronglyMeasurable (fun p => A p i j) μ) →
      (∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) →
      HasDerivAt (tubeVolume V₀ μ A) (μ.real Set.univ) 0 ∧
      HasDerivAt (tubeArea μ A) (∫ p, (A p).trace ∂μ) 0) ∧
    (∀ {M : Type} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
      (V₀ : ℝ) (A : M → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, AEStronglyMeasurable (fun p => A p i j) μ) →
      (∃ C : ℝ, ∀ p i j, |A p i j| ≤ C) →
      (∀ r : ℝ,
        tubeVolume V₀ μ A r =
          V₀ + μ.real Set.univ * r +
            (∫ p, (A p).trace ∂μ) / 2 * r ^ 2 +
            (∫ p, (A p).det ∂μ) / 3 * r ^ 3) ∧
      (∀ g : ℕ, ∫ p, (A p).det ∂μ = 4 * Real.pi * (1 - (g : ℝ)) →
        HasDerivAt (deriv (deriv (tubeVolume V₀ μ A))) (8 * Real.pi * (1 - (g : ℝ))) 0)) ∧
    ((∀ r : ℝ, HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r) ∧
      (∀ R : ℝ,
        HasDerivAt (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3) (4 * Real.pi * R ^ 2) 0 ∧
        HasDerivAt (deriv (deriv (fun r : ℝ => (4 / 3 : ℝ) * Real.pi * (R + r) ^ 3)))
          (8 * Real.pi * (1 - (0 : ℕ))) 0) ∧
      (∀ R r₀ : ℝ,
        HasDerivAt (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)
          (4 * Real.pi ^ 2 * R * r₀) 0 ∧
        HasDerivAt (deriv (deriv (fun r : ℝ => 2 * Real.pi ^ 2 * R * (r₀ + r) ^ 2)))
          (8 * Real.pi * (1 - (1 : ℕ))) 0) ∧
      (∀ (n : ℕ) (V₀ : ℝ),
        HasDerivAt (fun r : ℝ => r ^ n * V₀) ((n : ℝ) * V₀) 1)) := by
  sorry

end OMA.S_mo_474290
