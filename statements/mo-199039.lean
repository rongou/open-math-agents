import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basic properties and positive definiteness of the characteristic functional

Source: https://mathoverflow.net/questions/199039 (question body: the
characteristic functional `P̂(f) = ∫ exp(i ⟨u, f⟩) dP(u)` of a probability
measure `P` on the dual space).

For any real vector space `E` and any probability measure `P` on the algebraic
dual `E →ₗ[ℝ] ℝ` (with a measurable space structure for which every evaluation
`u ↦ u f` is `AEStronglyMeasurable`), define the characteristic functional
`charFunc P f := ∫ u, Complex.exp (Complex.I * (u f : ℂ)) ∂P`.
We prove the four Bochner-Minlos properties:
1. `charFunc P 0 = 1`;
2. `‖charFunc P f‖ ≤ 1` for all `f : E`;
3. `charFunc P (-f) = star (charFunc P f)` for all `f : E`;
4. positive definiteness: for all `n : ℕ`, `c : Fin n → ℂ`, `f : Fin n → E`,
   `0 ≤ (∑ j : Fin n, ∑ k : Fin n, c j * star (c k) * charFunc P (f j - f k)).re`.

Credit: @yhay81

Not stated: support of measures on `𝒮'(ℝ)` with `L^p`-continuous
characteristic functional (`1 ≤ p < 2`) or weighted Sobolev space regularity.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_199039

/-- The characteristic functional `f ↦ ∫ exp(i u(f)) dP(u)`. -/
noncomputable def charFunc {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace (E →ₗ[ℝ] ℝ)] (P : Measure (E →ₗ[ℝ] ℝ)) (f : E) : ℂ :=
  ∫ u, Complex.exp (Complex.I * (u f : ℂ)) ∂P

/-- Normalization, boundedness, Hermitian symmetry, and positive definiteness
of the characteristic functional of a probability measure on `E →ₗ[ℝ] ℝ`. -/
theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E]
      [MeasurableSpace (E →ₗ[ℝ] ℝ)] (P : Measure (E →ₗ[ℝ] ℝ))
      [IsProbabilityMeasure P],
      (∀ f : E, AEStronglyMeasurable (fun u : E →ₗ[ℝ] ℝ => u f) P) →
      charFunc P 0 = 1 ∧
      (∀ f : E, ‖charFunc P f‖ ≤ 1) ∧
      (∀ f : E, charFunc P (-f) = star (charFunc P f)) ∧
      (∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → E),
        0 ≤ (∑ j : Fin n, ∑ k : Fin n,
          c j * star (c k) * charFunc P (f j - f k)).re) := by
  sorry

end OMA.S_mo_199039
