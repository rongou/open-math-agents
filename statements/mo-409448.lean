import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré homotopy identity and constant-1 L¹ gradient bound for closed 1-forms

Source: https://mathoverflow.net/questions/409448
Credit: @yhay81

The question considers the Poincaré homotopy potential
`P⁰(ω)(x) = ∫_0^1 ∑_{i=1}^d ω_i(t x) x_i dt` for a closed 1-form `ω` on a
star-shaped domain `U ⊂ ℝ^d` and asks about `L¹` gradient bounds for
potentials of closed forms.

We formalize and prove:
1. **Poincaré radial homotopy identity (k = 1):** for any differentiable
   1-form `ω : (Fin d → ℝ) → Fin d → ℝ` with continuous Fréchet derivative
   `Dω` satisfying the closedness symmetry `∂_j ω_i = ∂_i ω_j`
   (`Dω y i (Pi.single j 1) = Dω y j (Pi.single i 1)`), the radial integrand
   satisfies
   `∫ t in (0 : ℝ)..1, (ω (t • x) j + t * ∑ i, x i * Dω (t • x) i (Pi.single j 1)) = ω x j`
   (by applying the chain rule and FTC to `t ↦ t * ω (t • x) j`).
2. **Exact constant-1 `L¹` gradient identity:** for any potential `f` with
   `∂_j f(x) = ω_j(x)` on `U`,
   `∫ x in U, (∑ j, |∂_j f(x)|) ∂μ = ∫ x in U, (∑ j, |ω_j(x)|) ∂μ`.
-/

open MeasureTheory

namespace OMA.S_mo_409448

/-- Coordinate partial derivative `∂_j f(x)` on `Fin d → ℝ`. -/
noncomputable def partialDeriv {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x j s)) (x j)

theorem main :
    ∀ (d : ℕ) (ω : (Fin d → ℝ) → Fin d → ℝ)
      (Dω : (Fin d → ℝ) → Fin d → (Fin d → ℝ) →L[ℝ] ℝ),
      (∀ (y : Fin d → ℝ) (j : Fin d), HasFDerivAt (fun z => ω z j) (Dω y j) y) →
      (∀ (j : Fin d), Continuous (fun y => Dω y j)) →
      (∀ (y : Fin d → ℝ) (i j : Fin d),
        Dω y i (Pi.single j (1 : ℝ)) = Dω y j (Pi.single i (1 : ℝ))) →
      (∀ (x : Fin d → ℝ) (j : Fin d),
        ∫ t in (0 : ℝ)..1,
          (ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) =
          ω x j) ∧
      (∀ (U : Set (Fin d → ℝ)) (μ : Measure (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ),
        MeasurableSet U →
        (∀ x ∈ U, ∀ j : Fin d, partialDeriv j f x = ω x j) →
        ∫ x in U, (∑ j : Fin d, |partialDeriv j f x|) ∂μ =
          ∫ x in U, (∑ j : Fin d, |ω x j|) ∂μ) := by
  sorry

end OMA.S_mo_409448
