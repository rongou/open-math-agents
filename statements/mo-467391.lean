import Mathlib

/-!
Source: https://mathoverflow.net/questions/467391
Formalization: AI-generated with Codex, submitted by @Genbox.

Fourier decay alone cannot imply pointwise continuity for a chosen representative: changing the zero function at one point leaves all Fourier integrals zero. This does not rule out regularity of an almost-everywhere equal representative.
-/
namespace OMA.S_mo_467391

open MeasureTheory

theorem main :
    let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
    (∀ ξ : ℝ, (∫ x : ℝ, (f x : ℂ) * Complex.exp (-(ξ * x) * Complex.I)) = 0) ∧
    ¬ Continuous f := by sorry

end OMA.S_mo_467391