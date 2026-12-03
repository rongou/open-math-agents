import Mathlib

/-!
# The quadratic form of the mixed derivative on L²

Source: https://mathoverflow.net/questions/458307
Credit: @harryxo

The final question asks whether the two integrals of the mixed derivative against
the original function and its complex conjugate agree when both the function and
its mixed derivative are square-integrable.

Formalization notes:
* The two copies of real (d)-space are the two coordinate blocks of
  `EuclideanSpace ℝ (Fin d ⊕ Fin d)`, with its Euclidean Lebesgue measure.
* The sum of mixed partial derivatives is taken in the sense of tempered
  distributions. The hypothesis states that this distribution equals the one
  induced by an L² function `g`.
* The derivative has real coefficients, so the mixed derivative of the complex
  conjugate of `f` is the complex conjugate of `g`. Both integrals are
  absolutely integrable by Cauchy–Schwarz.
-/

open MeasureTheory
open scoped LineDeriv SchwartzMap

namespace OMA.S_mo_458307

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)

noncomputable def xDirection {d : ℕ} (i : Fin d) : Space d :=
  EuclideanSpace.single (Sum.inl i) 1

noncomputable def yDirection {d : ℕ} (i : Fin d) : Space d :=
  EuclideanSpace.single (Sum.inr i) 1

noncomputable def mixed {d : ℕ} (f : 𝓢'(Space d, ℂ)) : 𝓢'(Space d, ℂ) :=
  ∑ i : Fin d, ∂_{xDirection i} (∂_{yDirection i} f)

theorem main : ∀ (d : ℕ), 0 < d → ∀ (f g : Lp ℂ 2 (volume : Measure (Space d))),
    (g : 𝓢'(Space d, ℂ)) = mixed (f : 𝓢'(Space d, ℂ)) →
    (∫ z, star (f z) * g z) = ∫ z, f z * star (g z) := by
  sorry

end OMA.S_mo_458307
