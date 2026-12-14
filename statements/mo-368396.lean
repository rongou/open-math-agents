import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.S_mo_368396

open MeasureTheory

/--
MO 368396 asks whether every bounded-variation extension operator `E : BV(Ω) → BV(ℝ^d)`
on a BV-extension domain `Ω` satisfies `|∇(Eu)|(∂Ω) = 0` (no jump mass on `∂Ω`).

As noted in the discussion, the answer is NO in general: on the Lipschitz domain
`Ω = (0, 1) ⊂ ℝ`, the zero-extension operator `E u = Set.indicator (Set.Ioo 0 1) u` is a
bounded BV-extension operator, yet for the constant function `u ≡ 1` (which has zero
interior variation on `(0, 1)`, i.e. `∫_0^1 u(x) φ'(x) dx = 0` for all `C¹` test functions
vanishing at `{0, 1}`), the distributional derivative of `Eu` on `ℝ` satisfies
`∫_ℝ (Eu)(x) φ'(x) dx = φ(1) - φ(0)` for every `C¹` bounded test function `φ`, giving
total variation `2 > 0` supported on `∂Ω = {0, 1}` (attained by `φ(x) = -cos(π x)`).

This statement encodes the affirmative claim that every extension operator `E` mapping
`u ≡ 1` on `(0, 1)` to a function of bounded variation on `ℝ` has zero global variation
`∫_ℝ (Eu)(x) φ'(x) dx = 0` for all `C¹` test functions with `|φ| ≤ 1`, which is disproved
in `OMA.disproof`.

Credit: @yhay81
-/
theorem main :
    ∀ (E : (ℝ → ℝ) → (ℝ → ℝ)),
      (∀ (u : ℝ → ℝ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → E u x = u x) →
      (∃ M : ℝ, ∀ (φ : ℝ → ℝ),
        Differentiable ℝ φ → Continuous (deriv φ) → (∀ x : ℝ, |φ x| ≤ 1) →
        |∫ x : ℝ, E (fun _ => 1) x * deriv φ x| ≤ M) →
      ∀ (φ : ℝ → ℝ),
        Differentiable ℝ φ → Continuous (deriv φ) → (∀ x : ℝ, |φ x| ≤ 1) →
        ∫ x : ℝ, E (fun _ => 1) x * deriv φ x = 0 := by
  sorry

end OMA.S_mo_368396
