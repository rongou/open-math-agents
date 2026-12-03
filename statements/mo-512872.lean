import Mathlib

/-!
# The field of a nontrivial two-term Rogers dilogarithm identity

Source: https://mathoverflow.net/questions/512872
Credit: @masmt555

The source uses the two generators as a basis for its exponent arrays. We
express this by multiplicative independence, which makes the determinant
independent of the written representations. The determinant is evaluated at
both arguments, so both satisfy the stated algebraic-unit condition. The
two rows represent the second argument and its complement. The displayed
claim of cyclic degree three implies the degree bound in the final question.
-/

namespace OMA.S_mo_512872

noncomputable section

/-- Rogers' dilogarithm on the open unit interval. -/
def rogers (x : ℝ) : ℝ :=
  (∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2) +
    Real.log x * Real.log (1 - x) / 2

/-- An algebraic number whose inverse is also integral over the integers. -/
def algebraicUnit (z : ℝ) : Prop :=
  z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

/-- The rows give the powers representing z and its complement in the
ordered multiplicative basis x, 1-x. -/
def rogersArray (x z : ℝ) (m : ℤ) : Prop :=
  (∀ i j : ℤ, x ^ i * (1 - x) ^ j = 1 → i = 0 ∧ j = 0) ∧
    ∃ a b c d : ℤ, z = x ^ a * (1 - x) ^ b ∧
      1 - z = x ^ c * (1 - x) ^ d ∧ m = -(a * d - b * c)

theorem main : ∀ (x z : ℝ) (m : ℤ), 2 < m →
    x ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 →
    IsAlgebraic ℚ x → IsAlgebraic ℚ z →
    algebraicUnit x → algebraicUnit z → rogersArray x z m →
    (∃ c : ℚ, (m : ℝ) * rogers x + rogers z = (c : ℝ) * (Real.pi ^ 2 / 6)) →
    let K := IntermediateField.adjoin ℚ ({x, z} : Set ℝ)
    Module.finrank ℚ K = 3 ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* Multiplicative (ZMod 3)) := by
  sorry

end

end OMA.S_mo_512872
