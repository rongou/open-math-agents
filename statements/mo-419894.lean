import Mathlib

/-!
# Singular-integral truncations of the Riesz transform of a constant

Source: https://mathoverflow.net/questions/419894
Credit: @marcusbuffett
-/

namespace OMA.S_mo_419894

open Set MeasureTheory

noncomputable def radius (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

noncomputable def kernel (z : ℝ × ℝ) : ℝ := z.1 / radius z ^ 3

/-- In coordinates relative to the center, every concentric annulus has
integral zero, while deleting just the central disk leaves a kernel that is
not Lebesgue integrable. Swapping the axes gives the same conclusions for
the other Riesz coordinate. -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      (∀ R : ℝ, let A := {z | ε ≤ radius z ∧ radius z ≤ R}
        IntegrableOn kernel A ∧ ∫ z in A, kernel z = 0) ∧
      ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
  sorry

end OMA.S_mo_419894
