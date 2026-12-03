import Mathlib

/-!
# The first factorial zeta series as a sum of exponential remainders

Source: https://math.stackexchange.com/questions/4507749
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This gives a series transformation for C₁, without asserting a
closed form. At each integer exponent at least two, zeta is its
positive Dirichlet series. Exchanging the two nonnegative sums and
summing over the exponent produces the exponential remainders.
The equality is stated for nonnegative extended-real sums.
-/

namespace OMA.S_mse_4507749

open scoped ENNReal

noncomputable def zeta (n : ℕ) : ℝ := ∑' k : ℕ, 1/((k:ℝ)+1)^n

theorem main :
    (∑' n : ℕ, ENNReal.ofReal (zeta (n+2)/(Nat.factorial (n+2):ℝ))) =
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (1/((k:ℝ)+1))-1-1/((k:ℝ)+1)) := by
  sorry

end OMA.S_mse_4507749