import Mathlib

/-!
# Ratios of Jacobi theta derivatives

Source: https://mathoverflow.net/questions/452987

The three ratios have convergent, derivative-free series formulas throughout the complex
nome disk, wherever the common denominator is nonzero. The natural-number index starts
at zero, so the positive Fourier frequency in the source is (n+1).
-/

namespace OMA.S_mo_452987

/-- The square of the positive Fourier frequency. -/
def exponent (n : ℕ) : ℕ := (n + 1) ^ 2

/-- The argument of the trigonometric factor. -/
def angle (v : ℂ) (n : ℕ) : ℂ := 2 * ((n + 1 : ℕ) : ℂ) * v

noncomputable def thetaTerm (v q : ℂ) (n : ℕ) : ℂ :=
  q ^ exponent n * Complex.cos (angle v n)

noncomputable def vTerm (v q : ℂ) (n : ℕ) : ℂ :=
  -(2 * ((n + 1 : ℕ) : ℂ)) * q ^ exponent n * Complex.sin (angle v n)

noncomputable def qTerm (v q : ℂ) (n : ℕ) : ℂ :=
  (exponent n : ℂ) * q ^ (exponent n - 1) * Complex.cos (angle v n)

/-- The theta function in the nome convention of the source. -/
noncomputable def theta (v q : ℂ) : ℂ := 1 + 2 * ∑' n, thetaTerm v q n

theorem main : ∀ v q C : ℂ, ‖q‖ < 1 →
    C + theta v q ^ 2 ≠ 0 →
    Summable (fun n => ‖thetaTerm v q n‖) ∧
    Summable (fun n => ‖vTerm v q n‖) ∧
    Summable (fun n => ‖qTerm v q n‖) ∧
    (deriv (fun w => theta w q) v) ^ 2 / (C + theta v q ^ 2) =
      (2 * ∑' n, vTerm v q n) ^ 2 / (C + theta v q ^ 2) ∧
    (deriv (theta v) q) ^ 2 / (C + theta v q ^ 2) =
      (2 * ∑' n, qTerm v q n) ^ 2 / (C + theta v q ^ 2) ∧
    deriv (fun w => theta w q) v * deriv (theta v) q / (C + theta v q ^ 2) =
      (2 * ∑' n, vTerm v q n) * (2 * ∑' n, qTerm v q n) / (C + theta v q ^ 2) := by
  sorry

end OMA.S_mo_452987
