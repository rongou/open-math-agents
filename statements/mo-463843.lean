import Mathlib
/-! # Characterization of an integral operator with a Bessel kernel
https://mathoverflow.net/questions/463843

Use the Fourier multiplier identity of the question, with unnormalized input Fourier coefficients and normalized output coefficients. The range on L² is a factorially weighted Fourier space.
-/
namespace OMA.S_mo_463843
noncomputable def scale (m : ℕ) : ℝ := (2:ℝ)^m * m.factorial
/-- Correction to the leading Bessel series term at argument one. -/
noncomputable def term (m k : ℕ) : ℝ := (-1:ℝ)^k * (1/4:ℝ)^k * (m.factorial / ((m+k).factorial : ℝ)) / k.factorial
/-- J_m(1), by its defining power series, splitting off the leading term. -/
noncomputable def J (m : ℕ) : ℝ := (1 + ∑' k, term m (k+1)) / scale m
noncomputable def K (s : ℤ → ℂ) (n : ℤ) := ((J n.natAbs ^ 2 : ℝ) : ℂ) * s n

theorem main : ∀ f : ℤ → ℂ,
    (∃ s : ℤ → ℂ, Summable (fun n => ‖s n‖^2) ∧ K s = f) ↔
      Summable (fun n => (scale n.natAbs ^ 2 * ‖f n‖)^2) := by sorry
end OMA.S_mo_463843
