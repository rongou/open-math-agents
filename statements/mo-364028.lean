import Mathlib

namespace OMA.S_mo_364028

/-!
MathOverflow 364028: "Quadratic extensions of cyclotomic numbers by absolute values of elements"
https://mathoverflow.net/questions/364028

The post gives the explicit cyclotomic element `z = 1 + (2 + √2)i ∈ ℚ(ζ_8)` and asserts that:
1. Its absolute value is `|z| = √(7 + 4√2)`.
2. The minimal polynomial of `|z|` over `ℚ` is `p(X) = X^4 - 14X^2 + 17` (monic, annihilating `|z|`,
   and irreducible over `ℚ`).
3. The extension `ℚ(|z|)/ℚ` is not normal (the real conjugate root `√(7 - 4√2)` of `p` does not
   lie in `ℚ(|z|) = ℚ + ℚ|z| + ℚ|z|^2 + ℚ|z|^3`), which implies `|z|` is not a cyclotomic number
   (since every subextension of an abelian extension of `ℚ` is normal).
-/

/-- The cyclotomic element `z = 1 + (2 + √2)i ∈ ℚ(ζ_8)`. -/
noncomputable def z : ℂ :=
  1 + ((2 + Real.sqrt 2 : ℝ) : ℂ) * Complex.I

/-- The biquadratic polynomial `p(X) = X^4 - 14X^2 + 17 ∈ ℚ[X]`. -/
noncomputable def p : Polynomial ℚ :=
  Polynomial.X ^ 4 - 14 * Polynomial.X ^ 2 + 17

theorem main :
    ‖z‖ = Real.sqrt (7 + 4 * Real.sqrt 2) ∧
    p.Monic ∧
    Polynomial.aeval ‖z‖ p = 0 ∧
    Irreducible p ∧
    (∀ a b c d : ℚ,
      (a : ℝ) + (b : ℝ) * ‖z‖ + (c : ℝ) * ‖z‖ ^ 2 + (d : ℝ) * ‖z‖ ^ 3 ≠
        Real.sqrt (7 - 4 * Real.sqrt 2)) := by
  sorry

end OMA.S_mo_364028
