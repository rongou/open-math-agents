import Mathlib

/-!
# A real conjugate of a singular modulus

Source: https://mathoverflow.net/questions/474231

The roots of a Hilbert class polynomial are the singular moduli
associated with the quadratic forms of its discriminant. The
principal form has leading coefficient one and gives a point
with real part zero or one half, up to integer translation.
Its q parameter is real, so its j value is real.
-/

namespace OMA.S_mo_474231

noncomputable def qParameter (z : ℂ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * z)

noncomputable def modularJ (z : ℂ) : ℂ :=
  let q := qParameter z
  let E := 1 + 240 * ∑' k : ℕ,
    ((k + 1 : ℕ) : ℂ) ^ 3 * q ^ (k + 1) / (1 - q ^ (k + 1))
  E ^ 3 / (q * ∏' k : ℕ, (1 - q ^ (k + 1)) ^ 24)

theorem main :
    ∀ (a : ℤ) (b n : ℕ), 0 < b → 0 < n →
      let z := ((a : ℂ) + Complex.I * (Real.sqrt (n : ℝ) : ℂ)) / (b : ℂ)
      IsAlgebraic ℚ (modularJ z) ∧
      ∃ (m : ℕ) (w : ℂ), 0 < m ∧
        (w = Complex.I * (Real.sqrt (m : ℝ) : ℂ) ∨
          w = (1 + Complex.I * (Real.sqrt (m : ℝ) : ℂ)) / 2) ∧
        (modularJ w).im = 0 ∧
        Polynomial.aeval (modularJ w) (minpoly ℚ (modularJ z)) = 0 := by
  sorry

end OMA.S_mo_474231
