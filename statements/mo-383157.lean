import Mathlib.Data.Rat.Defs

/-! # Skew-symmetry and 2-cocycle identity of the Virasoro central extension
Source: https://mathoverflow.net/questions/383157 (question body, Virasoro bracket)

The question recalls the Virasoro algebra bracket
`[L_n, L_m] = (n - m) L_{m + n} + ((n^3 - n) / 12) δ_{n, -m} C`
and asks about its relation to the Laplace eigenvalue of Maass forms.

We formalize the skew-symmetry and Lie algebra 2-cocycle (Jacobi) identity for
the Virasoro central extension cocycle `ω : ℤ → ℤ → ℚ` defined by
`ω n m = if n + m = 0 then ((n : ℚ)^3 - n) / 12 else 0`:
for all `n, m, k : ℤ`,
1. `ω n m = -ω m n`, and
2. `(n - m) * ω (n + m) k + (m - k) * ω (m + k) n + (k - n) * ω (k + n) m = 0`.

Credit: @yhay81

Not stated: Maass cusp form Laplace eigenvalues or any relation between them
and the Virasoro algebra.
-/
namespace OMA.S_mo_383157

def virasoroCocycle (n m : ℤ) : ℚ :=
  if n + m = 0 then ((n : ℚ) ^ 3 - (n : ℚ)) / 12 else 0

theorem main :
    (∀ n m : ℤ, virasoroCocycle n m = -virasoroCocycle m n) ∧
    (∀ n m k : ℤ,
      ((n - m : ℤ) : ℚ) * virasoroCocycle (n + m) k +
      ((m - k : ℤ) : ℚ) * virasoroCocycle (m + k) n +
      ((k - n : ℤ) : ℚ) * virasoroCocycle (k + n) m = 0) := by
  sorry

end OMA.S_mo_383157
