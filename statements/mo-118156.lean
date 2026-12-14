import Mathlib.Data.Int.Basic

/-!
# Asymptotics of arithmetic Fuchsian groups and Shimura curves

Source: https://mathoverflow.net/questions/118156 (question body, first paragraph: the family of
binary Hermitian forms `H_n(x, y) = x * conj(x) - n * y * conj(y)` over the Eisenstein integers
`ℤ[ω]`, where `n` ranges over positive integers for which `H_n` does not nontrivially represent
zero).
Credit: @yhay81

For `x = a + b ω` and `y = c + d ω` in `ℤ[ω]` (`ω = e^{2πi/3}`, satisfying `ω² + ω + 1 = 0`),
the Eisenstein norm is `N(a + b ω) = a² - a * b + b²`. The smallest positive integer `n` that is
not a norm from `ℤ[ω]` is `n = 2`. We state that `H_2` is anisotropic over `ℤ[ω]`: the equation
`a² - a * b + b² = 2 * (c² - c * d + d²)` has only the trivial integer solution
`a = b = c = d = 0`.

Not stated here: the arithmetic Fuchsian groups `Γ_n = SU(H_n, ℤ[ω])` and the asymptotic
invariants of the associated Shimura curves `X_n`.
-/

namespace OMA.S_mo_118156

theorem main :
    ∀ a b c d : ℤ,
      a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

end OMA.S_mo_118156
