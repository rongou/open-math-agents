import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

/-!
# Christoffel–Darboux identity for the Hermite polynomial GUE kernel

Source: https://mathoverflow.net/questions/135526 (question body on the Gaudin–Mehta
Hermite polynomial kernel `K_n(x, y) = ∑_{k=0}^{n-1} φ_k(x) φ_k(y)` for the Gaussian
Unitary Ensemble).
Credit: @yhay81

We define the physicists' Hermite polynomials `hermitePoly : ℕ → ℝ → ℝ` recursively by
`H_0(x) = 1`, `H_1(x) = 2x`, and `H_{n+2}(x) = 2x H_{n+1}(x) - 2(n+1) H_n(x)`.
We state the Christoffel–Darboux identity for the GUE Hermite kernel sum: for all `n : ℕ`
and `x, y : ℝ`,
`(x - y) * ∑ k ∈ Finset.range (n + 1), (H_k(x) * H_k(y)) / (2^k * k!) =`
`  (H_{n+1}(x) * H_n(y) - H_n(x) * H_{n+1}(y)) / (2^{n+1} * n!)`.

Not stated here: the semiclassical (WKB) derivation of the Wigner semicircle law for the GUE
eigenvalue density (the question's open inquiry).
-/

namespace OMA.S_mo_135526

/-- Physicists' Hermite polynomials `H_n(x)` defined by the three-term recurrence. -/
def hermitePoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * hermitePoly (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * hermitePoly n x

theorem main :
    ∀ (n : ℕ) (x y : ℝ),
      (x - y) * ∑ k ∈ Finset.range (n + 1),
        (hermitePoly k x * hermitePoly k y) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
      (hermitePoly (n + 1) x * hermitePoly n y - hermitePoly n x * hermitePoly (n + 1) y) /
        ((2 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) := by
  sorry

end OMA.S_mo_135526
