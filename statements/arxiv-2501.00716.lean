import Mathlib

/-!
# The polynomials ξ̂_n of simple Hurwitz numbers

Source: https://arxiv.org/abs/2501.00716, the unlabeled Theorem "Polynomiality" that follows
the definition `eq:xihat` (Motohico Mulase, "In Search of a Hidden Curve")

The paper defines `ξ̂_n(t) = ξ_n(w(t))` and, by its equation `eq:wxyt`
(`-d/dw = t²(t - 1) d/dt`) and `ξ̂_0 = t - 1`, its proof computes
`ξ̂_n(t) = t²(t - 1) d/dt ξ̂_{n-1}(t) = (t²(t - 1) d/dt)^n (t - 1)`; that recursion is the
definition `hxi` used here, in `ℤ[t]`. The theorem: for `n ≥ 0`, `ξ̂_n` is a polynomial of degree
`2n + 1`, and for `n > 0`
`ξ̂_n(t) = (2n-1)!! t^{2n+1} - ((2n+1)!!/3) t^{2n} + ⋯ + a_n t^{n+2} + (-1)^n n! t^{n+1}`,
where `a_n = -[(n+1) a_{n-1} + (-1)^n n!]`.

Stated here for `n ≥ 1`: the degree is `2n + 1` with leading coefficient `(2n-1)!!`; the
coefficient of `t^{2n}` is `-(2n+1)!!/3` (written `3 · coeff = -(2n+1)!!`); the coefficient of
`t^{n+1}` is `(-1)^n n!` and all lower coefficients vanish; and `a_n`, the coefficient of
`t^{n+2}`, satisfies the recursion for `n ≥ 2`.

Credit: @yhay81

Not stated: the identification of `a_n` with OEIS sequences, and the paper's other results on
Hurwitz numbers and hidden curves.
-/

namespace OMA.S_arxiv_2501_00716

open Polynomial

/-- `ξ̂_0 = t - 1`, `ξ̂_{n+1} = t²(t - 1) d/dt ξ̂_n`. -/
noncomputable def hxi : ℕ → ℤ[X]
  | 0 => X - 1
  | n + 1 => X ^ 2 * (X - 1) * derivative (hxi n)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (hxi n).natDegree = 2 * n + 1 ∧
    (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) ∧
    3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) ∧
    (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
    (∀ k ≤ n, (hxi n).coeff k = 0) ∧
    (2 ≤ n → (hxi n).coeff (n + 2) =
      -((n + 1) * (hxi (n - 1)).coeff (n + 1) + (-1) ^ n * (n.factorial : ℤ))) := by
  sorry

end OMA.S_arxiv_2501_00716
