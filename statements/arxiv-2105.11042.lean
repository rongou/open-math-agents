import Mathlib

/-!
# The deterministic content of the Ouaki–Pitman concave-majorant map

Source: arXiv:2105.11042 (M. Ouaki, J. Pitman, Markovian structure in the concave majorant of
Brownian motion), Theorem `markov-chain`: the map on `(0,∞)^3 × (0,1)`
`F(t,r,q,u) = (u^2(t+q), u(1-u)(t+q) + ur, r^2 q/(t(t+q)), r/(r + (1-u)(t+q)))`
is one-to-one and preserves the law of `(χ₃² β², χ₃² β(1-β), χ₁², U)` with `β ~ beta(1,2)`,
`U` uniform on `[0,1]` and `χ₃, β, χ₁, U` independent.

That law has on `(0,∞)^3 × (0,1)` the density
`f(t,r,q,u) = 2 r t^{-3/2} q^{-1/2} exp(-(t+r)^2/(2t) - q/2) / (2π)`
(substitute `t = X b^2`, `r = X b(1-b)` with `X ~ χ₃²`, `b ~ beta(1,2)`, and multiply by the
`χ₁²` density). Stated here, the facts that make up the theorem's first claim by the change of
variables formula:

1. `F` maps `(0,∞)^3 × (0,1)` bijectively onto itself;
2. the determinant of the matrix of partial derivatives of `F` (rows: the four components of
   `F`; columns: `∂/∂t, ∂/∂r, ∂/∂q, ∂/∂u`; with `s = t + q` and `D = r + (1-u)s`) equals
   `J = u^2 r^2 s/(t^2 D) > 0`;
3. `f(F(x)) · J(x) = f(x)` on the domain.

The measure-theoretic conclusion and the Markov-chain consequences are not stated.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2105_11042

theorem main :
    Set.BijOn
      (fun x : ℝ × ℝ × ℝ × ℝ =>
        (x.2.2.2 ^ 2 * (x.1 + x.2.2.1),
          x.2.2.2 * (1 - x.2.2.2) * (x.1 + x.2.2.1) + x.2.2.2 * x.2.1,
          x.2.1 ^ 2 * x.2.2.1 / (x.1 * (x.1 + x.2.2.1)),
          x.2.1 / (x.2.1 + (1 - x.2.2.2) * (x.1 + x.2.2.1))))
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧ x.2.2.2 < 1}
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧ x.2.2.2 < 1} ∧
    ∀ t r q u : ℝ, 0 < t → 0 < r → 0 < q → 0 < u → u < 1 →
      let s := t + q
      let D := r + (1 - u) * s
      let J := u ^ 2 * r ^ 2 * s / (t ^ 2 * D)
      let T := u ^ 2 * s
      let R := u * (1 - u) * s + u * r
      let Q := r ^ 2 * q / (t * s)
      Matrix.det !![u ^ 2, 0, u ^ 2, 2 * u * s;
          u * (1 - u), u, u * (1 - u), (1 - 2 * u) * s + r;
          -(r ^ 2 * q * (2 * t + q)) / (t * s) ^ 2, 2 * r * q / (t * s), r ^ 2 / s ^ 2, 0;
          -(r * (1 - u)) / D ^ 2, (1 - u) * s / D ^ 2, -(r * (1 - u)) / D ^ 2, r * s / D ^ 2]
        = J ∧
      0 < J ∧
      2 * R / (T * Real.sqrt T * Real.sqrt Q) * Real.exp (-(T + R) ^ 2 / (2 * T) - Q / 2)
          / (2 * Real.pi) * J =
        2 * r / (t * Real.sqrt t * Real.sqrt q) * Real.exp (-(t + r) ^ 2 / (2 * t) - q / 2)
          / (2 * Real.pi) := by
  sorry

end OMA.S_arxiv_2105_11042
