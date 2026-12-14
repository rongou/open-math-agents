import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Odd derivatives at $s = 1$ vanish for smooth functions symmetric about $s = 1$

Source: https://mathoverflow.net/questions/324999 (comment on the question:
"If $i$ is odd then the $i$-th derivative of the completed $L$-function $\Lambda(E, s)$ vanishes
at $s = 1$.")

For an elliptic curve $E / \mathbb{Q}$ of rank $0$ (root number $+1$), the completed $L$-function
satisfies the functional equation $\Lambda(E, 2 - s) = \Lambda(E, s)$ and is smooth on $\mathbb{R}$.
We state this general consequence: for any real function `f : ℝ → ℝ` whose iterated derivatives
`iteratedDeriv n f` are all differentiable on `ℝ` and which satisfies `∀ s : ℝ, f (2 - s) = f s`,
every odd-order derivative at `1` vanishes (`Odd i → iteratedDeriv i f 1 = 0`).

Credit: @yhay81

Not stated here: the definition of $\Lambda(E, s)$ for an elliptic curve, the Birch and
Swinnerton-Dyer conjecture, or relations for $L''(E, 1)$.
-/

namespace OMA.S_mo_324999

/-- If `f : ℝ → ℝ` has differentiable iterated derivatives of all orders and satisfies
`f (2 - s) = f s` for all `s`, then `iteratedDeriv i f 1 = 0` for every odd `i`. -/
theorem main :
    ∀ f : ℝ → ℝ,
      (∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f)) →
      (∀ s : ℝ, f (2 - s) = f s) →
      ∀ i : ℕ, Odd i → iteratedDeriv i f 1 = 0 := by
  sorry

end OMA.S_mo_324999
