import Mathlib

namespace OMA.S_mo_446179

/-- The two-dimensional affine Lie algebra is a concrete complete example
for MathOverflow 446179. In coordinates its bracket is
`[(a,b),(c,d)] = (0, a*d-b*c)`. The first assertion characterizes all
linear derivations `D(a,b) = (p*a+q*b, r*a+s*b)`; the second says the
center is zero; the third identifies every such derivation with the inner
derivation of `(s,-r)`. The general nilradical reduction is not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ p q r s : ℝ,
    ((∀ a b c d : ℝ,
      (q*(a*d-b*c), s*(a*d-b*c)) =
      (0, (p*a+q*b)*d-(r*a+s*b)*c+a*(r*c+s*d)-b*(p*c+q*d))) ↔
      (p = 0 ∧ q = 0)) ∧
    (∀ a b : ℝ, (∀ c d : ℝ, a*d-b*c = 0) ↔ (a = 0 ∧ b = 0)) ∧
    (∀ a b : ℝ, (0, r*a+s*b) = (0, s*b-(-r)*a)) := by
  sorry

end OMA.S_mo_446179