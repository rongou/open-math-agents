import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Bol's identity for SL₂(ℝ) Möbius transformations

Source: https://mathoverflow.net/questions/396510 (question body).

In discussing the Eichler–Shimura isomorphism via `(k - 1)`-fold integration, the question
invokes Bol's identity: for `a d - b c = 1` and `j(M, z) = c * z + d`, the `n`-th derivative
(where `n = k - 1`) of `(c * w + d) ^ (n - 1) * f ((a * w + b) / (c * w + d))` equals
`(c * z + d) ^ (-n - 1) * f^{(n)} ((a * z + b) / (c * z + d))`.
Here `f : ℝ → ℝ` is smooth (`ContDiff ℝ ⊤ f`), `a, b, c, d : ℝ` satisfy `a * d - b * c = 1`,
`n : ℕ`, and `z : ℝ` satisfies `c * z + d ≠ 0`.

Credit: @yhay81

Not stated: the full Eichler–Shimura isomorphism for modular forms and its extension to
real-analytic or non-holomorphic forms.
-/

open scoped ContDiff

namespace OMA.S_mo_396510

/-- Bol's identity: for `a * d - b * c = 1`, smooth `f : ℝ → ℝ`, `n : ℕ`, and `c * z + d ≠ 0`,
`iteratedDeriv n (fun w => (c * w + d) ^ ((n : ℤ) - 1) * f ((a * w + b) / (c * w + d))) z =
  (c * z + d) ^ (-(n : ℤ) - 1) * iteratedDeriv n f ((a * z + b) / (c * z + d))`. -/
theorem main :
    ∀ (a b c d : ℝ), a * d - b * c = 1 →
      ∀ (f : ℝ → ℝ), ContDiff ℝ ⊤ f →
      ∀ (n : ℕ) (z : ℝ), c * z + d ≠ 0 →
        iteratedDeriv n (fun w => (c * w + d) ^ ((n : ℤ) - 1) * f ((a * w + b) / (c * w + d))) z =
          (c * z + d) ^ (-(n : ℤ) - 1) * iteratedDeriv n f ((a * z + b) / (c * z + d)) := by
  sorry

end OMA.S_mo_396510
