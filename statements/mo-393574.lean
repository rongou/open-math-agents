import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity

/-!
# Point-count polynomial of `ℙ^n` evaluated at `q = 1` and `q = -1`

Source: https://mathoverflow.net/questions/393574 (question body).
The question observes that for `X = ℙ^n`, the point-count polynomial
`p_n(q) = 1 + q + ... + q^n` evaluates to `p_n(1) = n + 1` (the Euler characteristic of
`ℙ^n(ℂ)`) and `p_n(-1) = 1` if `n` is even and `0` if `n` is odd (the Euler characteristic
of `ℙ^n(ℝ)`), and asks for conceptual explanations from `𝔽_1` and motivic viewpoints.

Conventions: For `n : ℕ` and `q : ℤ`, `projPoly n q := ∑ k ∈ Finset.range (n + 1), q ^ k`.
We prove the geometric-sum identity `(q - 1) * projPoly n q = q ^ (n + 1) - 1`,
`projPoly n 1 = n + 1`, and `projPoly n (-1) = if Even n then 1 else 0`.

Credit: @yhay81

Not stated: identification with `#ℙ^n(𝔽_q)` or topological Euler characteristics of
`ℙ^n(ℂ)` and `ℙ^n(ℝ)`, and the question's open conceptual inquiry on `𝔽_1` and motives.
-/

namespace OMA.S_mo_393574

/-- The point-count polynomial `p_n(q) = 1 + q + ... + q^n` of `ℙ^n`. -/
def projPoly (n : ℕ) (q : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), q ^ k

theorem main :
    ∀ (n : ℕ),
      (∀ q : ℤ, (q - 1) * projPoly n q = q ^ (n + 1) - 1) ∧
      projPoly n 1 = (n + 1 : ℤ) ∧
      projPoly n (-1) = if Even n then 1 else 0 := by
  sorry

end OMA.S_mo_393574
