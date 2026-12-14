import Mathlib

/-!
# A De Giorgi-type iteration lemma

Source: arXiv:2603.29048, Appendix, Lemma `conv`. Let `(y_n)_{n ≥ 0}` be nonnegative reals with
`y_{n+1} ≤ C b^n y_n^{1+ε}` for all `n ≥ 0`, where `C > 0`, `b > 1`, `ε > 0`. If
`y_0 ≤ θ := C^{-1/ε} b^{-1/ε²}`, then `y_n ≤ θ b^{-n/ε}` for all `n`; in particular
`y_n → 0`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2603_29048

theorem main :
    ∀ (y : ℕ → ℝ) (C b ε : ℝ), (∀ n, 0 ≤ y n) → 0 < C → 1 < b → 0 < ε →
      (∀ n : ℕ, y (n + 1) ≤ C * b ^ n * y n ^ (1 + ε)) →
      y 0 ≤ C ^ (-1 / ε) * b ^ (-1 / ε ^ 2) →
      (∀ n : ℕ, y n ≤ C ^ (-1 / ε) * b ^ (-1 / ε ^ 2) * b ^ (-(n : ℝ) / ε)) ∧
        Filter.Tendsto y Filter.atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2603_29048
