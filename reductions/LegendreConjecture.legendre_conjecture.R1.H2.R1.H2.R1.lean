import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

-- Reduction LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1 of step LegendreConjecture.legendre_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Chebyshev `ψ` Prime-Power Elimination in Square Gaps (`LegendreConjecture`)

Reduces `OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H2` (existence of an odd-parity
offset `1 ≤ d ≤ 2 * n` with `(n ^ 2 + d).Prime` for every `n > 1000`) to a Chebyshev `ψ`-function
lower bound over the square gap `(n ^ 2, (n + 1) ^ 2)`:

* `H1`: **Chebyshev Prime-Power Elimination Bridge** — between `n ^ 2` and `(n + 1) ^ 2` there
  are no integer squares (`m = 2`) and at most one `m`-th power for each exponent
  `3 ≤ m ≤ Nat.log 2 ((n + 1) ^ 2)`, each contributing at most `Real.log (n + 1)` to
  `∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k`. Hence whenever
  this Chebyshev sum exceeds `(Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log (n + 1)`, the interval
  contains a prime `p = n ^ 2 + d` with `1 ≤ d ≤ 2 * n`, which is automatically odd (since
  `p > 1000 ^ 2 ≥ 2`), forcing `(n + d) % 2 = 1`.
* `H2`: **Chebyshev `ψ` Square-Gap Lower Bound** — for every `n > 1000`,
  `(Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log (n + 1) < ∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k`.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1

/-- Chebyshev prime-power elimination in square gaps: exceeding the proper-prime-power ceiling
`(Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log (n + 1)` forces a prime `n ^ 2 + d` (`1 ≤ d ≤ 2 * n`)
with odd parity `(n + d) % 2 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) <
      ∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime

/-- Chebyshev `ψ`-function lower bound in square intervals `(n ^ 2, (n + 1) ^ 2)` for `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) <
      ∑ k ∈ Finset.Icc (n ^ 2 + 1) (n ^ 2 + 2 * n), ArithmeticFunction.vonMangoldt k

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  exact h1 n hn (h2 n hn)

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1
