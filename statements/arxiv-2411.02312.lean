import Mathlib

/-!
# A quantum-integer identity

Source: https://arxiv.org/abs/2411.02312, Lemma 3.2 (Gurvan Mével, Combinatorial Göttsche-Schroeter invariants in any genus)

The quantum integer is `[n] = (q^(n/2) - q^(-n/2)) / (q^(1/2) - q^(-1/2))`, with `[n]²` meaning
`([n])²` and `[n]₂ = [n](q²)`. The lemma states that for all integers `a, b`
`2 [a] [b] [a+b] = [2] ([a+b]² [a]₂ - [a+b]₂ [a]²) = [2] ([a]² [b]₂ + [a]₂ [b]²)`.

Modelling notes: the paper works with Laurent polynomials in `q^(1/2)`. Here `y` plays the
role of `q^(1/2)` in an arbitrary field `K`, so `q = y²`, and `qint y n = (y^n - y^(-n)) / (y - y⁻¹)`
for integer `n` (zpow). The denominators `y - y⁻¹` and `y² - y⁻²` (for `[n]₂`) must be nonzero,
which is the hypothesis `y ≠ 0` and `y ^ 4 ≠ 1` (the latter implies `y² ≠ 1`). This is the
identity at every such specialisation of `q^(1/2)`, equivalent to the identity in `ℤ[q^(±1/2)]`
(a Laurent polynomial identity holds iff it holds at all such points over `ℚ(y)`).
-/

namespace OMA.S_arxiv_2411_02312

/-- The quantum integer `[n]` evaluated at `y = q^(1/2)`. -/
noncomputable def qint {K : Type*} [Field K] (y : K) (n : ℤ) : K :=
  (y ^ n - y ^ (-n)) / (y - y⁻¹)

/-- `[n]₂ = [n](q²)`, i.e. `qint` at `y²`. -/
noncomputable def qint2 {K : Type*} [Field K] (y : K) (n : ℤ) : K :=
  qint (y ^ 2) n

theorem main : ∀ {K : Type*} [Field K] (y : K), y ≠ 0 → y ^ 4 ≠ 1 → ∀ a b : ℤ,
    2 * qint y a * qint y b * qint y (a + b) =
        qint y 2 * (qint y (a + b) ^ 2 * qint2 y a - qint2 y (a + b) * qint y a ^ 2) ∧
      qint y 2 * (qint y (a + b) ^ 2 * qint2 y a - qint2 y (a + b) * qint y a ^ 2) =
        qint y 2 * (qint y a ^ 2 * qint2 y b + qint2 y a * qint y b ^ 2) := by
  sorry

end OMA.S_arxiv_2411_02312
