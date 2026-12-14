import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.CharZero.Defs

/-!
# Flat connections with logarithmic poles and p-adic parallel transport under choice of branch of logarithm

Source: https://mathoverflow.net/questions/44152
Credit: @yhay81

For the rank-2 flat connection with logarithmic poles `∇(f) = e ⊗ dt/t`, `∇(e) = 0` (i.e.
`t df/dt = e`, `de/dt = 0`), the question computes the parallel transport Taylor series
`∑_{i ≥ 0} (d^i f / dt^i)(q) (q' - q)^i / i!` and states that the coefficient of `e(q)` simplifies
to `- ∑_{i ≥ 1} (1 - q' q⁻¹)^i / i` (the logarithmic series for `log(q' q⁻¹)`). We formalize
over any field `K` of characteristic `0` that the derivative coefficients `c(0) = 0`,
`c(n + 1) = (-1)^n * n! * (q^(n + 1))⁻¹` satisfy the differentiation recurrence and that for
every truncation order `N : ℕ`, the Taylor polynomial equals `- ∑_{i=1}^N (1 - q' q⁻¹)^i / i`.
-/

namespace OMA.S_mo_44152

/-- Coefficient of `e` in `d^n f / dt^n` at `t = q` for the logarithmic connection `t df/dt = e`, `de/dt = 0`. -/
def derivCoeff {K : Type} [Field K] (q : K) : ℕ → K
  | 0 => 0
  | n + 1 => (-1 : K) ^ n * (n.factorial : K) * (q ^ (n + 1))⁻¹

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (q q' : K), q ≠ 0 →
      derivCoeff q 1 = q⁻¹ ∧
      (∀ n : ℕ, 1 ≤ n → derivCoeff q (n + 1) = -(n : K) * q⁻¹ * derivCoeff q n) ∧
      (∀ N : ℕ,
        ∑ i ∈ Finset.Icc 1 N, (derivCoeff q i / (i.factorial : K)) * (q' - q) ^ i =
          - ∑ i ∈ Finset.Icc 1 N, (1 - q' * q⁻¹) ^ i / (i : K)) := by
  sorry

end OMA.S_mo_44152
