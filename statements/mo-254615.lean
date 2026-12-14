import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors

/-!
# Theta series of the hyperbolic plane lattice and divisor counts

Source: https://mathoverflow.net/questions/254615
Credit: @yhay81

The question considers theta series of indefinite even unimodular lattices,
starting with the hyperbolic plane `H = ℤ²` equipped with the quadratic form
`Q(x, y) = x y`. For every positive integer `n ≥ 1`, the representation count
`#{(x, y) ∈ ℕ × ℕ | x * y = n}` equals the divisor count `d(n) = #(Nat.divisors n)`,
and the full integer representation count `#{(x, y) ∈ ℤ × ℤ | x * y = n}` equals
`2 * d(n)` (splitting into the positive quadrant `x, y > 0` and negative quadrant `x, y < 0`).

We formalize both exact representation-count identities for all `n ≥ 1`.
-/

namespace OMA.S_mo_254615

theorem main :
    ∀ n : ℕ, 0 < n →
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 * p.2 = n).card =
        n.divisors.card ∧
      ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        fun p => p.1 * p.2 = (n : ℤ)).card = 2 * n.divisors.card := by
  sorry

end OMA.S_mo_254615
