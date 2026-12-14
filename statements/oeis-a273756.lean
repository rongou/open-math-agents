import Mathlib.Data.Nat.Prime.Defs

/-!
# A273756: arbitrarily long initial prime runs for quadratic polynomials

For each fixed odd coefficient 2n+1, the OEIS entry predicts that varying
the prime constant p yields initial runs of prime values of unbounded length.
The search bound in A273770 defines its tabulated local records. Here p ranges
over all primes, as in the conjecture motivating that bound.

Source: https://oeis.org/A273756 and https://oeis.org/A273770
Credit: @cphysics2001. Prior desk notes by Rhonsua and rongou discuss the
coefficient shift and the distinction from the conditional prime-tuples result.
-/

namespace OMA.S_oeis_a273756

theorem main : ∀ n L : ℕ, ∃ p : ℕ, p.Prime ∧
    ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime := by
  sorry

end OMA.S_oeis_a273756
