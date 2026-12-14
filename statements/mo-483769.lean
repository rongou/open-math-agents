import Mathlib

/-!
# About ratio Ω(n)/ω(n)

Source: https://mathoverflow.net/questions/483769
Credit: @bufoproover

For fixed real ε > 0, what is the asymptotic estimate for the number of
positive integers n ≤ x with Ω(n)/ω(n) > 1 + ε, where n = s · q, s is
the powerful part of n, q is its squarefree part, and s > q > 1?

The parts s and q are coprime positive integers. Every prime dividing s
occurs in s with exponent at least two, and every prime dividing q occurs
in q with exponent one. Each qualifying n is counted once. Ω counts
prime factors with multiplicity, ω counts distinct prime factors, and
their ratio is taken in ℝ.

The estimate is stated on the logarithmic scale: if Aε(x) is the count,
then log Aε(x) / log x tends to 3/4 as the real cutoff x tends to +∞.
Here log is the natural logarithm. This gives the order x^(3/4 + o(1)),
not an asymptotic equivalent.
-/

namespace OMA.S_mo_483769

noncomputable def count (ε x : ℝ) : ℕ :=
  Set.ncard {n : ℕ |
    0 < n ∧ (n : ℝ) ≤ x ∧
    1 + ε < (ArithmeticFunction.cardFactors n : ℝ) /
      (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
    (∃ s q : ℕ, n = s * q ∧ Nat.Coprime s q ∧
      (∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) ∧
      Squarefree q ∧ q < s ∧ 1 < q)}

theorem main : ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun x : ℝ => Real.log (count ε x : ℝ) / Real.log x)
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
  sorry

end OMA.S_mo_483769
