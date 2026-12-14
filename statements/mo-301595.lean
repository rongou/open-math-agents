import Mathlib

/-!
# Number of prime differences

Source: https://mathoverflow.net/questions/301595
Credit: @Eloitor

The question asks for an improvement on Chen's coefficient 7.8342.
D. R. Johnston and T. Trudgian, *An update on the Linnik–Goldbach problem*,
https://arxiv.org/pdf/2605.17825v2, equations (4), (6) and Proposition 2,
give 6.7814 plus an arbitrarily small error, uniformly for positive shifts below N.
Their count bounds the count with the additional lower cutoff εN on both primes.
Swapping the primes handles negative shifts. As usual the diagonal n = 0 is
excluded, since it counts every prime in the interval.
-/

namespace OMA.S_mo_301595

open Filter

/-- Primes in the half-open interval (εN, N]. -/
noncomputable def intervalPrimes (ε : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun p => p.Prime ∧ ε * N < (p : ℝ)

/-- Number of ordered pairs in the interval with signed difference n. -/
noncomputable def G (ε : ℝ) (N : ℕ) (n : ℤ) : ℕ :=
  let P := intervalPrimes ε N
  ((P.product P).filter fun pq => (pq.1 : ℤ) - pq.2 = n).card

/-- The twin prime constant, with the factor at 2 omitted. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

/-- Each odd prime dividing n contributes once, regardless of multiplicity. -/
noncomputable def correction (n : ℤ) : ℝ :=
  ∏ p ∈ n.natAbs.primeFactors.filter (fun p => 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, n ≠ 0 →
        (G ε N n : ℝ) ≤ (6.7814 + δ) * twinPrimeConstant * correction n *
          (N : ℝ) / (Real.log N) ^ 2 := by
  sorry

end OMA.S_mo_301595

