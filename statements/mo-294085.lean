import Mathlib

/-!
# Numbers built from the first `k` primes: growth for fixed `k` and for fixed `n`

Source: https://mathoverflow.net/questions/294085, question body: "Let `S(k, n)` be the set of
numbers not exceeding `n` whose prime factors are among the first `k` primes. ... obviously as
`k` stays fixed and `n` goes to infinity, this quantity behaves as `log(n)^k`, and as `n` stays
fixed and `k` goes to infinity, it behaves like `n`."

We state these two side claims of the body. `S(k, n)` is the set of `m` with `1 ≤ m ≤ n` all of
whose prime factors are among `p_0 < p_1 < ... < p_{k-1}`, the first `k` primes
(`Nat.nth Nat.Prime i`). "Behaves as `log(n)^k`" is read as `#S(k, n) = Θ((log n)^k)`: for every
fixed `k ≥ 1` there are constants `0 < c ≤ C` with `c (log n)^k ≤ #S(k, n) ≤ C (log n)^k` for all
large `n` (natural logarithm). "Behaves like `n`" is stated in the strong form: for fixed `n`,
`#S(k, n) = n` for all large `k`.

Credit: @yhay81

Not covered: the question's main request (where the phase transitions between the two regimes
are, e.g. which `k = k(n)` gives `#S(k, n) ≈ n^α`), and the sharp constant
`1 / (k! ∏ log p_i)` of the fixed-`k` asymptotic. The case `k = 0` (`S(0, n) = {1}`) is left out.
-/

namespace OMA.S_mo_294085

open Filter

/-- The first `k` primes. -/
noncomputable def firstPrimes (k : ℕ) : Finset ℕ := (Finset.range k).image (Nat.nth Nat.Prime)

/-- `S(k, n)`: the numbers `1 ≤ m ≤ n` whose prime factors are among the first `k` primes. -/
noncomputable def S (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ firstPrimes k)

theorem main :
    (∀ k : ℕ, 1 ≤ k → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.log n ^ k ≤ (S k n).card ∧ ((S k n).card : ℝ) ≤ C * Real.log n ^ k) ∧
    (∀ n : ℕ, ∀ᶠ k : ℕ in atTop, (S k n).card = n) := by
  sorry

end OMA.S_mo_294085
