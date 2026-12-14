import Mathlib

/-!
# On the divisor function in a summation

Source: https://mathoverflow.net/questions/281065/on-the-divisor-function-in-a-summation
Credit: @markbentzjr

The question asks for the limit inferior and limit superior, as `x → ∞`, of
```
∑'_{d ≤ x, P(d) ≤ √x} μ(d) τ(d) ⌊x / d⌋,
```
where `P(d)` is the largest prime factor of `d` and `τ(d)` is the number of positive divisors
of `d`.

Conventions:
- Since the sum is finite for every real `x`, it is encoded as a `Finset` sum over positive
  natural numbers `d ≤ x`, implemented as `1 ≤ d ≤ ⌊x⌋₊`. For negative `x` this interval is
  empty, which is irrelevant to the asymptotic question.
- `largestPrimeFactor 1` is defined to be `0`. This is the natural totalization for the empty
  set of prime factors and includes `d = 1`, consistently with the vacuous reading of
  "all prime factors of `d` are at most `√x`". The same totalization also gives value `0` at
  `n = 0`, which never occurs in the summation range.
- `τ(d)` is encoded as `d.divisors.card`.
- Real-valued `liminf` and `limsup` in Mathlib are conditionally complete lattice operations
  with uninteresting values for unbounded sequences. To avoid that issue, the sequence is
  coerced to `EReal`, where extended limit inferior and superior always have their standard
  values. The theorem asserts that these two extended quantities coincide; this is the sharp
  yes/no form of the requested computation.
-/

namespace OMA.S_mo_281065

/-- The largest prime factor of `n`, totalized as `0` when `n` has no prime factors. -/
noncomputable def largestPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

/-- The finite smooth-restricted divisor sum appearing in the MathOverflow question. -/
noncomputable def smoothRestrictedDivisorSum (x : ℝ) : ℝ :=
  ∑ d ∈ ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun d => (largestPrimeFactor d : ℝ) ≤ Real.sqrt x)),
    (ArithmeticFunction.moebius d : ℝ) * (d.divisors.card : ℝ) *
      (⌊x / (d : ℝ)⌋₊ : ℝ)

/-- The limit inferior and limit superior of the sum coincide in the extended reals. -/
noncomputable def LiminfEqualsLimsup : Prop :=
  Filter.liminf (fun x : ℝ => (smoothRestrictedDivisorSum x : EReal)) Filter.atTop =
    Filter.limsup (fun x : ℝ => (smoothRestrictedDivisorSum x : EReal)) Filter.atTop

/-- Positive form of the question: the requested limit inferior and limit superior agree. -/
theorem main : LiminfEqualsLimsup := by
  sorry

end OMA.S_mo_281065
