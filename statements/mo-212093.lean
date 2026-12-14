import Mathlib

/-!
# Hardy–Littlewood prime-pair mean values and the generalized Riemann hypothesis

Source: https://mathoverflow.net/questions/212093
Credit: MathOverflow user John Washburn

The question asks whether the two von Mangoldt mean-value asymptotics corresponding to
Hardy–Littlewood's Conjectures B and D imply the generalized Riemann hypothesis for Dirichlet
`L`-functions. The statement below is exactly that implication.

## Conventions

* The twin-prime constant is the infinite product over odd primes
  `C₂ = ∏_{p > 2} (1 - (p - 1)⁻²)`.
* The finite singular-series factor is the product of `(p - 1)/(p - 2)` over the odd prime
  divisors of the specified natural number. This avoids the meaningless `p = 2` factor in the
  informal displayed products.
* In the linear family `a m' - b m = k`, the divisibility selector in the question's exponential
  sum is written directly as `if a ∣ b * n + k then … else 0`.
* The mean-value asymptotics are universally quantified over positive `h` and over the triples
  `(a,b,k)` satisfying the hypotheses stated for Conjecture D.
* The generalized Riemann hypothesis is formulated for all Dirichlet characters of positive
  modulus: every zero in the open critical strip has real part `1/2`.
-/

namespace OMA.S_mo_212093

/-- The twin-prime constant, as an infinite product over odd primes. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : Nat.Primes // 2 < (p : ℕ)},
    (1 - 1 / ((((p.1 : ℕ) : ℝ) - 1) ^ 2))

/-- The finite product of `(p - 1)/(p - 2)` over odd prime divisors of `m`. -/
noncomputable def singularSeriesFactor (m : ℕ) : ℝ :=
  ∏ p ∈ (m.primeFactors.erase 2), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- The normalized von Mangoldt mean detecting the pair `(n, n + 2h)`. -/
noncomputable def primePairMean (h N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + 2 * h)

/-- The Hardy–Littlewood mean-value asymptotic behind the prime-pair Conjecture B. -/
def PrimePairMeanValueConjecture : Prop :=
  ∀ h : ℕ, 0 < h →
    Filter.Tendsto (primePairMean h) Filter.atTop
      (nhds (2 * twinPrimeConstant * singularSeriesFactor (2 * h)))

/-- Exactly one of `a`, `b`, and `k` is even. -/
def ExactlyOneEven (a b k : ℕ) : Prop :=
  (Even a ∧ Odd b ∧ Odd k) ∨ (Odd a ∧ Even b ∧ Odd k) ∨ (Odd a ∧ Odd b ∧ Even k)

/-- The coprimality, positivity, and parity hypotheses of Hardy–Littlewood's Conjecture D. -/
def LinearFamilyConditions (a b k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < k ∧ Nat.Coprime a b ∧ Nat.Coprime k a ∧ Nat.Coprime k b ∧
    ExactlyOneEven a b k

/-- The normalized von Mangoldt mean detecting pairs `(n, (b n + k)/a)`, equivalently solutions
of `a m' - b n = k` when the divisibility condition holds. -/
noncomputable def linearPairMean (a b k N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n *
      (if a ∣ b * n + k then ArithmeticFunction.vonMangoldt ((b * n + k) / a) else 0)

/-- The Hardy–Littlewood mean-value asymptotic behind Conjecture D. -/
def LinearPairMeanValueConjecture : Prop :=
  ∀ a b k : ℕ, LinearFamilyConditions a b k →
    Filter.Tendsto (linearPairMean a b k) Filter.atTop
      (nhds ((2 * twinPrimeConstant / (a : ℝ)) * singularSeriesFactor (k * a * b)))

/-- The two mean-value hypotheses explicitly isolated in the question. -/
def HardyLittlewoodMeanValueHypotheses : Prop :=
  PrimePairMeanValueConjecture ∧ LinearPairMeanValueConjecture

/-- The generalized Riemann hypothesis for Dirichlet `L`-functions. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N], ∀ χ : DirichletCharacter ℂ N, ∀ s : ℂ,
    χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Do the two Hardy–Littlewood mean-value asymptotics imply the generalized Riemann
hypothesis? -/
theorem main : HardyLittlewoodMeanValueHypotheses → GeneralizedRiemannHypothesis := by
  sorry

end OMA.S_mo_212093
