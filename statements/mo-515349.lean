import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A prime-supported discrete mean-square estimate at zeta zeros

[MathOverflow question 515349](https://mathoverflow.net/questions/515349) by Luigi A.
Credit @deepqntm.

This states estimate (1) under the Riemann hypothesis. The same error constant
and lower bound on $T$ must work simultaneously for all subsets of the primes
up to $T$. The zero count and the discrete mean square both count zeros with
multiplicity, as in the Landau–Gonek formula used in the question.
-/

namespace OMA.S_mo_515349

open scoped BigOperators

/-- Critical-line zeros with imaginary part in $(0,T]$. -/
def criticalZeros (T : ℝ) : Set ℂ :=
  {ρ | ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}

/-- The order of vanishing of the zeta function at a zero. -/
noncomputable def multiplicity (ρ : ℂ) : ℝ :=
  (analyticOrderAt riemannZeta ρ).toNat

/-- The Dirichlet polynomial with logarithmic coefficients on the selected primes. -/
noncomputable def primePolynomial (A : Finset ℕ) (s : ℂ) : ℂ :=
  -(∑ p ∈ A, (Real.log (p : ℝ) : ℂ) / (p : ℂ) ^ s)

/-- The diagonal contribution per zero. -/
noncomputable def diagonal (A : Finset ℕ) : ℝ :=
  ∑ p ∈ A, Real.log (p : ℝ) ^ 2 / (p : ℝ)

/-- The mean square differs from its diagonal term by the stated uniform bound. -/
theorem main :
    RiemannHypothesis →
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp 1 < T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∃ h : (criticalZeros T).Finite,
          ∀ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) ≤ T) →
            |(∑ ρ ∈ h.toFinset, multiplicity ρ * ‖primePolynomial A ρ‖ ^ 2) -
              (∑ ρ ∈ h.toFinset, multiplicity ρ) * diagonal A| ≤
              C * (T * Real.log T ^ 2 * Real.log (Real.log T)) := by
  sorry

end OMA.S_mo_515349
