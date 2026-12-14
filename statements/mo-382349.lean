import Mathlib

namespace OMA.S_mo_382349

noncomputable def fourierExp (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

noncomputable def theta (z : ℂ) : ℂ :=
  ∑' m : ℤ, fourierExp ((m : ℂ) ^ 2 * z)

noncomputable def slAction (a b c d : ℤ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

def isHalfIntegralCuspForm (k : ℕ) (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z) ∧
  (∀ a b c d : ℤ, a * d - b * c = 1 → 4 ∣ c →
    ∀ z : ℂ, 0 < z.im →
      f (slAction a b c d z) * theta z ^ (2 * k + 1) =
        f z * theta (slAction a b c d z) ^ (2 * k + 1)) ∧
  (∀ a b c d : ℤ, a * d - b * c = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, 0 < Y ∧
      ∀ z : ℂ, Y < z.im →
        ‖f (slAction a b c d z)‖ /
          Real.rpow ‖(c : ℂ) * z + (d : ℂ)‖ ((k : ℝ) + 1 / 2) < ε)

noncomputable def heckeCoeff (k p : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (p ^ 2 * n) +
    (jacobiSym ((-1 : ℤ) ^ k * (n : ℤ)) p : ℂ) *
      (p : ℂ) ^ ((k : ℤ) - 1) * a n +
    (p : ℂ) ^ (2 * (k : ℤ) - 1) *
      (if p ^ 2 ∣ n then a (n / p ^ 2) else 0)

noncomputable def divisorSum (ν : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, Complex.cpow (d : ℂ) ν

/--
MathOverflow question by davidlowryduda
https://mathoverflow.net/questions/382349

For the Fourier coefficients of a half-integral weight cuspidal Hecke
eigenform on Γ₀(4), series (1) has meromorphic continuation to the entire
complex plane for every complex divisor exponent ν.

The description of f as a half-integral weight cuspidal Hecke eigenform on
Γ₀(4) uses weight k + 1/2 for k a nonnegative integer, the standard theta
multiplier with trivial character, vanishing at every cusp, and a nonzero
simultaneous eigenvector for T(p²) at all odd primes. The theta transformation
law is written with the denominator cleared. The cusp condition takes the
absolute value of the weight slash transform for determinant-one integer
matrices, whose images of infinity cover the cusps. The theta multiplier
and odd-prime Hecke convention are also described in Section 4 of
https://pmc.ncbi.nlm.nih.gov/articles/PMC12917030/.

The expansion of f starting at n ≥ 1 uses n + 1 as the positive index and
e(z) = exp(2πiz). The same indexing gives the unnormalized coefficients in
series (1). The divisor sum uses positive divisors, and complex powers of
positive integers in the divisor sum and series (1) use the real logarithm.
The question writes ν without a range restriction, so ν ranges over ℂ.
The request for meromorphic continuation to ℂ means agreement with the
convergent series on a right half-plane and meromorphicity on ℂ.

Numerical controls compared divisor sums at n = 1, 6, and 12 for ν = 0, 1, 2
with their explicit values. The theta series at z = i satisfied the
transformation for the matrix with rows (1, 0) and (4, 1) to within 10⁻¹².
The weight-1/2 theta coefficients at n = 1, 2, 4, 9, 25, 36, and 50 were
checked against the Hecke eigenvalue 1 + 1/p for p = 3 and 5.

Not stated here: the integral-weight identity is background for series (1).
-/
theorem main :
    ∀ (k : ℕ) (f : ℂ → ℂ) (a : ℕ → ℂ) (ν : ℂ),
      isHalfIntegralCuspForm k f →
      (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) →
      (∀ z : ℂ, 0 < z.im →
        HasSum (fun n : ℕ => a (n + 1) * fourierExp (((n + 1 : ℕ) : ℂ) * z)) (f z)) →
      (∀ p : ℕ, Nat.Prime p → p ≠ 2 →
        ∃ eigenvalue : ℂ, ∀ n : ℕ, 0 < n → heckeCoeff k p a n = eigenvalue * a n) →
      ∃ (R : ℝ) (F : ℂ → ℂ), Meromorphic F ∧
        ∀ s : ℂ, R < s.re →
          HasSum (fun n : ℕ =>
            a (n + 1) * divisorSum ν (n + 1) / Complex.cpow ((n + 1 : ℕ) : ℂ) s) (F s) := by
  sorry

end OMA.S_mo_382349
