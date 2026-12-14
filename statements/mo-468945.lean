import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Product of 3D trigonometric polynomials and its l = 0 Fourier slice

Source: https://mathoverflow.net/questions/468945 (question body).

Given two trigonometric polynomials
`a(t₁, t₂, t₃) = ∑_{j,k,l=-n}^n a_{j,k,l} e^{i j t₁} e^{i k t₂} e^{i l t₃}` and
`b(t₁, t₃) = ∑_{j,l=-n}^n b_{j,l} e^{i j t₁} e^{i l t₃}`,
the question states that their product is a trigonometric polynomial with frequency ranges
`j ∈ [-2n, 2n]`, `k ∈ [-n, n]`, `l ∈ [-2n, 2n]`, and asks about computing its `l = 0` slice
coefficients `c_{J,k,0}`.
We formalize the product expansion with explicit convolution coefficients `coeffC` and the
explicit formula for the `l = 0` slice `coeffC a b n J k 0`.

Credit: @yhay81

Not stated: the main question asking for an algorithm faster than 3D FFT (`O(n³ log n)`) to
compute the `l = 0` coefficients `c_{J,k,0}` and the corresponding 2D subseries.
-/

namespace OMA.S_mo_468945

/-- Symmetric integer interval `[-n, n]`. -/
noncomputable def symIcc (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- First 3D trigonometric polynomial `a(t₁, t₂, t₃)`. -/
noncomputable def polyA (a : ℤ → ℤ → ℤ → ℂ) (n : ℕ) (t₁ t₂ t₃ : ℝ) : ℂ :=
  ∑ j ∈ symIcc n, ∑ k ∈ symIcc n, ∑ l ∈ symIcc n,
    a j k l * (Complex.exp (Complex.I * j * t₁) * Complex.exp (Complex.I * k * t₂) *
      Complex.exp (Complex.I * l * t₃))

/-- Second trigonometric polynomial `b(t₁, 0, t₃)`. -/
noncomputable def polyB (b : ℤ → ℤ → ℂ) (n : ℕ) (t₁ t₃ : ℝ) : ℂ :=
  ∑ j ∈ symIcc n, ∑ l ∈ symIcc n,
    b j l * (Complex.exp (Complex.I * j * t₁) * Complex.exp (Complex.I * l * t₃))

/-- Convolution Fourier coefficient `c_{J,k,L}` of `a * b`. -/
noncomputable def coeffC (a : ℤ → ℤ → ℤ → ℂ) (b : ℤ → ℤ → ℂ) (n : ℕ) (J k L : ℤ) : ℂ :=
  ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n, ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
    if j₁ + j₂ = J ∧ l₁ + l₂ = L then a j₁ k l₁ * b j₂ l₂ else 0

/-- The product `a * b` equals the Fourier series with coefficients `coeffC` over
`J ∈ [-2n, 2n]`, `k ∈ [-n, n]`, `L ∈ [-2n, 2n]`, and the `L = 0` slice satisfies the explicit
two-variable convolution formula. -/
theorem main :
    ∀ (a : ℤ → ℤ → ℤ → ℂ) (b : ℤ → ℤ → ℂ) (n : ℕ),
      (∀ t₁ t₂ t₃ : ℝ,
        polyA a n t₁ t₂ t₃ * polyB b n t₁ t₃ =
        ∑ J ∈ symIcc (2 * n), ∑ k ∈ symIcc n, ∑ L ∈ symIcc (2 * n),
          coeffC a b n J k L *
            (Complex.exp (Complex.I * J * t₁) * Complex.exp (Complex.I * k * t₂) *
              Complex.exp (Complex.I * L * t₃))) ∧
      (∀ J k : ℤ,
        coeffC a b n J k 0 =
        ∑ j₁ ∈ symIcc n, ∑ l₁ ∈ symIcc n,
          if J - j₁ ∈ symIcc n then a j₁ k l₁ * b (J - j₁) (-l₁) else 0) := by
  sorry

end OMA.S_mo_468945
