import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exponential Sums Weighted by the von Mangoldt Function

MathOverflow 231371 asks whether the shifted von Mangoldt exponential sum
`T_w(X, α) = ∑_{1 ≤ n ≤ X} Λ(n) Λ(n + w) e(n α)` can be bounded in the same
way as the classical sum `S(X, α) = ∑_{1 ≤ n ≤ X} Λ(n) e(n α)` via Vaughan's
identity when `|α - a/q| < 1/q²`.

We formalize the four core structural results connecting `S(X, α)` and `T_w(X, α)`:
1. **Vaughan's Identity**: for any arithmetic functions `Λ, μ, L : ℕ → ℂ`
   satisfying the Möbius inversion `∑_{d ∣ m} μ(d) = [m = 1]` and Mangoldt
   identity `∑_{d ∣ n} Λ(d) = L(n)`, and any cutoffs `U, V ≥ 1` and `n > V`,
   `Λ(n)` decomposes into Type I and Type II bilinear sums.
2. **Circle-Method / Fourier Convolution Identity**: for any weight `Λ : ℕ → ℝ`,
   any `X, w : ℕ`, and any `α : ℝ`,
   `T_w(X, α) = ∫₀¹ S(X, α + β) * conj(S(X + w, β)) * e(w β) dβ`,
   exhibiting why `T_w(X, 0)` is the Hardy–Littlewood shifted correlation
   `∑_{1 ≤ n ≤ X} Λ(n) Λ(n + w)`.
3. **Exact Geometric-Sum Bound (Davenport's linear exponential sum estimate)**:
   for every `α ∈ ℝ` with `Real.sin (π * α) ≠ 0` and every `N : ℕ`,
   `‖∑_{n=1}^N e(n α)‖ ≤ min N (1 / |Real.sin (π * α)|)`.
4. **Cauchy–Schwarz & Exact `L²` Parseval Identity for `T_w`**:
   `‖T_w(X, α)‖ ≤ √(∑_{n=1}^X Λ(n)²) * √(∑_{n=1}^X Λ(n + w)²)` and
   `∫₀¹ ‖T_w(X, α)‖² dα = ∑_{n=1}^X (Λ(n) * Λ(n + w))²`.
-/

namespace OMA.S_mo_231371

/-- Complex additive character `e(t) = exp(2 π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

/-- Linear exponential sum `S(Λ, X, α) = ∑_{n=1}^X Λ(n) e(n α)`. -/
noncomputable def expSumS (Λ : ℕ → ℝ) (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * eChar ((n : ℝ) * α)

/-- Shifted bilinear exponential sum `T_w(Λ, X, α) = ∑_{n=1}^X Λ(n) Λ(n + w) e(n α)`. -/
noncomputable def expSumT (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, ((Λ n * Λ (n + w) : ℝ) : ℂ) * eChar ((n : ℝ) * α)

/-- Main theorem for MO 231371: Vaughan's Type I / Type II decomposition,
Fourier convolution identity linking `T_w` to `S`, Davenport's geometric-sum
bound, and Cauchy–Schwarz / Parseval `L²` identities for `T_w`. -/
theorem main :
    -- Part 1: Vaughan's identity (Type I + Type II decomposition)
    (∀ (Λ μ L : ℕ → ℂ) (U V n : ℕ),
        (∀ m, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, if d ∣ m then μ d else 0) =
          if m = 1 then 1 else 0) →
        (∀ m, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, if d ∣ m then Λ d else 0) = L m) →
        1 ≤ U → 1 ≤ V → V < n →
        Λ n =
          (∑ d ∈ Finset.Icc 1 U, if d ∣ n then μ d * L (n / d) else 0) -
          (∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 V,
            if d * l ∣ n then μ d * Λ l else 0) +
          (∑ d ∈ Finset.Icc (U + 1) n, ∑ l ∈ Finset.Icc (V + 1) n,
            if d * l ∣ n then μ d * Λ l else 0)) ∧
    -- Part 2: Exact circle-method / Fourier convolution identity linking T_w to S
    (∀ (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ),
        expSumT Λ w X α =
          ∫ β in (0 : ℝ)..1,
            expSumS Λ X (α + β) * starRingEnd ℂ (expSumS Λ (X + w) β) *
              eChar ((w : ℝ) * β)) ∧
    -- Part 3: Davenport's geometric exponential sum bound
    (∀ (N : ℕ) (α : ℝ), Real.sin (Real.pi * α) ≠ 0 →
        ‖∑ n ∈ Finset.Icc 1 N, eChar ((n : ℝ) * α)‖ ≤
          min (N : ℝ) (1 / |Real.sin (Real.pi * α)|)) ∧
    -- Part 4: Cauchy–Schwarz pointwise bound and exact L² Parseval identity for T_w
    (∀ (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ),
        ‖expSumT Λ w X α‖ ^ 2 ≤
          (∑ n ∈ Finset.Icc 1 X, Λ n ^ 2) * (∑ n ∈ Finset.Icc 1 X, Λ (n + w) ^ 2) ∧
        (∫ β in (0 : ℝ)..1, ‖expSumT Λ w X β‖ ^ 2) =
          ∑ n ∈ Finset.Icc 1 X, (Λ n * Λ (n + w)) ^ 2) := by
  sorry

end OMA.S_mo_231371
