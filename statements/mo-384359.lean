import Mathlib.Data.Int.Basic

/-!
# Factorizing Classical Eisenstein and Theta Series (MathOverflow 384359)

In MathOverflow 384359, Henri Cohen presents surprising factorizations of classical modular forms,
including the level-4 theta-series identity: with the Jacobi theta series
`θ(τ) = ∑_{n ∈ ℤ} q^{n²}` (expanded in the half-power variable `s = q^{1/2}`, so `q = s²`),
define the twisted half-weight series
`G±(τ) = θ(2τ) ± (i / 2) * (θ(τ / 2) - θ((τ + 1) / 2))`.

We formalize these formal `s`-series over the Gaussian integers `ℤ[i]` and prove:
1. **Exact integrality of the half-difference**: `θ(τ / 2) - θ((τ + 1) / 2)` has all even
   coefficients, so `G₊` and `G₋` have exact Gaussian integer coefficients.
2. **Level-4 factorization**: `G₊ · G₋ = θ²` as formal power series in `s = q^{1/2}`
   (matching every Cauchy product coefficient for all `N : ℕ`).
3. **Complementary quadratic identities** explaining the parity-split mechanism on `ℤ²`:
   `G₊² + G₋² = 2 · θ(τ + 1/2)²` and `θ(τ / 2) · θ((τ + 1) / 2) = θ(τ + 1/2)²`.
4. **Non-triviality of the factorization**: `G₊ ≠ θ`, `G₋ ≠ θ`, and `G₊ ≠ G₋`.
-/

namespace OMA.S_mo_384359

/-- Elements of the Gaussian integers `ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

/-- Addition in `ℤ[i]`. -/
def GaussInt.add (z w : GaussInt) : GaussInt :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Multiplication in `ℤ[i]` with `i² = -1`. -/
def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Integer scalar multiplication on `ℤ[i]`. -/
def GaussInt.smul (c : Int) (z : GaussInt) : GaussInt :=
  ⟨c * z.re, c * z.im⟩

/-- Embedding of an integer into `ℤ[i]`. -/
def GaussInt.ofInt (n : Int) : GaussInt :=
  ⟨n, 0⟩

/-- Sum of `f 0, f 1, ..., f N` in `ℤ[i]`. -/
def sumGaussInt (N : Nat) (f : Nat → GaussInt) : GaussInt :=
  match N with
  | 0 => f 0
  | n + 1 => GaussInt.add (sumGaussInt n f) (f (n + 1))

/-- Cauchy product of two formal power series `f, g : ℕ → ℤ[i]` in `s = q^{1/2}`. -/
def cauchyMul (f g : Nat → GaussInt) (N : Nat) : GaussInt :=
  sumGaussInt N (fun k => GaussInt.mul (f k) (g (N - k)))

/-- The list of all integers in `[-k, k]`. -/
def intRange (k : Nat) : List Int :=
  (List.range (2 * k + 1)).map (fun (j : Nat) => (j : Int) - (k : Int))

/-- The `s^k`-coefficient of `θ(τ / 2) = ∑_{n ∈ ℤ} s^{n²}`. -/
def thetaHalfCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (n * n = (k : Int)))).length : Int)

/-- The `s^k`-coefficient of `θ((τ + 1) / 2) = ∑_{n ∈ ℤ} (-1)^{n²} s^{n²}`. -/
def thetaHalfShiftCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (n * n = (k : Int)))).map
    (fun n => if n % 2 = 0 then (1 : Int) else -1)).sum

/-- The `s^k`-coefficient of `θ(τ) = ∑_{n ∈ ℤ} q^{n²} = ∑_{n ∈ ℤ} s^{2 n²}`. -/
def thetaCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (2 * (n * n) = (k : Int)))).length : Int)

/-- The `s^k`-coefficient of `θ(τ + 1/2) = ∑_{n ∈ ℤ} (-1)^{n²} s^{2 n²}`. -/
def thetaShiftCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (2 * (n * n) = (k : Int)))).map
    (fun n => if n % 2 = 0 then (1 : Int) else -1)).sum

/-- The `s^k`-coefficient of `θ(2τ) = ∑_{n ∈ ℤ} q^{2 n²} = ∑_{n ∈ ℤ} s^{4 n²}`. -/
def thetaDoubleCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (4 * (n * n) = (k : Int)))).length : Int)

/-- Formal `s`-series of `θ(τ)`. -/
def thetaSeries (k : Nat) : GaussInt :=
  GaussInt.ofInt (thetaCoeff k)

/-- Formal `s`-series of `θ(τ + 1/2)`. -/
def thetaShiftSeries (k : Nat) : GaussInt :=
  GaussInt.ofInt (thetaShiftCoeff k)

/-- Formal `s`-series of `θ(τ / 2)`. -/
def thetaHalfSeries (k : Nat) : GaussInt :=
  GaussInt.ofInt (thetaHalfCoeff k)

/-- Formal `s`-series of `θ((τ + 1) / 2)`. -/
def thetaHalfShiftSeries (k : Nat) : GaussInt :=
  GaussInt.ofInt (thetaHalfShiftCoeff k)

/-- Cohen's twisted half-weight series `G₊(τ) = θ(2τ) + (i / 2) * (θ(τ / 2) - θ((τ + 1) / 2))`. -/
def GPlus (k : Nat) : GaussInt :=
  ⟨thetaDoubleCoeff k, (thetaHalfCoeff k - thetaHalfShiftCoeff k) / 2⟩

/-- Cohen's twisted half-weight series `G₋(τ) = θ(2τ) - (i / 2) * (θ(τ / 2) - θ((τ + 1) / 2))`. -/
def GMinus (k : Nat) : GaussInt :=
  ⟨thetaDoubleCoeff k, -((thetaHalfCoeff k - thetaHalfShiftCoeff k) / 2)⟩

theorem main :
    (∀ k : Nat, 2 * ((thetaHalfCoeff k - thetaHalfShiftCoeff k) / 2) =
      thetaHalfCoeff k - thetaHalfShiftCoeff k) ∧
    (∀ N : Nat, cauchyMul GPlus GMinus N = cauchyMul thetaSeries thetaSeries N) ∧
    (∀ N : Nat, GaussInt.add (cauchyMul GPlus GPlus N) (cauchyMul GMinus GMinus N) =
      GaussInt.smul 2 (cauchyMul thetaShiftSeries thetaShiftSeries N)) ∧
    (∀ N : Nat, cauchyMul thetaHalfSeries thetaHalfShiftSeries N =
      cauchyMul thetaShiftSeries thetaShiftSeries N) ∧
    (GPlus ≠ thetaSeries ∧ GMinus ≠ thetaSeries ∧ GPlus ≠ GMinus) := by
  sorry

end OMA.S_mo_384359
