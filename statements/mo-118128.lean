import Mathlib

/-!
# Quasiperiodic patterns in regular continued fractions

Source: https://mathoverflow.net/questions/118128/quasi-periodic-continued-fractions-and-powers-of-e-tanh-tan

A quasiperiod is an eventual block whose entries are affine functions of the
block number. Zero slopes give the constant entries. A maximal constant
block may wrap around a quasiperiod boundary. The height for a rational
multiple of e is read as the largest constant entry in a shortest period.
We state the continued-fraction claims. The proposed connection with
Fermat's theorem is a separate question in the post.
-/

namespace OMA.S_mo_118128

def Expands (x : ℝ) (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ) : Prop :=
  0 < p ∧ ∃ offset : ℕ, ∀ (block : ℕ) (i : Fin p),
    (GenContFract.IntFractPair.stream x (offset + block * p + i.val)).map
      (fun pair => pair.b) = some (base i + (block : ℤ) * (step i : ℤ))

def HasPeriod (x : ℝ) (p : ℕ) : Prop :=
  ∃ base step, Expands x p base step

def ConstantBlocksHaveParity {p : ℕ} (step : Fin p → ℕ) (parity : ℕ) : Prop :=
  ∀ (i : Fin p) (len : ℕ), 0 < len → 0 < step i →
    (∀ j : Fin p, (∃ t : ℕ, 1 ≤ t ∧ t ≤ len ∧ j.val = (i.val + t) % p) → step j = 0) →
    (∀ j : Fin p, j.val = (i.val + len + 1) % p → 0 < step j) →
    len % 2 = parity

def SquareShiftRatios {p : ℕ} (step : Fin p → ℕ) : Prop :=
  ∀ i j, 0 < step i → 0 < step j →
    ∃ r : ℚ, (step i : ℚ) = r ^ 2 * (step j : ℚ)

noncomputable def mobiusTransform (a b c d : ℤ) (x : ℝ) : ℝ :=
  ((a : ℝ) * x + b) / ((c : ℝ) * x + d)

def ExponentialTransforms : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ a b c d : ℤ, a * d ≠ b * c →
    ∃ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ), Expands (mobiusTransform a b c d (Real.exp (2 / n))) p base step ∧
      (∃ i, 0 < step i) ∧ ConstantBlocksHaveParity step 0 ∧ SquareShiftRatios step

def TangentTransforms : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ a b c d : ℤ, a * d ≠ b * c →
    ∃ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ), Expands (mobiusTransform a b c d (Real.tan (1 / n))) p base step ∧
      (∃ i, 0 < step i) ∧ ConstantBlocksHaveParity step 1

def RationalExponents : Prop :=
  ∀ r : ℚ, r ≠ 0 →
    ((∃ p, HasPeriod (Real.exp (r : ℝ)) p) ↔ ∃ k : ℤ, 2 / r = (k : ℚ))

def RationalMultiples : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
    let x := ((u : ℝ) / v) * Real.exp 1
    ∃ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ), Expands x p base step ∧
      (∀ q, HasPeriod x q → p ≤ q) ∧ (Even p ↔ Odd (u + v)) ∧
      IsGreatest {z : ℤ | ∃ i, step i = 0 ∧ z = base i} (2 * (u : ℤ) * v - 1)

theorem main : ExponentialTransforms ∧ TangentTransforms ∧
    RationalExponents ∧ RationalMultiples := by
  sorry

end OMA.S_mo_118128
