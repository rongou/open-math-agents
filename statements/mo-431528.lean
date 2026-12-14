import Mathlib

/-!
# Fourier integrals for an off-circle pole

Source: https://mathoverflow.net/questions/431528

For `z = exp (t₀ * I)`, set `R = max 1 ‖z‖` and fold `z` into the disk by
reflection in the unit circle, writing `w` for the resulting point.
For every integer frequency `k` and positive odd exponent `m`, the integral
is a single Gauss hypergeometric value at `‖w‖² < 1`. The two powers of `w`
and its conjugate encode the signed frequency without choosing an angle.
In fact the same formula holds for every natural exponent `m`.

The kernel after rotation and rescaling is the classical Laplace-coefficient
kernel; see Jacques Laskar, Note on the generalized Hansen and Laplace
coefficients, Section 2, https://arxiv.org/abs/astro-ph/0410557.
-/

open Complex
open scoped ComplexConjugate

namespace OMA.S_mo_431528

/-- The point in the open disk obtained by keeping the inside point and
reflecting the outside point in the unit circle. -/
noncomputable def fold (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then z else (conj z)⁻¹

/-- The generalized binomial coefficient `(a)_n / n!`. -/
noncomputable def coeff (a : ℝ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval (a : ℂ) / (n.factorial : ℂ)

theorem main : ∀ (t₀ : ℂ) (k : ℤ) (m : ℕ), t₀.im ≠ 0 →
    let z := Complex.exp (t₀ * I)
    let w := fold z
    let a : ℝ := (m : ℝ) / 2
    let n := k.natAbs
    (∫ t : ℝ in 0..2 * Real.pi,
        Complex.exp ((k : ℂ) * (t : ℂ) * I) /
          ((‖Complex.exp ((t : ℂ) * I) - z‖ ^ m : ℝ) : ℂ)) =
      ((2 * Real.pi / (max 1 ‖z‖) ^ m : ℝ) : ℂ) *
        (w ^ k.toNat * conj w ^ (-k).toNat) * coeff a n *
        ordinaryHypergeometric (a : ℂ) ((a : ℂ) + (n : ℂ)) ((n : ℂ) + 1)
          ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_431528
