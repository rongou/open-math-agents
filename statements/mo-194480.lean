import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Basic

namespace OMA.S_mo_194480

open Finset

/-!
# Mellin Transform of the Plancherel Measure for SL(2, F) (MO 194480)

For `G = SL(2, F)` over a non-archimedean local field `F` with residue cardinality `q` and
parameter `r = q⁻¹`, the unramified (spherical) Plancherel measure on the unitary dual
`S¹ = {|z| = 1}` of the maximal torus `T(F) / T(O_F) ≃ ℤ` has Harish-Chandra / Macdonald density
`μ_q(z) = ((1 + r) / 2) * (1 - z)(1 - z⁻¹) / ((1 - r z)(1 - r z⁻¹))`.
Over any linearly ordered field `K` (such as `ℚ` or `ℝ`), we formalize the exact closed-form
Mellin transform `μ̂_r : ℤ → K` on `ℤ` and prove:
1. Exact Plancherel convolution / difference equation on `ℤ`:
   `(1 + r²) μ̂_r(n) - r (μ̂_r(n - 1) + μ̂_r(n + 1))` equals `1 + r` at `n = 0`, `-(1 + r)/2` at
   `|n| = 1`, and `0` for `|n| ≥ 2`.
2. Uniqueness for `|r| < 1` (over any Archimedean linearly ordered field `K`): `μ̂_r` is the
   unique sequence on `ℤ` vanishing at infinity that satisfies this Plancherel convolution
   equation.
3. Exact symmetric partial sums: `∑_{n = -N}^{N} μ̂_r(n) = r^N` for every `N : ℕ`, giving the
   vanishing of the Plancherel density at the trivial character `z = 1` as `N → ∞` when `|r| < 1`.
4. Full Plancherel inversion and `L²(μ_q)` orthogonality of all Macdonald spherical Laurent
   polynomials `Φ_m(z) = c(z) z^m + c(z⁻¹) z⁻ᵐ` (`m, n : ℕ`) under the Mellin pairing.
-/

/-- The Mellin transform `μ̂_r : ℤ → K` of the normalized spherical Plancherel measure of
`SL(2, F)` with parameter `r = q⁻¹`. -/
def plancherelMellin {K : Type*} [Field K] (r : K) (n : ℤ) : K :=
  if n = 0 then 1 else -(1 - r) / 2 * r ^ (n.natAbs - 1)

/-- Coefficients on `ℤ` of the `m`-th Macdonald spherical Laurent polynomial
`Φ_m(z) = c(z) z^m + c(z⁻¹) z⁻ᵐ` for `SL(2, F)`. -/
def macdonaldCoeff {K : Type*} [Field K] (r : K) (m : ℕ) (k : ℤ) : K :=
  if m = 0 then
    if k = 0 then 1 + r else 0
  else if k.natAbs = m then 1
  else if k.natAbs < m then 1 - r
  else 0

/-- Convolution product of Laurent polynomials on `ℤ` where the first factor is supported on
`[-N, N]`. -/
def laurentMul {K : Type*} [Field K] (P Q : ℤ → K) (N : ℕ) (k : ℤ) : K :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P j * Q (k - j)

/-- Plancherel pairing `∫ P(z) dμ_r(z)` of a Laurent polynomial supported on `[-N, N]` via the
Mellin transform `plancherelMellin r`. -/
def plancherelPair {K : Type*} [Field K] (r : K) (N : ℕ) (P : ℤ → K) : K :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P k * plancherelMellin r k

theorem main :
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (n : ℤ),
      (1 + r ^ 2) * plancherelMellin r n -
        r * (plancherelMellin r (n - 1) + plancherelMellin r (n + 1)) =
      if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
        (r : K), |r| < 1 →
      ∀ (M : ℤ → K),
        (∀ n : ℤ,
          (1 + r ^ 2) * M n - r * (M (n - 1) + M (n + 1)) =
          if n = 0 then 1 + r else if n.natAbs = 1 then -(1 + r) / 2 else 0) →
        (∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |M n| < ε) →
        ∀ n : ℤ, M n = plancherelMellin r n) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (N : ℕ),
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), plancherelMellin r n = r ^ N) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (m n : ℕ),
      plancherelPair r m (macdonaldCoeff r m) = (if m = 0 then 1 + r else 0) ∧
      plancherelPair r (m + n) (laurentMul (macdonaldCoeff r m) (macdonaldCoeff r n) m) =
        if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0) := by
  sorry

end OMA.S_mo_194480
