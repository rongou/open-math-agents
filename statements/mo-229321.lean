import Mathlib

/-!
# Frobenius angles of a CM elliptic curve are not roots of unity and take infinitely many values
Source: https://mathoverflow.net/questions/229321

The asker wonders whether, for a CM elliptic curve, the Frobenius eigenvalues are "essentially
roots of unity" (times `sqrt p`), i.e. whether the Frobenius angles take only finitely many values.
We answer this in the negative for the CM curve `E : y^2 = x^3 - x` (CM by `Z[i]`).
For a prime `p`, `a p = p + 1 - #E(F_p)` is the Frobenius trace (the affine point count is
`Nat.card` of the solution set in `F_p^2`; the point at infinity accounts for the `+ 1`), and the
Frobenius eigenvalues are the complex roots `z` of `T^2 - a_p T + p`.
Claim: for every prime `p ≡ 1 (mod 4)` (the split primes of `Z[i]`), no normalized eigenvalue
`z / sqrt p` is a root of unity, and the set of all normalized eigenvalues is infinite.
-/

namespace OMA.S_mo_229321

/-- Frobenius trace of `y^2 = x^3 - x` over `F_p`: `p + 1 - #E(F_p)`, where `#E(F_p)` is the affine
point count plus the point at infinity. -/
noncomputable def a (p : ℕ) : ℤ :=
  (p : ℤ) - Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1}

theorem main :
    (∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 0 < n → ∀ z : ℂ,
        z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0 → (z / (Real.sqrt p : ℂ)) ^ n ≠ 1) ∧
    Set.Infinite {w : ℂ | ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ∃ z : ℂ,
        z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0 ∧ w = z / (Real.sqrt p : ℂ)} := by
  sorry

end OMA.S_mo_229321
