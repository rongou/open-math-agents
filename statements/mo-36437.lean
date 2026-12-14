import Mathlib

namespace OMA.S_mo_36437

/-- Profile radius `y = sqrt(x^3 - 3 N^2 x^2 + 3 N^4 x)` of the surface of revolution
constructed in the MathOverflow answer to `mo-36437`. -/
noncomputable def profile (N x : ℝ) : ℝ :=
  Real.sqrt (x ^ 3 - 3 * N ^ 2 * x ^ 2 + 3 * N ^ 4 * x)

/-- Derivative `y' = 3 (x - N^2)^2 / (2 y)` of the profile curve on `(0, N^2]`. -/
noncomputable def profileDeriv (N x : ℝ) : ℝ :=
  3 * (x - N ^ 2) ^ 2 / (2 * profile N x)

/-- For every `N > 2`, the surface of revolution `y^2 + z^2 = x^3 - 3 N^2 x^2 + 3 N^4 x`
restricted to `x ≤ N^2` has:
1. `profile N (N ^ 2) = N ^ 3`,
2. `HasDerivAt (profile N) (profileDeriv N x) x` for all `x ∈ (0, N^2]`, with
   `profileDeriv N (N ^ 2) = 0` (so the circle `x = N^2` of radius `N^3` is a closed geodesic),
3. For every `ε ∈ (0, N^2)`, the meridian arc length `2 ∫_ε^{N^2} sqrt(1 + (y')^2) dx`
   is strictly less than `π N^3` (half the circumference of the closed geodesic `x = N^2`). -/
theorem main :
    ∀ (N : ℝ), 2 < N →
      profile N (N ^ 2) = N ^ 3 ∧
      (∀ x : ℝ, 0 < x → x ≤ N ^ 2 → HasDerivAt (profile N) (profileDeriv N x) x) ∧
      profileDeriv N (N ^ 2) = 0 ∧
      (∀ ε : ℝ, 0 < ε → ε < N ^ 2 →
        2 * ∫ x in ε..(N ^ 2), Real.sqrt (1 + profileDeriv N x ^ 2) < Real.pi * N ^ 3) := by
  sorry

end OMA.S_mo_36437
