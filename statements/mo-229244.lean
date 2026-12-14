import Mathlib

/-!
# A universal lower bound for the Dirichlet spectrum of domains in hyperbolic space
Source: https://mathoverflow.net/questions/229244

The asker studies the Laplace-Beltrami operator `-Δ` with zero (Dirichlet) boundary conditions on a
domain `B` of the hyperbolic space `H^n` and asks, among other things, whether there are universal
bounds from below on its spectrum.

We use the upper half-space model of `H^{m+1}` (`m = n - 1 ≥ 1`): points `(x, y)` with `x ∈ ℝ^m`,
`y > 0`, metric `g = (|dx|² + dy²) / y²`.  Then `dvol_g = y^{-(m+1)} dx dy` and
`|∇_g u|²_g = y² |∇u|²` (Euclidean gradient), so

* the hyperbolic Dirichlet energy of `u` is `∫ y^{1-m} (|∇_x u|² + (∂_y u)²) dx dy`,
* the hyperbolic `L²` mass of `u` is `∫ y^{-(m+1)} u² dx dy`.

The Dirichlet Laplacian of an open set `B ⊂ H^{m+1}` is the Friedrichs operator of the energy form on
`C_c^∞(B)`, so a lower bound `λ` for energy/mass over `C¹` functions with compact support in
`{y > 0}` is a lower bound `λ` for the spectrum of the Dirichlet Laplacian of every domain `B`,
whatever its volume or boundary.  The theorem is McKean's inequality
`λ ≥ (n-1)² / 4` with `n = m + 1`: energy `≥ (m²/4) ·` mass for every `u ∈ C¹_c(H^{m+1})`.
-/

namespace OMA.S_mo_229244

theorem main : ∀ (m : ℕ), 1 ≤ m → ∀ u : (Fin m → ℝ) × ℝ → ℝ,
    ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ {p | 0 < p.2} →
    ((m : ℝ) ^ 2 / 4) * ∫ p in {p : (Fin m → ℝ) × ℝ | 0 < p.2}, p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2
      ≤ ∫ p in {p : (Fin m → ℝ) × ℝ | 0 < p.2}, p.2 ^ (1 - (m : ℤ)) *
          ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + (fderiv ℝ u p (0, 1)) ^ 2) := by
  sorry

end OMA.S_mo_229244
