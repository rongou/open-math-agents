import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interior regularity for parabolic systems in divergence form

Source: https://mathoverflow.net/questions/377008
Credit: @yhay81

For a parabolic system `u_t = ∇ · (A ∇u)` where `A` is Petrovskii parabolic (all
eigenvalues have positive real part) without assuming symmetry or ellipticity
`ξᵀ A ξ ≥ c |ξ|²`, Lyapunov symmetrization restores a coercive energy estimate:
1. The upper-triangular matrix `A = [[1, 4], [0, 1]]` has all eigenvalues equal to `1 > 0`
   yet fails ellipticity (`ξᵀ A ξ = -2 < 0` at `ξ = (1, -1)`), while the diagonal
   symmetrizer `P = diag(1, 5)` satisfies `ξᵀ (P A + Aᵀ P) ξ ≥ (1/5) |ξ|²` for all `ξ ∈ ℝ²`.
2. For any `N × N` matrices `A, P` with `P` symmetric (`Pᵀ = P`) and
   `ξᵀ (P A + Aᵀ P) ξ ≥ c |ξ|²` (`c > 0`), and any `C²` profile `u : Fin N → ℝ → ℝ`
   vanishing at the endpoints `a ≤ b`, the weighted energy dissipation satisfies
   `2 ∫_a^b ⟨P u, A u''⟩ dx = -∫_a^b ⟨(P A + Aᵀ P) u', u'⟩ dx ≤ -c ∫_a^b ‖u'‖² dx ≤ 0`.
-/

open MeasureTheory

namespace OMA.S_mo_377008

/-- Lyapunov symmetrization of a non-elliptic Petrovskii parabolic matrix and the
weighted energy dissipation identity for `u_t = A u_{xx}` with zero boundary data. -/
theorem main :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4], ![0, 1]]
     let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 5]]
     let ξ₀ : Fin 2 → ℝ := ![1, -1]
     (∑ i : Fin 2, ∑ j : Fin 2, A i j * ξ₀ i * ξ₀ j = -2) ∧
     (∀ ξ : Fin 2 → ℝ,
       (1 / 5 : ℝ) * ∑ i : Fin 2, (ξ i) ^ 2 ≤
         ∑ i : Fin 2, ∑ j : Fin 2, (P * A + A.transpose * P) i j * ξ i * ξ j)) ∧
    (∀ {N : ℕ} (A P : Matrix (Fin N) (Fin N) ℝ) (c a b : ℝ) (u : Fin N → ℝ → ℝ),
      0 ≤ c →
      a ≤ b →
      P.transpose = P →
      (∀ ξ : Fin N → ℝ,
        c * ∑ i : Fin N, (ξ i) ^ 2 ≤
          ∑ i : Fin N, ∑ j : Fin N, (P * A + A.transpose * P) i j * ξ i * ξ j) →
      (∀ i : Fin N, Differentiable ℝ (u i)) →
      (∀ i : Fin N, Differentiable ℝ (deriv (u i))) →
      (∀ i : Fin N, Continuous (deriv (deriv (u i)))) →
      (∀ i : Fin N, u i a = 0) →
      (∀ i : Fin N, u i b = 0) →
      2 * (∫ x in a..b,
            ∑ i : Fin N, ∑ j : Fin N, P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)) =
          -(∫ x in a..b,
            ∑ i : Fin N, ∑ j : Fin N, (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) ∧
      2 * (∫ x in a..b,
            ∑ i : Fin N, ∑ j : Fin N, P i j * u i x * (∑ k : Fin N, A j k * deriv (deriv (u k)) x)) ≤
          -c * (∫ x in a..b, ∑ i : Fin N, (deriv (u i) x) ^ 2)) := by
  sorry

end OMA.S_mo_377008
