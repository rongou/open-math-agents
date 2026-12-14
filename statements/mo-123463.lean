import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Inferring asymptotic behaviour from the dominant pole of the Laplace transform

Source: https://mathoverflow.net/questions/123463
Credit: @yhay81

For a function `X_i(t)` expressed as a contour-residue expansion of `X̂_i(s) e^{st}` whose
Laplace transform `X̂_i(s)` has a unique dominant pole `x₀ ∈ ℝ` of order `m ≥ 1`, the
residue at `s = x₀` equals `e^{x₀ t} ∑_{k=0}^{m-1} (c_k / k!) t^k`, where `c_{m-1}` is
the leading Laurent coefficient.

The question asks when `X_i(t) / (e^{x₀ t} t^{m-1})` converges to a (positive) constant
as `t → ∞`. We formalize the dominant-pole asymptotic theorem: whenever the residual sum
`R(t)` of all subdominant poles satisfies a spectral-gap bound
`|R(t)| ≤ C * exp((x₀ - δ) * t)` eventually for some `δ > 0` and `C ≥ 0`,
`X(t) / (exp(x₀ * t) * t ^ (m - 1))` converges to `c_{m-1} / (m - 1)!` as `t → ∞`
(which is strictly positive whenever `c_{m-1} > 0`).
-/

namespace OMA.S_mo_123463

open Filter

/-- The dominant-pole residue contribution of a pole of order `m` at `x₀` with Laurent
coefficients `c : Fin m → ℝ`, plus a subdominant-pole remainder `R : ℝ → ℝ`. -/
noncomputable def dominantPoleExpansion (m : ℕ) (x₀ : ℝ) (c : Fin m → ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (x₀ * t) * (∑ k : Fin m, (c k / (k.val.factorial : ℝ)) * t ^ k.val) + R t

theorem main :
    ∀ (m : ℕ) (hm : 1 ≤ m) (x₀ C δ : ℝ) (c : Fin m → ℝ) (R : ℝ → ℝ),
      0 < δ →
      (∀ᶠ t in atTop, |R t| ≤ C * Real.exp ((x₀ - δ) * t)) →
      Tendsto
        (fun t => dominantPoleExpansion m x₀ c R t / (Real.exp (x₀ * t) * t ^ (m - 1)))
        atTop
        (nhds (c ⟨m - 1, by omega⟩ / ((m - 1).factorial : ℝ))) ∧
      (0 < c ⟨m - 1, by omega⟩ → 0 < c ⟨m - 1, by omega⟩ / ((m - 1).factorial : ℝ)) := by
  sorry

end OMA.S_mo_123463
