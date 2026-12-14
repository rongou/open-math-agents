import Mathlib

/-! # Dependency of fundamental solution on coefficients of heat equation
https://mathoverflow.net/questions/415175

We refute a necessary instance of the first bound (hence also the conjunction).
For b = σ = 1 and constant parameter a, the terminal Gaussian from (0,x)
has mean x+s and standard deviation √s/(1+a). Its positive half-line mass is
Φ((1+a)(x+s)/√s), by standardization and symmetry. Take a=0 and a=1,
whose sup distance on every time interval is one. It suffices to use T=s.
-/
namespace OMA.S_mo_415175
open scoped NNReal
noncomputable def density (u : ℝ) := Real.exp (-u^2/2) / Real.sqrt (2*Real.pi)
noncomputable def Φ (z : ℝ) := 1/2 + ∫ u in (0:ℝ)..z, density u

theorem main : ¬ ∃ θ : ℝ≥0 → ℝ≥0, Continuous θ ∧ θ 0 = 0 ∧
  ∀ (s : ℝ≥0), 0 < s → ∀ x : ℝ,
    |Φ ((x+s)/Real.sqrt s) - Φ (2*(x+s)/Real.sqrt s)| ≤ (θ s : ℝ) := by sorry
end OMA.S_mo_415175
