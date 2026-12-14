import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reversibility and stationarity of Boltzmann-Gibbs measure for 1D overdamped Langevin generator

Source: https://mathoverflow.net/questions/313080 (question body).
The question discusses overdamped Langevin dynamics `dX_t = dB_t - ∇U(X_t) dt` and the
reversibility and stationarity of the Boltzmann-Gibbs measure `dμ(x) ∝ exp(-U(x)) dx`. We
formalize the fundamental integration-by-parts identities for the 1D overdamped Langevin
generator `L_U f(x) = f''(x) - U'(x) f'(x)` with respect to the weight `exp(-U(x))`: for any
`C^2` compactly supported test functions `f, g : ℝ → ℝ` and `C^1` potential `U : ℝ → ℝ`,
(1) `∫ x, L_U f x * g x * Real.exp (-U x) = -(∫ x, deriv f x * deriv g x * Real.exp (-U x))`;
(2) `∫ x, L_U f x * g x * Real.exp (-U x) = ∫ x, f x * L_U g x * Real.exp (-U x)` (reversibility);
(3) `∫ x, L_U f x * Real.exp (-U x) = 0` (stationarity).
Credit: @yhay81

Not stated here: non-explosion of the SDE in higher dimensions, the case where `exp(-U)` is not
integrable on `ℝ^d`, or logarithmic Sobolev inequalities.
-/

namespace OMA.S_mo_313080

noncomputable def langevinGen (U f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x - deriv U x * deriv f x

theorem main :
    ∀ (U f g : ℝ → ℝ),
      ContDiff ℝ 1 U →
      ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      HasCompactSupport f → HasCompactSupport g →
      (∫ x, langevinGen U f x * g x * Real.exp (-U x) =
        -(∫ x, deriv f x * deriv g x * Real.exp (-U x))) ∧
      (∫ x, langevinGen U f x * g x * Real.exp (-U x) =
        ∫ x, f x * langevinGen U g x * Real.exp (-U x)) ∧
      (∫ x, langevinGen U f x * Real.exp (-U x) = 0) := by
  sorry

end OMA.S_mo_313080
