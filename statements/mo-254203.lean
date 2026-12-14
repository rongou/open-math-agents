import Mathlib

/-! # Error estimate on convolution of mollifiers
Source: https://mathoverflow.net/questions/254203

Disproof of the displayed formula in the question, not of the usual
mollifier estimate. The source explicitly defines the integrand using
rho(x/epsilon). This distinction is essential: replacing it with
rho(y/epsilon) and using the usual convolution domain is a different,
true statement. Here omega = (0,3), K = [1,2], and p = infinity.
The integral uses the zero extension of u. We exhibit a smooth u with
u and deriv u in L∞(omega), so u restricts to a W¹,∞ function and deriv u
is its weak derivative. No C and no small-epsilon threshold can satisfy
the estimate AS PRINTED. The mollifier has support exactly the open unit
ball, is smooth, nonnegative, compactly supported, and has integral one. -/
namespace OMA.S_mo_254203
open MeasureTheory
open scoped ContDiff

noncomputable def printedMollification (u rho : ℝ → ℝ) (eps x : ℝ) : ℝ :=
  ∫ y in Set.Ioo (0 : ℝ) 3,
    (Set.Ioo (0 : ℝ) 3).indicator u (x - y) * eps⁻¹ * rho (x / eps)

theorem main :
    ∃ (rho u : ℝ → ℝ),
      ContDiff ℝ ∞ rho ∧ HasCompactSupport rho ∧
      Function.support rho = Metric.ball (0 : ℝ) 1 ∧
      (∀ x, 0 ≤ rho x) ∧ (∫ x : ℝ, rho x = 1) ∧
      ContDiff ℝ ∞ u ∧
      MemLp u ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 3)) ∧
      MemLp (deriv u) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 3)) ∧
      IsCompact (Set.Icc (1 : ℝ) 2) ∧
      Set.Icc (1 : ℝ) 2 ⊆ Set.Ioo (0 : ℝ) 3 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ delta : ℝ, 0 < delta ∧
        ∀ eps : ℝ, 0 < eps → eps < delta →
          eLpNorm (fun x : ℝ => u x - printedMollification u rho eps x)
            ⊤ (volume.restrict (Set.Icc (1 : ℝ) 2)) ≤
          ENNReal.ofReal (C * eps) *
            eLpNorm (deriv u) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 3)) := by
  sorry
end OMA.S_mo_254203
