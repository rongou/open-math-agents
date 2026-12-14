import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# MathOverflow 421572: Besov space norms at smoothness index s = 1

For `d ≥ 1` and `1 ≤ p, q ≤ ∞`, the Besov norm at `s = 1` on `ℝ^d` is defined via
second-order differences:
`‖f‖_{B^1_{p,q}} = ‖f‖_p + (∫_0^1 (sup_{‖v‖ ≤ h} ‖2f(x) - f(x+v) - f(x-v)‖_p / h)^q dh/h)^{1/q}`,
with the standard supremum modification over `h ∈ (0, 1]` when `q = ∞`.

The first-order difference norm `‖f‖_{B^1_{p,q},0}` replaces the second difference by
`f(x+v) - f(x)`, and the derivative difference norm `‖f‖_{B^1_{p,q},2}` replaces it by
`Df(x+v) - Df(x)` without the `1/h` factor.

At `s = 1`, neither `‖·‖_{B^1_{p,q},0}` nor `‖·‖_{B^1_{p,q},2}` is equivalent to
`‖·‖_{B^1_{p,q}}` for any `1 ≤ p, q ≤ ∞`, even when restricted to smooth compactly
supported functions `C_c^∞(ℝ^d)`.
-/

namespace OMA.S_mo_421572

open MeasureTheory
open scoped ContDiff

/-- The `L^q((0, 1], dh/h)` seminorm of a function `g : ℝ → ENNReal`, with the standard
supremum modification when `q = ∞`. -/
noncomputable def besovSemiNorm (g : ℝ → ENNReal) (q : ENNReal) : ENNReal :=
  if q = ⊤ then
    ⨆ (h : ℝ) (_ : h ∈ Set.Ioc (0 : ℝ) 1), g h
  else
    (∫⁻ h in Set.Ioc (0 : ℝ) 1, (g h) ^ q.toReal / ENNReal.ofReal h) ^ (1 / q.toReal)

/-- The Besov norm `‖f‖_{B^1_{p,q}}` on `ℝ^d` defined via second-order differences. -/
noncomputable def besovNorm (d : ℕ) (p q : ENNReal)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ENNReal :=
  eLpNorm f p volume +
    besovSemiNorm
      (fun h =>
        (⨆ (v : EuclideanSpace ℝ (Fin d)) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => 2 * f x - f (x + v) - f (x - v)) p volume) /
          ENNReal.ofReal h) q

/-- The first-order difference norm `‖f‖_{B^1_{p,q},0}` on `ℝ^d` at `s = 1`. -/
noncomputable def besovNorm0 (d : ℕ) (p q : ENNReal)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ENNReal :=
  eLpNorm f p volume +
    besovSemiNorm
      (fun h =>
        (⨆ (v : EuclideanSpace ℝ (Fin d)) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => f (x + v) - f x) p volume) /
          ENNReal.ofReal h) q

/-- The derivative-difference norm `‖f‖_{B^1_{p,q},2}` on `ℝ^d` at `s = 1`. -/
noncomputable def besovNorm2 (d : ℕ) (p q : ENNReal)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ENNReal :=
  eLpNorm f p volume +
    besovSemiNorm
      (fun h =>
        ⨆ (v : EuclideanSpace ℝ (Fin d)) (_ : ‖v‖ ≤ h),
          eLpNorm (fun x => fderiv ℝ f (x + v) - fderiv ℝ f x) p volume) q

/-- At `s = 1`, for every `d ≥ 1` and every `1 ≤ p, q ≤ ∞`, neither `besovNorm0` nor
`besovNorm2` is bounded by a constant multiple of `besovNorm`, even on `C_c^∞(ℝ^d)`. -/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (p q : ENNReal), 1 ≤ p → 1 ≤ q →
      (¬ ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        besovNorm0 d p q f ≤ (C : ENNReal) * besovNorm d p q f) ∧
      (¬ ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f →
        besovNorm2 d p q f ≤ (C : ENNReal) * besovNorm d p q f) := by
  sorry

end OMA.S_mo_421572
