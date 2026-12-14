import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-! # Small noise limits with irregular drift: Peano non-uniqueness for x' = 2 sgn(x) √|x|
Source: https://mathoverflow.net/questions/439662
Credit: @yhay81

The question and answer discuss small-noise limits `dX^ε_t = b(X^ε_t) dt + ε dW_t`
for irregular drifts `b` where the limiting deterministic ODE
`x'(t) = b(x(t))`, `x(0) = 0` exhibits non-uniqueness, citing the canonical
non-Lipschitz drift `b(x) = 2 * sgn(x) * √|x|`.

We formalize Peano non-uniqueness for `x'(t) = 2 * sgn(x(t)) * √|x(t)|` with
`x(0) = 0`:
1. The constant zero function `x ≡ 0` is a global solution.
2. For every `c ≥ 0`, both the positive branch `x_c^+(t) = if t ≤ c then 0 else (t - c)^2`
   and the negative branch `x_c^-(t) = -x_c^+(t)` satisfy `x(0) = 0` and
   `HasDerivAt x (b (x t)) t` for all `t ∈ ℝ`.
3. The family `{x_c^+ | c ≥ 0}` and `{x_c^- | c ≥ 0}` are pairwise distinct
   (and distinct from `0`), yielding infinitely many global `C¹` solutions.
-/

namespace OMA.S_mo_439662

/-- The irregular non-Lipschitz drift `b(x) = 2 * sgn(x) * √|x|`. -/
noncomputable def drift (x : ℝ) : ℝ :=
  if 0 < x then 2 * Real.sqrt x
  else if x < 0 then -(2 * Real.sqrt (-x))
  else 0

/-- Positive Peano solution delayed until time `c`: `0` on `(-∞, c]` and
`(t - c)^2` on `(c, ∞)`. -/
noncomputable def peanoPos (c t : ℝ) : ℝ :=
  if t ≤ c then 0 else (t - c) ^ 2

/-- Negative Peano solution delayed until time `c`. -/
noncomputable def peanoNeg (c t : ℝ) : ℝ :=
  -peanoPos c t

theorem main :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (drift 0) t) ∧
    (∀ c : ℝ, 0 ≤ c →
      peanoPos c 0 = 0 ∧
      peanoNeg c 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt (peanoPos c) (drift (peanoPos c t)) t) ∧
      (∀ t : ℝ, HasDerivAt (peanoNeg c) (drift (peanoNeg c t)) t)) ∧
    (∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → c₁ ≠ c₂ → peanoPos c₁ ≠ peanoPos c₂) ∧
    (∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → peanoPos c₁ ≠ peanoNeg c₂) := by
  sorry

end OMA.S_mo_439662
