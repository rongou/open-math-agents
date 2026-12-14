import Mathlib

/-!
# Existence of minimizer of autoconvolution inequality

Source: https://mathoverflow.net/questions/509688
Credit: @ssepic

The question (about E. P. White, "An optimal $L^2$ autoconvolution inequality") concerns
$\inf_{f \in \mathcal F} \|f * f\|_2$, where $\mathcal F$ is the family of nonnegative
$f \in L^1(-\tfrac12, \tfrac12)$ with $\int f = 1$, extended by zero outside
$(-\tfrac12, \tfrac12)$, and $*$ is convolution on $\mathbb R$. The asker cannot follow the
step of White's proof that a minimizing sequence has a weakly convergent subsequence
($L^1$ is not a dual space) and asks how to prove the claimed existence of a minimizer.
`main` states that existence: some `f ∈ 𝓕` attains the infimum.

Conventions:
* `𝓕` is the set of functions `f : ℝ → ℝ` that are nonnegative, vanish outside the open
  interval `(-1/2, 1/2)`, are Lebesgue integrable and have integral `1`. Working with
  functions instead of a.e.-classes loses nothing: a nonnegative-a.e. representative that
  vanishes a.e. outside the interval can be modified on a null set without changing
  `f * f` or any integral.
* `f * f` is Mathlib's convolution `convolution f f (ContinuousLinearMap.lsmul ℝ ℝ) volume`,
  i.e. `x ↦ ∫ t, f t * f (x - t)`.
* `‖·‖₂` is `eLpNorm · 2 volume` (valued in `ℝ≥0∞`, so a convolution outside `L²` has norm
  `∞`; such `f` never beat a minimizer, since the infimum is finite, e.g. for the indicator
  of the interval).
-/

namespace OMA.S_mo_509688

open MeasureTheory

/-- White's admissible family: nonnegative integrable functions supported in `(-1/2, 1/2)`
with total integral `1`. -/
def 𝓕 : Set (ℝ → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → f x = 0) ∧
    Integrable f ∧ ∫ x, f x = 1}

/-- The autoconvolution `f * f` on `ℝ`. -/
noncomputable def autoconv (f : ℝ → ℝ) : ℝ → ℝ :=
  convolution f f (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem main :
    ∃ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (autoconv f) 2 volume ≤ eLpNorm (autoconv g) 2 volume := by
  sorry

end OMA.S_mo_509688
