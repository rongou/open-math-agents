import Mathlib

/-!
# Lebesgue point and regularity of functions

Source: https://mathoverflow.net/questions/188257

The question asks whether a function on `ℝ^d` for which every point is a Lebesgue point
must belong to a stronger regularity space (such as being continuous or locally `L^p` for
some `p > 1`).

The answer is negative: even in dimension `1`, there exists an integrable function `f : ℝ → ℝ`
such that every `x : ℝ` is a Lebesgue point of `f`, yet `f` is not continuous and
`x ↦ |f x| ^ p` is not integrable on `[0, 1]` for any `p > 1`.

Conventions:
* `IsLebesguePoint f x` means `(2 * r)⁻¹ * ∫ t in Set.Ioo (x - r) (x + r), |f t - f x| → 0`
  as `r → 0⁺`.
* `main` states the existence of an `L¹` counterexample `f : ℝ → ℝ` for which every point
  is a Lebesgue point, `f` is discontinuous, and `|f| ^ p` fails to be integrable on `[0, 1]`
  for every `p > 1`.
-/

namespace OMA.S_mo_188257

open MeasureTheory Filter
open scoped Topology

/-- `x` is a Lebesgue point of `f : ℝ → ℝ` if the average of `|f t - f x|` on `(x - r, x + r)`
tends to `0` as `r → 0⁺`. -/
def IsLebesguePoint (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (2 * r)⁻¹ * ∫ t in Set.Ioo (x - r) (x + r), |f t - f x|) (𝓝[>] 0) (𝓝 0)

/-- There exists an integrable function `f : ℝ → ℝ` for which every point is a Lebesgue point,
yet `f` is not continuous and `|f| ^ p` is not integrable on `[0, 1]` for any `p > 1`. -/
theorem main :
    ∃ f : ℝ → ℝ,
      Integrable f volume ∧
      (∀ x : ℝ, IsLebesguePoint f x) ∧
      ¬ Continuous f ∧
      ∀ p : ℝ, 1 < p → ¬ IntegrableOn (fun x => |f x| ^ p) (Set.Icc 0 1) volume := by
  sorry

end OMA.S_mo_188257
