import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Stick-breaking discrete probability measures

Source: https://mathoverflow.net/questions/342969 (question body).
The question defines a stick-breaking prior as a random discrete probability measure
`P = ∑_{j ≥ 1} w_j δ_{θ_j}` on a measurable space `X` where the weights `(w_j)` sum to `1`
and asks about non-iid atom sequences `(θ_j)`.

Conventions: For a measurable space `(X, MeasurableSpace X)`, nonnegative extended-real
weights `w : ℕ → ENNReal` satisfying `∑' j, w j = 1`, and atom locations `θ : ℕ → X`, we
define `P = MeasureTheory.Measure.sum (fun j => w j • MeasureTheory.Measure.dirac (θ j))`.
We prove that `P` is a probability measure (`MeasureTheory.IsProbabilityMeasure P`) and that
for every measurable set `A`, `P A = ∑' j, w j * A.indicator 1 (θ j)`.

Credit: @yhay81

Not stated: random weights and random (iid or non-iid) atom sequences, and the question's
literature/modeling inquiry about non-iid stick-breaking priors.
-/

namespace OMA.S_mo_342969

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (w : ℕ → ENNReal) (θ : ℕ → X),
      (∑' j, w j) = 1 →
      let P : MeasureTheory.Measure X :=
        MeasureTheory.Measure.sum (fun j => w j • MeasureTheory.Measure.dirac (θ j))
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ (A : Set X), MeasurableSet A →
        P A = ∑' j, w j * A.indicator (1 : X → ENNReal) (θ j) := by
  sorry

end OMA.S_mo_342969
