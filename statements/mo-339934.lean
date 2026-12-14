import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_339934

/-- The space E = C^0([0, 1], R) of continuous real-valued functions on [0, 1]. -/
abbrev E := C(Set.Icc (0 : ℝ) 1, ℝ)

/-- Extension of a continuous function on [0, 1] to R by zero outside [0, 1]. -/
noncomputable def extend (f : E) (t : ℝ) : ℝ :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t, h⟩ else 0

/-- A continuous function on [0, 1] is nowhere differentiable if it is not differentiable within
[0, 1] at any point x in [0, 1]. -/
def IsNowhereDifferentiable (f : E) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ (extend f) (Set.Icc (0 : ℝ) 1) x

/-- MathOverflow 339934: On E = C^0([0, 1], R) equipped with its Borel sigma-algebra, does there
exist a translation-invariant measure for which the set of nowhere differentiable continuous
functions has measure 1? -/
theorem main :
    let _ : MeasurableSpace E := borel E
    ∃ μ : Measure E,
      μ.IsAddLeftInvariant ∧
      μ {f : E | IsNowhereDifferentiable f} = 1 := by
  sorry

end OMA.S_mo_339934
