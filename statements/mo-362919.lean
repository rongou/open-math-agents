import Mathlib

/-! # What is the mode of the Girsanov density?
https://mathoverflow.net/questions/362919

Test the proposed existence of a maximizing continuous path on the family of
nonzero constant drifts `f(s,x) = c`. In this case the integral against the
path is unambiguous: every left sum telescopes to `c * (z T - z 0)`.
The time integral of the squared drift is `T * c^2`.
-/
namespace OMA.S_mo_362919

noncomputable def density (T c : ℝ) (z : ℝ → ℝ) : ℝ :=
  Real.exp (c * (z T - z 0) - T * c ^ 2 / 2)

theorem main :
    ∀ T : ℝ, 0 < T → ∀ c : ℝ, c ≠ 0 →
      ∃ z : ℝ → ℝ, ContinuousOn z (Set.Icc 0 T) ∧ z 0 = 0 ∧
        ∀ y : ℝ → ℝ, ContinuousOn y (Set.Icc 0 T) → y 0 = 0 →
          density T c y ≤ density T c z := by
  sorry

end OMA.S_mo_362919
