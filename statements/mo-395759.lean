import Mathlib

open scoped Interval

namespace OMA.S_mo_395759

theorem main :
    ∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
      ∫ x in a..b,
        (deriv (fun y => Real.arctan (deriv f y)) x -
          ((Real.arctan (deriv f b) - Real.arctan (deriv f a)) /
            ∫ x in a..b, Real.sqrt (1 + (deriv f x)^2)) *
          Real.sqrt (1 + (deriv f x)^2)) = 0 := by
  sorry

end OMA.S_mo_395759
