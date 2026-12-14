import FormalConjectures.OEIS.«158110»

/-!
Shortening of the main proof. The constant coefficient of the substituted
series vanishes. Only exponent one contributes to the linear coefficient.
-/
open OeisA158110 PowerSeries

theorem OMA.solution : type_of% @OeisA158110.a_1 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1] <;>
    simp [logSeries, coeff_one_pow]
  grind

