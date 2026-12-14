import Mathlib

/-!
# On the class number II

Source: https://mathoverflow.net/questions/92437
Credit: @aysms

It is believed, but seems out of reach, that every positive integer is the class number of some
quadratic number field. The question asks for something easier: for a positive real `x` let
`ρ(x)` be the number of positive integers `n ≤ x` that are not the class number of any quadratic
number field. Is it possible to show that `ρ(x)/x` tends to `0`? This, the main question, is
stated here. (The post goes on to ask for the stronger bound `ρ(x) ≪ x^δ` for some `0 < δ < 1`,
and about other possible bounds; those are not formalized.)

Conventions. A quadratic number field is a number field `K` (`NumberField K`) of degree
`Module.finrank ℚ K = 2`; real and imaginary quadratic fields are both allowed, as in the source.
Its class number is Mathlib's `NumberField.classNumber K`. The limit is taken as the real `x`
tends to infinity.
-/

namespace OMA.S_mo_92437

open Filter Topology

/-- `n` is the class number of some quadratic number field. -/
def IsQuadraticClassNumber (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.classNumber K = n

/-- `ρ x`: the number of positive integers `n ≤ x` that are not the class number of any
quadratic number field. -/
noncomputable def ρ (x : ℝ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ¬ IsQuadraticClassNumber n}.ncard

/-- The proportion of positive integers up to `x` that are not class numbers of quadratic
number fields tends to `0`. -/
theorem main : Tendsto (fun x : ℝ => (ρ x : ℝ) / x) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_92437
