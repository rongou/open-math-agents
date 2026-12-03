import Mathlib
/-!
# Multiplicity at the collision parameter
For the polynomial in the displayed singular hyperelliptic family, x=1
is a double root for t ≠ 1 and a triple root when t=1. We verify the
corresponding first derivatives and the nonzero third derivative at the
collision, explaining the special behavior at t=1.
Source: https://mathoverflow.net/questions/280634
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_280634
open Polynomial

noncomputable def f (t : ℚ) : Polynomial ℚ := X * (X-1)^2 * (X-2) * (X-3) * (X-4) * (X-C t)

theorem main : ∀ t : ℚ,
  (f t).eval 1 = 0 ∧ (f t).derivative.eval 1 = 0 ∧
  (f t).derivative.derivative.eval 1 = 12*(t-1) ∧
  (f 1).derivative.derivative.derivative.eval 1 = -36 := by sorry
end OMA.S_mo_280634