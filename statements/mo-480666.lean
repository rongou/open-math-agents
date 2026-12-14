import Mathlib

/-!
# Definition of Loop in an Oriented Matroid

Source: https://mathoverflow.net/questions/480666
Credit: @marcusbuffett

In a real vector representation, signed circuits record the signs
of coefficients of minimal nonzero dependencies. A one-element
dependency is minimal and has either sign exactly when its vector is
zero. Covectors instead record the signs obtained by evaluating a
linear form on the vectors. They all have zero at exactly those same
elements. For a directed incidence representation these are precisely
the arcs with identical head and tail.
-/

namespace OMA.S_mo_480666

def incidence {ι : Type*} [DecidableEq ι] (tail head : ι) : ι → ℝ :=
  (fun j ↦ if j = head then 1 else 0) - (fun j ↦ if j = tail then 1 else 0)

theorem main :
    (∀ {E V : Type*} [AddCommGroup V] [Module ℝ V] (v : E → V) (e : E),
      ((∃ c : ℝ, 0 < c ∧ c • v e = 0) ↔ ∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ∧
      ((∃ c : ℝ, c < 0 ∧ c • v e = 0) ↔ ∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0)) ∧
    (∀ {ι : Type*} [DecidableEq ι] (tail head : ι), incidence tail head = 0 ↔ tail = head) := by
  sorry

end OMA.S_mo_480666
