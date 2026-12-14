import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor product of two local rings need not be local: C ⊗_R C is not local

Source: https://mathoverflow.net/questions/79100 (comment on the unanswered question).
Credit: @yhay81

In the comments on the question, the commenter remarks that the tensor product of two
(even Henselian) local rings is in general not a local ring. This statement formalizes a
concrete witness with two fields: the tensor product `TensorProduct ℝ ℂ ℂ` of $\mathbb{C}$ with
itself over $\mathbb{R}$ is not a local ring (`¬ IsLocalRing (TensorProduct ℝ ℂ ℂ)`).

Not stated here: ordered Čech cohomology, Zariski hypercoverings, or Nisnevich covers.
-/

namespace OMA.S_mo_79100

open scoped TensorProduct

/-- The tensor product `ℂ ⊗[ℝ] ℂ` of two local rings (fields) over `ℝ` is not a local ring. -/
theorem main : ¬ IsLocalRing (ℂ ⊗[ℝ] ℂ) := by
  sorry

end OMA.S_mo_79100
