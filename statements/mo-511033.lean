import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Seminorm

/-!
# Joint continuity of a complex bilinear form from a continuous seminorm estimate

Source: https://mathoverflow.net/questions/511033, answer
("Note that joint continuity can be expressed by a seminorm estimate... For the converse,
this estimate gives continuity at `(0, 0)`, since `{P < δ}` and `{Q < δ}` are `0`-neighborhoods,
and bilinearity then gives joint continuity everywhere.").

We formalize this sufficiency direction for complex topological vector spaces `E` and `F`
(matching the question's convention that all spaces are complex): if `b : E →ₗ[ℂ] F →ₗ[ℂ] ℂ`
is a bilinear form and `P : Seminorm ℂ E`, `Q : Seminorm ℂ F` are continuous seminorms such
that `‖b x y‖ ≤ P x * Q y` for all `x : E` and `y : F`, then `fun p : E × F => b p.1 p.2` is
jointly continuous.

Credit: @yhay81

Not stated here: the converse for locally convex spaces via Minkowski functionals, the strict
LF-space characterization on `𝒟(Ω) × 𝒟(Ω')`, and the Schwartz kernel theorem discussion.
-/

namespace OMA.S_mo_511033

/-- A complex bilinear form bounded by the product of two continuous seminorms is jointly
continuous. -/
theorem main :
    ∀ {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
      [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      (b : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (P : Seminorm ℂ E) (Q : Seminorm ℂ F),
      Continuous P → Continuous Q →
      (∀ x y, ‖b x y‖ ≤ P x * Q y) →
      Continuous (fun p : E × F => b p.1 p.2) := by
  sorry

end OMA.S_mo_511033
