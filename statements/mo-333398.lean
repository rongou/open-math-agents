import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# The nerve functor from Cat to simplicial sets preserves all small limits

Source: https://mathoverflow.net/questions/333398 (question body on the unanswered question).
Credit: @yhay81

The question states that the usual nerve functor $N : \mathsf{Cat} \to \mathsf{Set}_\Delta$
preserves limits (and uses this to pass to the 2-nerve $N_2 : 2\text{-}\mathsf{Cat} \to
\mathsf{Cat}_\Delta$). This statement formalizes that fact for small categories in universe `0`:
`CategoryTheory.Limits.PreservesLimits (nerveFunctor.{0, 0})`.

Not stated here: the induced 2-nerve functor $N_2$ or the question's main query on whether
$N_2(i)$ is a cofibration in the Joyal-enriched model structure on simplicially enriched
categories.
-/

namespace OMA.S_mo_333398

open CategoryTheory CategoryTheory.Limits

/-- The nerve functor `Cat.{0, 0} ⥤ SSet.{0}` preserves all small limits. -/
theorem main : PreservesLimits (nerveFunctor.{0, 0}) := by
  sorry

end OMA.S_mo_333398
