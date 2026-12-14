import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Reflexive Banach space is decomposable iff its strong dual is decomposable

Source: https://mathoverflow.net/questions/483253 (first comment on the unanswered question).
Credit: @yhay81

In the first comment on the question, the commenter notes that for a reflexive Banach space $X$,
$X$ is decomposable if and only if its dual $X^*$ is decomposable. Here a real normed space $X$
is defined to be `Decomposable` if it admits a continuous linear projection $P : X \to X$
($P \circ P = P$) whose range and kernel are both infinite-dimensional, and reflexivity is
expressed as surjectivity of the canonical isometric embedding
`NormedSpace.inclusionInDoubleDualLi ℝ X : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X)`.

Not stated here: Gowers' dichotomy, hereditarily indecomposable spaces, quotients, or
unconditional bases.
-/

namespace OMA.S_mo_483253

/-- A real normed space is decomposable if it admits a continuous linear projection whose range
and kernel are both infinite-dimensional. -/
def Decomposable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ P : X →L[ℝ] X, P.comp P = P ∧
    ¬ FiniteDimensional ℝ (LinearMap.range P.toLinearMap) ∧
    ¬ FiniteDimensional ℝ (LinearMap.ker P.toLinearMap)

/-- A reflexive real normed space is decomposable if and only if its strong dual is
decomposable. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      Function.Surjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) →
        (Decomposable X ↔ Decomposable (StrongDual ℝ X)) := by
  sorry

end OMA.S_mo_483253
