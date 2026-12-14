import Mathlib

/-!
# Duality of strictly singular and strictly cosingular operators

Source: https://mathoverflow.net/questions/304813

The two implications concern the domain and codomain separately. Strict
singularity is stated using the norm criterion for an isomorphic embedding.
Strict cosingularity uses surjective bounded linear maps onto an
infinite-dimensional Banach space, as in the question.
-/

namespace OMA.S_mo_304813

noncomputable section

universe u

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Banach adjoint acts by precomposition on the continuous dual. -/
def adjoint (T : E →L[𝕜] F) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E :=
  (ContinuousLinearMap.compL 𝕜 E F 𝕜).flip T

/-- The operator is bounded below on a subspace if its inverse there is bounded. -/
def BoundedBelow (T : E →L[𝕜] F) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖

/-- No infinite-dimensional closed subspace admits an isomorphic restriction. -/
def StrictlySingular (T : E →L[𝕜] F) : Prop :=
  ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) →
    ¬ FiniteDimensional 𝕜 M → ¬ BoundedBelow (T.domRestrict M)

/-- No infinite-dimensional Banach quotient of the codomain is covered by the operator. -/
def StrictlyCosingular (T : E →L[𝕜] F) : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z],
    ¬ FiniteDimensional 𝕜 Z → ∀ S : F →L[𝕜] Z,
      Function.Surjective S → ¬ Function.Surjective (S.comp T)

/-- The canonical copy of a quasi-reflexive space has finite codimension in its bidual. -/
def QuasiReflexive (𝕜 : Type) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  @Submodule.CoFG 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _
    (NormedSpace.inclusionInDoubleDual 𝕜 E).range

/-- Reflexivity is surjectivity of the canonical bidual embedding. -/
def Reflexive (𝕜 : Type) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)

/-- Sufficient conditions on the domain in Question 1 and on the codomain in Question 2. -/
theorem main :
    ∀ {𝕜 : Type} [RCLike 𝕜] {E F : Type u}
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F),
    (QuasiReflexive 𝕜 E → StrictlySingular T → StrictlyCosingular (adjoint T)) ∧
    (Reflexive 𝕜 F → StrictlyCosingular T → StrictlySingular (adjoint T)) := by
  sorry

end

end OMA.S_mo_304813
