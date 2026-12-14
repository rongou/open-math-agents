import Mathlib

/-!
# Takesaki's duality in representation theory of C*-algebras

Source: https://mathoverflow.net/questions/463486
Takesaki excerpts attached to the question: https://i.sstatic.net/MXpom.png and https://i.sstatic.net/v3dAm.png
Asker: the_dude
Credit: @evnsnclr

Every abelian C*-algebra has Takesaki's property (D). On the representation space in the
question, every continuous admissible operator field is evaluation at an element of the algebra.

Not stated here: the general C*-algebra question printed in the attached excerpt. The asker
specifically asks how Gelfand's theorem gives property (D) for every abelian C*-algebra.
-/

namespace OMA.S_mo_463486

open scoped InnerProductSpace

universe u v

abbrev Operator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  H →L[ℂ] H

abbrev Rep (A : Type u) (H : Type v) [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  A →⋆ₙₐ[ℂ] Operator H

/-- The first excerpt requires H to contain a copy of the Hilbert space of every cyclic
representation. The range of the linear isometry is closed and the representation can be
transported to that range and extended by zero. A cyclic representation has a dense orbit
indexed by A, so its Hilbert space can be presented in Type (max u v) using Cauchy sequences. -/
def ContainsCyclicRepresentations (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∀ (K : Type (max u v)) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : Rep A K), (∃ ξ : K, DenseRange fun a : A => ρ a ξ) →
      Nonempty (K →ₗᵢ[ℂ] H)

section

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev HilbertSum (H : Type v) := WithLp 2 (H × H)

/-- The strong-* operator topology tests both an operator and its adjoint on each vector. -/
noncomputable abbrev strongStarTopology (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : TopologicalSpace (Operator H) :=
  TopologicalSpace.induced (fun T : Operator H => fun ξ : H => (T ξ, (star T) ξ))
    inferInstance

/-- Takesaki's simple convergence topology tests each element of A in the strong-* topology. -/
noncomputable abbrev repTopology (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : TopologicalSpace (Rep A H) :=
  ⨅ a : A, TopologicalSpace.induced (fun π : Rep A H => π a) (strongStarTopology H)

noncomputable def supportProjection (π : Rep A H) : Operator H :=
  ((Submodule.span ℂ {ξ : H | ∃ (a : A) (η : H), π a η = ξ}).topologicalClosure).starProjection

noncomputable def conjugate (U : unitary (Operator H)) (π : Rep A H) : Rep A H :=
  ((Unitary.conjStarAlgAut ℂ (Operator H) U).toStarAlgHom.toNonUnitalStarAlgHom).comp π

noncomputable def blockOperator (S T : Operator H) : Operator (HilbertSum H) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  e.symm.toContinuousLinearMap ∘L S.prodMap T ∘L e.toContinuousLinearMap

noncomputable def directSumOperator (j : HilbertSum H ≃ₗᵢ[ℂ] H)
    (S T : Operator H) : Operator H :=
  j.conjStarAlgEquiv (blockOperator S T)

noncomputable def directSum (j : HilbertSum H ≃ₗᵢ[ℂ] H) (π ρ : Rep A H) : Rep A H :=
  j.conjStarAlgEquiv.toStarAlgHom.toNonUnitalStarAlgHom.comp
    { toFun := fun a => blockOperator (π a) (ρ a)
      map_zero' := by
        ext ξ
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [blockOperator]
      map_add' := by
        intro a b
        ext ξ
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [blockOperator]
      map_smul' := by
        intro c a
        ext ξ
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [blockOperator]
      map_mul' := by
        intro a b
        ext ξ
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [blockOperator]
      map_star' := by
        intro a
        rw [map_star, map_star]
        change _ = (blockOperator (π a) (ρ a)).adjoint
        rw [ContinuousLinearMap.eq_adjoint_iff]
        intro ξ η
        simp [blockOperator, WithLp.prod_inner_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left] }

def Admissible (j : HilbertSum H ≃ₗᵢ[ℂ] H) (F : Rep A H → Operator H) : Prop :=
  (∀ (π : Rep A H) (U : unitary (Operator H)),
    F (conjugate U π) = (U : Operator H) * F π * star (U : Operator H)) ∧
  (∀ π ρ : Rep A H, F (directSum j π ρ) = directSumOperator j (F π) (F ρ)) ∧
  (∀ π : Rep A H, F π = supportProjection π * F π * supportProjection π) ∧
  (∃ M : ℝ, ∀ π : Rep A H, ‖F π‖ ≤ M)

def HasPropertyD (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : HilbertSum H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ F : Rep A H → Operator H, Admissible j F →
    @Continuous _ _ (repTopology A H) (strongStarTopology H) F →
    ∃ a : A, ∀ π : Rep A H, F π = π a

end

/--
The excerpts start with an arbitrary C*-algebra and list linearity, multiplication and
involution as the representation laws. Accordingly A may be nonunital, and Rep includes
degenerate representations and the zero representation even when A is unital.
The first excerpt takes H infinite dimensional and large enough for all cyclic representations.
It fixes a surjective isometry j from the Hilbert sum H ⊕ H onto H. The statement takes j
as a parameter, and the same j is used throughout condition (3).
Conditions (2), (3), (4) and (5) define admissibility in the excerpts. Condition (4) uses the
projection onto the closed span of all π(a)ξ. Condition (5) uses the operator norm.
Condition (6) uses pointwise strong-* convergence for representations and strong-* convergence
for field values, as specified in the first excerpt.

Controls: for the zero algebra, ℂ, and ℂ × ℂ, finite-rank diagonal models gave 1, 16,
and 81 representation pairs. On these pairs, matrix calculations compared evaluation after
the interleaving direct sum and a unitary conjugation with the corresponding operations on
field values. They also checked support compression and the uniform norm bound. Rank-one
evaluations recovered the chosen coordinates of the element.
-/
theorem main : ∀ (A : Type u) [NonUnitalCommCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (¬ Module.Finite ℂ H) → ContainsCyclicRepresentations A H →
    ∀ j : HilbertSum H ≃ₗᵢ[ℂ] H, HasPropertyD A H j := by
  sorry

end OMA.S_mo_463486
