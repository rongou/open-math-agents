import Mathlib

/-!
# The lifting property for $C^*$-algebras : from local to global ?

Source: https://arxiv.org/abs/2304.01667
Credit: @myonlinecode1988

Kirchberg's conjecture D, which motivates the paper (G. Pisier, arXiv 2304.01667v3, p. 2):
Kirchberg conjectured that for separable C*-algebras the LLP implies the LP. The paper says
(abstract) it cannot decide this; it is an open conjecture attributed to Kirchberg.

Definitions, from p. 1 of the paper: let C be a C*-algebra and I a closed two-sided ideal.
For unital A, a u.c.p. map u from A to C/I is liftable if there is a u.c.p. map from A to C
lifting it, and locally liftable if for every finite dimensional operator system E in A (a
self-adjoint subspace containing the unit) the restriction of u to E has a u.c.p. lift from E
to C. A has the LP (resp. LLP) if every u.c.p. map from A into an arbitrary quotient C/I is
liftable (resp. locally liftable). A non-unital A has the LP (resp. LLP) iff its unitization
does.

Formalization choices:
* A quotient C/I is represented by a surjective star algebra homomorphism q from C onto Q
  (as in Remark 0.3 of the paper); Q is then isomorphic to C/ker q. C and Q are unital
  since u.c.p. maps into them are considered (Mathlib's `CStarAlgebra` is unital).
* The order on each C*-algebra is the one fixed by `StarOrderedRing` (unique; the usual
  positive cone). Completely positive maps are Mathlib's `CompletelyPositiveMap`.
* A u.c.p. map on a f.d. operator system E is encoded by a linear map w defined on all of A
  (any linear map on E extends linearly) whose behaviour is only tested on E: w 1 = 1 and w
  sends positive matrices of M_k(A) with entries in E to positive matrices of M_k(C).
* The statement is for unital A. By the paper's definition, a non-unital A has the LP / LLP
  iff its unitization does, and the unitization of a separable algebra is separable and
  unital, so the unital case is equivalent to the general one.
* C and Q range over the universe of A. The LP and LLP of a separable algebra are
  determined by separable quotients, so this is no restriction.
-/

open scoped CStarAlgebra

namespace OMA.S_arxiv_2304_01667

universe u

/-- A (finite dimensional) operator system in a unital C*-algebra: a self-adjoint subspace
containing the unit. -/
def IsOperatorSystem {A : Type u} [CStarAlgebra A] (E : Submodule ℂ A) : Prop :=
  (1 : A) ∈ E ∧ ∀ x ∈ E, star x ∈ E

/-- The restriction of the linear map `w` to the operator system `E` is unital and completely
positive, with the matrix order of `M_k(E)` inherited from `M_k(A)`. -/
def IsUCPOn {A : Type u} {B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (E : Submodule ℂ A)
    (w : A →ₗ[ℂ] B) : Prop :=
  w 1 = 1 ∧ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), (∀ i j, M i j ∈ E) →
    0 ≤ M → 0 ≤ M.map w

/-- Kirchberg's lifting property: every u.c.p. map into a quotient `Q` of a C*-algebra `C`
lifts to a u.c.p. map into `C`. -/
def HasLP (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (C : Type u) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (Q : Type u) [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    (q : C →⋆ₐ[ℂ] Q), Function.Surjective q →
    ∀ φ : A →CP Q, φ 1 = 1 →
      ∃ ψ : A →CP C, ψ 1 = 1 ∧ ∀ a, q (ψ a) = φ a

/-- Kirchberg's local lifting property: every u.c.p. map into a quotient `Q` of a C*-algebra
`C` is locally liftable, i.e. its restriction to any finite dimensional operator system
`E` has a u.c.p. lift from `E` into `C`. -/
def HasLLP (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (C : Type u) [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (Q : Type u) [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    (q : C →⋆ₐ[ℂ] Q), Function.Surjective q →
    ∀ φ : A →CP Q, φ 1 = 1 →
      ∀ E : Submodule ℂ A, FiniteDimensional ℂ E → IsOperatorSystem E →
        ∃ w : A →ₗ[ℂ] C, IsUCPOn E w ∧ ∀ a ∈ E, q (w a) = φ a

/-- Kirchberg's conjecture D: every separable C*-algebra with the LLP has the LP. -/
theorem main : ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    TopologicalSpace.SeparableSpace A → HasLLP A → HasLP A := by
  sorry

end OMA.S_arxiv_2304_01667
