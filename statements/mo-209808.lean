import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.Logic.Relation

/-!
# Lascar strong types when there is a smallest model containing the parameters

Source: https://mathoverflow.net/questions/209808 (question body and its comments).
Credit: @yhay81

The question defines the Lascar graph over a set `A` of a model: there is an arc between `a`
and `b` when `a ≡_N b` for some elementary submodel `N` with `A ⊆ N`; the Lascar strong type of
`a` is its connected component. The question says in parentheses that these types are trivially
type-definable in models of full induction, and Emil Jeřábek's comment explains why: full
induction gives definable Skolem functions, so the model `N` can be fixed as the Skolem hull of
`A`, which is the smallest elementary submodel containing `A`.

This file states that argument. Conventions and the Mathlib notions used:

* the structure `M` is any `L`-structure (the source works in a saturated model; saturation is
  not used by the argument and is not assumed here); elementary submodels are
  `L.ElementarySubstructure M`;
* `a ≡_B b` (`SameTypeOver B a b`) means that `a` and `b` satisfy the same formulas with
  parameters from `B`: for every formula `φ(x, y₁, …, yₖ)` and parameters `c₁, …, cₖ ∈ B`,
  `M ⊨ φ(a, c)` iff `M ⊨ φ(b, c)`;
* the hypothesis that `M₀` is the smallest elementary submodel containing `A` replaces the
  existence of definable Skolem functions (the comment's use of them is exactly this).

Claim: the connected components of the Lascar graph over `A` (the equivalence relation it
generates) are exactly the classes of `≡_{M₀}`, a relation given by a set of formulas over `M₀`
(so the Lascar strong types are type-definable), and any two points of one component are joined
by a single arc (every component has diameter at most 1).

Not stated here: the actual question, whether Lascar strong types are type-definable in models of
fragments of arithmetic, nor the derivation of a smallest elementary submodel from full induction.
-/

namespace OMA.S_mo_209808

open FirstOrder FirstOrder.Language

variable {L : Language} {M : Type*} [L.Structure M]

/-- `a ≡_B b`: `a` and `b` satisfy the same formulas with parameters from `B`. -/
def SameTypeOver (B : Set M) (a b : M) : Prop :=
  ∀ (k : ℕ) (φ : L.Formula (Fin (k + 1))) (c : Fin k → B),
    φ.Realize (Fin.cons a fun i => (c i : M)) ↔ φ.Realize (Fin.cons b fun i => (c i : M))

/-- The arcs of the Lascar graph over `A`: `a ≡_N b` for some elementary submodel `N ⊇ A`. -/
def LascarArc (A : Set M) (a b : M) : Prop :=
  ∃ N : L.ElementarySubstructure M, A ⊆ (N : Set M) ∧ SameTypeOver (L := L) (N : Set M) a b

/-- If `M₀` is the smallest elementary submodel containing `A`, the Lascar strong types over `A`
are the classes of `≡_{M₀}`, and each of them has diameter at most 1 in the Lascar graph. -/
theorem main :
    ∀ (A : Set M) (M₀ : L.ElementarySubstructure M), A ⊆ (M₀ : Set M) →
      (∀ N : L.ElementarySubstructure M, A ⊆ (N : Set M) → (M₀ : Set M) ⊆ (N : Set M)) →
        (∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b ↔
            SameTypeOver (L := L) (M₀ : Set M) a b) ∧
          ∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b ↔ LascarArc (L := L) A a b := by
  sorry

end OMA.S_mo_209808
