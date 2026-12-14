import Mathlib

/-!
# A finite-diagram characterization of Goodwillie convergence

Source: https://mathoverflow.net/questions/266315 (Tim Campion)
Credit: @Eloitor

The question asks, in particular, for a characterization of analytic functors
from spaces to spaces, in the sense of convergence of the Taylor tower.
We state a pointwise answer from Robin Stoll, *Functor calculus via non-cubes*,
Higher Structures 8(2), 2024, Theorem 7.18 and Remark 7.19.
https://higher-structures.math.cas.cz/api/files/issues/Vol8Iss2/Stoll#page=46

The analogy with species in the last edit is the use of left Kan extensions
from finite data. Here the finite data specify a class of diagrams to test.
For each finite non-inane full shape A ⊆ P, approximate F universally by a
functor sending left Kan extensions along A ⊆ P to limit cones. The criterion
is that evaluation of this entire diagram of approximations at X recovers
F(X) by a limit. The left side uses just the ordinary Goodwillie tower.
No connectivity bound or preservation of filtered colimits is assumed of F.
The question's suggested analogy does not identify Goodwillie analyticity
with Joyal analyticity.

We use the homotopy coherent nerve of the simplicial category of Kan complexes
as the infinity-category of spaces. Diagrams, including cones and natural
transformations, are simplicial maps. In particular all limits below are
infinity-categorical.
-/

namespace OMA.S_mo_266315

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed

universe u v

noncomputable section

def Spaces : SSet.{u + 1} :=
  SimplicialNerve (ObjectProperty.FullSubcategory
    (SSet.KanComplex : ObjectProperty SSet.{u}))

def diagramEquiv (K C : SSet.{v}) : (K ⟶ C) ≃ ((ihom K).obj C) _⦋0⦌ :=
  curryHomEquiv'.trans (SSet.unitHomEquiv _)

/-- Test for an initial (respectively terminal) object in a full subcategory
of the fiber of restriction along i. A boundary whose first (respectively
last) vertex is the given diagram must fill in the same fiber in every
positive dimension. All vertices must satisfy the admissibility condition. -/
def Universal {J K C : SSet.{v}} (i : J ⟶ K) (D : K ⟶ C)
    (allowed : (K ⟶ C) → Prop) (initial : Bool) : Prop :=
  allowed D ∧
  ∀ (n : ℕ) (b : (∂Δ[n + 1] : SSet) ⟶ (ihom K).obj C),
    b ≫ (pre i).app C = SSet.const (diagramEquiv J C (i ≫ D)) →
    (∀ x : (∂Δ[n + 1] : SSet) _⦋0⦌, allowed ((diagramEquiv K C).symm (b.app _ x))) →
    (∀ x : (∂Δ[n + 1] : SSet) _⦋0⦌,
      SSet.stdSimplex.obj₀Equiv x.val = (if initial then 0 else Fin.last (n + 1)) →
      b.app _ x = diagramEquiv K C D) →
    ∃ f : Δ[n + 1] ⟶ (ihom K).obj C, (∂Δ[n + 1]).ι ≫ f = b ∧
      f ≫ (pre i).app C = SSet.const (diagramEquiv J C (i ≫ D))

/-- The subdiagram on a subset of a poset. -/
def inclusion {P : Type v} [Preorder P] (A : Set P) : nerve A ⟶ nerve P :=
  nerveMap (show Monotone (fun x : A => x.val) from fun _ _ h => h).functor

/-- A diagram with a least index is a limit cone when it is terminal
among extensions of its restriction off that index. -/
def LimitCone {P : Type v} [Preorder P] [OrderBot P] {C : SSet.{v}}
    (D : nerve P ⟶ C) : Prop :=
  Universal (inclusion (fun p : P => p ≠ ⊥)) D (fun _ => True) false

/-- Excision for the full inclusion of A in P. A left Kan extension is
initial among extensions because the inclusion is fully faithful. -/
def Excisive {P : Type} [PartialOrder P] [OrderBot P] (A : Set P)
    {C : SSet.{v}} (F : C ⟶ C) : Prop :=
  ∀ D : nerve (ULift.{v} P) ⟶ C,
    Universal (inclusion (fun p : ULift.{v} P => p.down ∈ A)) D (fun _ => True) true →
    LimitCone (D ≫ F)

/-- Strongly cocartesian (n + 1)-cubes have generators in degrees zero and one. -/
def Polynomial (n : ℕ) (F : Spaces.{u} ⟶ Spaces.{u}) : Prop :=
  Excisive (fun s : Set (Fin (n + 1)) => s.Subsingleton) F

/-- Stoll's finite full shapes (Defs. 3.11 and 3.36), up to identifying the
domain with its image. In a finite poset a bottom and binary joins suffice
for arbitrary joins. Contractibility here is that of the nerve. -/
structure Shape where
  P : Type
  [finite : Finite P]
  [joins : SemilatticeSup P]
  [bottom : OrderBot P]
  generators : Set P
  zero_mem : ⊥ ∈ generators
  nonInane : ∀ s : P, s ≠ ⊥ → ∃ a ∈ generators, a ≠ ⊥ ∧ a ≤ s
  shape : ∀ s t : P, ∀ k ∈ generators, k ≤ t ⊔ s →
    ContractibleSpace (SSet.toTop.obj
      (nerve (Subtype (fun a : P => a ∈ generators ∧ a ≤ s ∧ k ≤ t ⊔ a))))

def Shape.test (s : Shape) {C : SSet.{v}} (F : C ⟶ C) : Prop :=
  letI := s.joins
  letI := s.bottom
  Excisive s.generators F

/-- Use the opposite of the excision preorder for the given functor category
(Stoll, Notation 7.3). There is an arrow from s to t if every t-excisive
functor is s-excisive. For spaces the argument of Theorem 7.18 still
applies with this order. For each shape, the degrees n for which its
excision condition implies n-excision form a nonempty upper set by
Theorem 5.27 and Corollary 4.6. Thus the relevant comma category is
a tail of the opposite natural numbers and has a terminal object. -/
abbrev graphOrder (C : SSet.{v}) : Preorder Shape :=
  Preorder.lift (fun s : Shape => OrderDual.toDual (Set.ofPred (fun F : C ⟶ C => s.test F)))

/-- The arrow out of F is initial among arrows out of F with an admissible
target. The source stays fixed on all higher simplices as well. -/
def Approximation {C : SSet.{v}} (good : (C ⟶ C) → Prop)
    (a : Δ[1] ⟶ (ihom C).obj C) : Prop :=
  Universal (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0)) a
    (fun e => good ((diagramEquiv C C).symm
      (e.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)))) true

/-- The added bottom is the cone point F of the coherent diagram.
Each leg exhibits the appropriate universal approximation. -/
def Expansion {I : Type 1} [Preorder I] {C : SSet.{u + 1}}
    (F : C ⟶ C) (good : I → (C ⟶ C) → Prop)
    (D : nerve (WithBot (ULift.{u + 1} I)) ⟶ (ihom C).obj C) : Prop :=
  D.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (⊥ : WithBot (ULift.{u + 1} I))) =
    diagramEquiv C C F ∧
  ∀ i : I, Approximation (good i)
    ((SSet.yonedaEquiv (n := ⦋1⦌)).symm (D.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁
      (homOfLE (bot_le : (⊥ : WithBot (ULift.{u + 1} I)) ≤ (ULift.up i : ULift.{u + 1} I))))))

/-- The canonical cone at X is limiting, so that F(X) is recovered. -/
def Recovered {I : Type 1} [Preorder I] {C : SSet.{u + 1}}
    (F : C ⟶ C) (X : C _⦋0⦌) (good : I → (C ⟶ C) → Prop) : Prop :=
  ∃ D : nerve (WithBot (ULift.{u + 1} I)) ⟶ (ihom C).obj C,
    Expansion F good D ∧
    LimitCone (CartesianMonoidalCategory.lift (SSet.const X) D ≫
      MonoidalClosed.uncurry (𝟙 ((ihom C).obj C)))

/-- Goodwillie convergence at X is equivalent to reconstruction at X from
the finite shape diagram. In particular this tests convergence on any
specified class of inputs by applying the equivalence at each input. -/
theorem main :
    ∀ (F : Spaces.{u} ⟶ Spaces.{u}) (X : Spaces.{u} _⦋0⦌),
      letI := graphOrder Spaces.{u}
      Recovered F X (fun n : ULift.{1} ℕᵒᵈ => Polynomial (OrderDual.ofDual n.down)) ↔
      Recovered F X (fun s : Shape => s.test) := by
  sorry

end

end OMA.S_mo_266315
