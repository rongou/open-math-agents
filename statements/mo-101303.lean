import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Unitary Representations of $GL_2(\mathbb{Q}_p)$

Source: https://mathoverflow.net/questions/101303

For each prime $p$, the statement asks whether forgetting the invariant Hermitian
form and taking Hilbert completion both give bijections on the stated classes of
representations. Smoothness means that each vector has an open stabilizer. The
Hilbert representations have bounded operators and continuous orbit maps, and
irreducibility there concerns closed invariant subspaces. The Hilbert action is
allowed to be nonunitary, as in the definition of $S_3$.

The graphs of the two maps are expressed on representatives. A completion is
specified by an equivariant linear isometry with dense range in a Hilbert space.
Its class is taken up to bounded invertible complex-linear intertwining.
-/

namespace OMA.S_mo_101303

universe u

abbrev G (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

variable {p : ℕ} [Fact p.Prime]

def IsSmooth {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G p) V) : Prop :=
  ∀ v, IsOpen {g | ρ g v = v}

structure SmoothRep (p : ℕ) [Fact p.Prime] where
  V : Type u
  [addGroup : AddCommGroup V]
  [complexModule : Module ℂ V]
  act : Representation ℂ (G p) V
  smooth : IsSmooth act
  irreducible : act.IsIrreducible

instance (A : SmoothRep p) : AddCommGroup A.V := A.addGroup
instance (A : SmoothRep p) : Module ℂ A.V := A.complexModule

structure InnerRep (p : ℕ) [Fact p.Prime] where
  V : Type u
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  act : Representation ℂ (G p) V

instance (A : InnerRep p) : NormedAddCommGroup A.V := A.normed
instance (A : InnerRep p) : InnerProductSpace ℂ A.V := A.inner

structure UnitarySmoothRep (p : ℕ) [Fact p.Prime] extends InnerRep.{u} p where
  smooth : IsSmooth toInnerRep.act
  irreducible : toInnerRep.act.IsIrreducible
  unitary : ∀ g x, ‖toInnerRep.act g x‖ = ‖x‖

def UnitarySmoothRep.forget (A : UnitarySmoothRep p) : SmoothRep p where
  V := A.toInnerRep.V
  act := A.toInnerRep.act
  smooth := A.smooth
  irreducible := A.irreducible

structure HilbertRep (p : ℕ) [Fact p.Prime] extends InnerRep.{u} p where
  complete : CompleteSpace toInnerRep.V
  nontrivial : Nontrivial toInnerRep.V
  bounded : ∀ g, Continuous (toInnerRep.act g)
  orbit_continuous : ∀ x, Continuous fun g => toInnerRep.act g x
  irreducible : ∀ W : Subrepresentation toInnerRep.act,
    IsClosed (W : Set toInnerRep.V) → W = ⊥ ∨ W = ⊤

def AlgebraicEquiv (A B : SmoothRep p) : Prop :=
  ∃ e : A.V ≃ₗ[ℂ] B.V, ∀ g x, e (A.act g x) = B.act g (e x)

def UnitaryEquiv (A B : UnitarySmoothRep p) : Prop :=
  ∃ e : A.toInnerRep.V ≃ₗᵢ[ℂ] B.toInnerRep.V,
    ∀ g x, e (A.toInnerRep.act g x) = B.toInnerRep.act g (e x)

def BoundedEquiv (A B : HilbertRep p) : Prop :=
  ∃ e : A.toInnerRep.V ≃L[ℂ] B.toInnerRep.V,
    ∀ g x, e (A.toInnerRep.act g x) = B.toInnerRep.act g (e x)

abbrev UnitarizableSmoothRep (p : ℕ) [Fact p.Prime] :=
  { A : SmoothRep.{u} p // ∃ B : UnitarySmoothRep.{u} p, AlgebraicEquiv B.forget A }

def ForgetGraph (A : UnitarySmoothRep.{u} p) (B : UnitarizableSmoothRep.{u} p) : Prop :=
  AlgebraicEquiv A.forget B.val

def CompletesTo (A : UnitarySmoothRep p) (B : HilbertRep p) : Prop :=
  ∃ j : A.toInnerRep.V →ₗᵢ[ℂ] B.toInnerRep.V,
    DenseRange j ∧ ∀ g x, j (A.toInnerRep.act g x) = B.toInnerRep.act g (j x)

def CompletionGraph (A : UnitarySmoothRep.{u} p) (B : HilbertRep.{u} p) : Prop :=
  ∃ K : HilbertRep.{u} p, CompletesTo A K ∧ BoundedEquiv K B

/-- The graph is total and surjective, and two graph pairs represent the same
source class exactly when they represent the same target class. -/
def BijectionOnClasses {α β : Type*} (sourceEquiv : α → α → Prop)
    (targetEquiv : β → β → Prop) (graph : α → β → Prop) : Prop :=
  (∀ a, ∃ b, graph a b) ∧
  (∀ b, ∃ a, graph a b) ∧
  (∀ a a' b b', graph a b → graph a' b' →
    (sourceEquiv a a' ↔ targetEquiv b b'))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      BijectionOnClasses (UnitaryEquiv (p := p))
          (fun a b : UnitarizableSmoothRep.{u} p => AlgebraicEquiv a.val b.val) ForgetGraph ∧
      BijectionOnClasses (UnitaryEquiv (p := p)) (BoundedEquiv (p := p)) CompletionGraph.{u} := by
  sorry

end OMA.S_mo_101303
