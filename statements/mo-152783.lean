import Mathlib

/-!
# Induction map in equivariant K-theory

Source: https://mathoverflow.net/questions/152783
Asker: user44651
Credit: @evnsnclr

For a space with a Z/2 action, does induction send the class of a bundle E
to the equivariant class of the Whitney sum of E and its pullback along τ?

The action in the first sentence is encoded by a homeomorphism τ of square
one. The question identifies τ as the involution and asks for a Z/2-bundle.
On the Whitney sum we use the canonical action exchanging the two summands
over τ, with the identification coming from τ squared being the identity.
The two coordinates over x take values in E over x and E over τ x. Their
map into the product of the two total spaces carries the Whitney sum topology.

The ordinary bundle E in K(X) and the equivariant bundle in K_{Z/2}(X)
are read in the usual unreduced degree-zero complex vector bundle convention.
The bundle charts allow locally constant ranks. The theorem states the
formula on the classes of actual bundles, as in the question. The target
is the Grothendieck group presented by bundle generators, equivariant
isomorphisms, and Whitney sum relations.

The finite-index induction named in the first paragraph is modeled by
bundle coinduction from the trivial subgroup, as in May et al.,
Equivariant Homotopy and Cohomology Theory, Chapter XIV, Section 1
(https://ncatlab.org/nlab/files/MayEtAlEquivariant96.pdf#page=181).
We specify it by the right adjoint property of coinduction, with evaluation
at the identity as counit. This characterizes the induced representative
up to equivariant isomorphism. The theorem uses representatives of the
induction and of the displayed Whitney sum to state equality of their classes.

Over a point, the numerical checks for ranks zero through four give character
values (2n, 0) for the summand exchange, as for n copies of the regular
representation. On a free two-point orbit, for both ranks zero through four,
the fiber dimension is the sum of the ranks. The block swap was compared
with reindexing the two coinduction coordinates and checked to square to the
identity on all binary coordinate vectors.
-/

namespace OMA.S_mo_152783

open Topology

universe u v

variable {X : Type u} [TopologicalSpace X]

structure ComplexBundle (X : Type u) [TopologicalSpace X] where
  Fiber : X → Type v
  [fiberAdd : ∀ x, AddCommGroup (Fiber x)]
  [fiberModule : ∀ x, Module ℂ (Fiber x)]
  [totalTopology : TopologicalSpace (Sigma Fiber)]
  continuous_proj : Continuous (Sigma.fst : Sigma Fiber → X)
  locally_trivial : ∀ x : X, ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧
    ∃ e : ∀ y : U, Fiber y ≃ₗ[ℂ] (Fin n → ℂ),
      IsHomeomorph (fun p : {p : Sigma Fiber // p.1 ∈ U} =>
        ((⟨p.val.1, p.property⟩, e ⟨p.val.1, p.property⟩ p.val.2) : U × (Fin n → ℂ)))

instance (E : ComplexBundle.{u,v} X) (x : X) : AddCommGroup (E.Fiber x) :=
  E.fiberAdd x

instance (E : ComplexBundle.{u,v} X) (x : X) : Module ℂ (E.Fiber x) :=
  E.fiberModule x

instance (E : ComplexBundle.{u,v} X) : TopologicalSpace (Sigma E.Fiber) :=
  E.totalTopology

structure Involution (X : Type u) [TopologicalSpace X] where
  homeo : X ≃ₜ X
  square : Function.Involutive homeo

structure EquivariantBundle (τ : Involution X) where
  bundle : ComplexBundle.{u,v} X
  action : ∀ x : X, bundle.Fiber x ≃ₗ[ℂ] bundle.Fiber (τ.homeo x)
  continuous_action : Continuous
    (fun p : Sigma bundle.Fiber => (⟨τ.homeo p.1, action p.1 p.2⟩ : Sigma bundle.Fiber))
  involutive_action : Function.Involutive
    (fun p : Sigma bundle.Fiber => (⟨τ.homeo p.1, action p.1 p.2⟩ : Sigma bundle.Fiber))

def EquivariantBundle.act {τ : Involution X} (E : EquivariantBundle.{u,v} τ)
    (p : Sigma E.bundle.Fiber) : Sigma E.bundle.Fiber :=
  ⟨τ.homeo p.1, E.action p.1 p.2⟩

structure BundleHom (E F : ComplexBundle.{u,v} X) where
  fiberMap : ∀ x : X, E.Fiber x →ₗ[ℂ] F.Fiber x
  continuous_total : Continuous
    (fun p : Sigma E.Fiber => (⟨p.1, fiberMap p.1 p.2⟩ : Sigma F.Fiber))

def BundleHom.total {E F : ComplexBundle.{u,v} X} (f : BundleHom E F)
    (p : Sigma E.Fiber) : Sigma F.Fiber :=
  ⟨p.1, f.fiberMap p.1 p.2⟩

def Intertwines {τ : Involution X} {E F : EquivariantBundle.{u,v} τ}
    (f : BundleHom E.bundle F.bundle) : Prop :=
  ∀ p, f.total (E.act p) = F.act (f.total p)

/-- The universal property of coinduction along the trivial subgroup inclusion. -/
def IsCoinduced {τ : Involution X} (E : ComplexBundle.{u,v} X)
    (I : EquivariantBundle.{u,v} τ) : Prop :=
  ∃ ev : BundleHom I.bundle E,
    ∀ (F : EquivariantBundle.{u,v} τ) (f : BundleHom F.bundle E),
      ∃! g : BundleHom F.bundle I.bundle,
        Intertwines (E := F) (F := I) g ∧ ∀ p, ev.total (g.total p) = f.total p

/-- Coordinates for the Whitney sum of E and the pullback of F along g. -/
structure SumCoordinates (S E F : ComplexBundle.{u,v} X) (g : X → X) where
  fiberEquiv : ∀ x : X, S.Fiber x ≃ₗ[ℂ] (E.Fiber x × F.Fiber (g x))
  embedding : IsEmbedding (fun p : Sigma S.Fiber =>
    ((⟨p.1, (fiberEquiv p.1 p.2).1⟩ : Sigma E.Fiber),
      (⟨g p.1, (fiberEquiv p.1 p.2).2⟩ : Sigma F.Fiber)))

def SumCoordinates.total {S E F : ComplexBundle.{u,v} X} {g : X → X}
    (e : SumCoordinates S E F g) (p : Sigma S.Fiber) : Sigma E.Fiber × Sigma F.Fiber :=
  (⟨p.1, (e.fiberEquiv p.1 p.2).1⟩, ⟨g p.1, (e.fiberEquiv p.1 p.2).2⟩)

def IsSwapSum {τ : Involution X} (E : ComplexBundle.{u,v} X)
    (S : EquivariantBundle.{u,v} τ) : Prop :=
  ∃ e : SumCoordinates S.bundle E E τ.homeo,
    ∀ p, e.total (S.act p) = (e.total p).swap

def IsEquivariantSum {τ : Involution X}
    (S E F : EquivariantBundle.{u,v} τ) : Prop :=
  ∃ e : SumCoordinates S.bundle E.bundle F.bundle id,
    ∀ p, e.total (S.act p) = (E.act (e.total p).1, F.act (e.total p).2)

def IsEquivariantIso {τ : Involution X} (E F : EquivariantBundle.{u,v} τ) : Prop :=
  ∃ f : BundleHom E.bundle F.bundle, Intertwines (E := E) (F := F) f ∧ IsHomeomorph f.total ∧
    ∀ x, Function.Bijective (f.fiberMap x)

def equivariantRelations (τ : Involution X) :
    AddSubgroup (FreeAbelianGroup (EquivariantBundle.{u,v} τ)) :=
  AddSubgroup.closure { r |
    (∃ E F, IsEquivariantIso E F ∧ r = FreeAbelianGroup.of E - FreeAbelianGroup.of F) ∨
    (∃ S E F, IsEquivariantSum S E F ∧
      r = FreeAbelianGroup.of S - (FreeAbelianGroup.of E + FreeAbelianGroup.of F)) }

abbrev EquivariantK (τ : Involution X) :=
  FreeAbelianGroup (EquivariantBundle.{u,v} τ) ⧸ equivariantRelations τ

def bundleClass {τ : Involution X} (E : EquivariantBundle.{u,v} τ) :
    EquivariantK.{u,v} τ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of E)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (τ : Involution X) (E : ComplexBundle.{u,v} X),
      ∃ I S : EquivariantBundle.{u,v} τ,
        IsCoinduced E I ∧ IsSwapSum E S ∧ bundleClass I = bundleClass S := by
  sorry

end OMA.S_mo_152783
