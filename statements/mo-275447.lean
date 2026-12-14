import Mathlib

/-!
# Satake Diagram determines Involution

Source https://mathoverflow.net/questions/275447, asked by freeRmodule.

Two involutions of a finite-dimensional semisimple complex Lie algebra with isomorphic
Satake diagrams are conjugate by a complex Lie algebra automorphism.

The reference to a semisimple complex Lie algebra uses the finite-dimensional convention
implicit in the choice of a Cartan subalgebra, a Borel and a finite Dynkin diagram.
The clarification in the edit requires the involutions to have order exactly two.
The asker's comment at https://mathoverflow.net/questions/275447#comment680705_275447
specifies conjugacy in the full automorphism group.

The paragraph defining the Satake diagram calls the torus a maximal abelian subspace
of semisimple elements in the minus-one eigenspace. Semisimplicity of an element means
semisimplicity of its adjoint operator. The torus is maximal in the ambient eigenspace,
and the chosen Cartan contains it. The same paragraph chooses the Borel by perturbing
a regular choice for the restricted roots. In terms of the base of simple roots of the
Borel, all simple roots with nonzero restriction must be positive on one torus element.
The real part of evaluation encodes the real functional used for the sign on complex roots.
Every root has simple-root coefficients of one sign, so these strict inequalities give
regularity for the nonzero restricted roots. A sufficiently small perturbation can make
the remaining simple roots positive because the simple roots are a basis.
In the arrow sentence the indices are read as the two distinct nodes whose restrictions
are equal and nonzero. Preserving all Cartan integers preserves the Dynkin bonds and
their directions. Diagram isomorphism also preserves black nodes and these Satake arrows.
Existence of a matching pair of choices expresses sameness of the resulting diagrams,
which the question says are well-defined.

Numerical matrix checks compared explicit conjugate involutions and the decorations of
their adapted bases. In A₁ both diagrams had one white node. In A₃ both had a black
middle node and an arrow between the two white ends. In A₁ × A₁ the factor flip and
the product of two nonidentity involutions had the same underlying Dynkin diagram, with
an arrow only for the flip. Their fixed subalgebras had dimensions three and two.

The finite-type case of Kolb, Theorem 2.7, gives the conjugacy result via admissible pairs.
See https://arxiv.org/pdf/1207.6036#page=11.

Not stated here: the question in the comments about complex-antilinear involutions
concerns a different class of involutions.
-/

namespace OMA.S_mo_275447

open LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

def IsInvolution (θ : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  θ ≠ 1 ∧ Function.Involutive θ

def IsToralInMinusEigenspace (θ : L ≃ₗ⁅ℂ⁆ L) (A : Submodule ℂ L) : Prop :=
  (∀ x : A, θ x = -(x : L) ∧ (ad ℂ L (x : L)).IsSemisimple) ∧
  ∀ x y : A, ⁅(x : L), (y : L)⁆ = 0

structure SatakeData [FiniteDimensional ℂ L] [IsSemisimple ℂ L]
    (θ : L ≃ₗ⁅ℂ⁆ L) where
  cartan : LieSubalgebra ℂ L
  [isCartan : cartan.IsCartanSubalgebra]
  torus : Submodule ℂ cartan
  toral : IsToralInMinusEigenspace θ (torus.map cartan.toSubmodule.subtype)
  maximal : ∀ B : Submodule ℂ L, IsToralInMinusEigenspace θ B →
    torus.map cartan.toSubmodule.subtype ≤ B → B ≤ torus.map cartan.toSubmodule.subtype
  base : (IsKilling.rootSystem cartan).Base
  compatible : ∃ x : torus, ∀ i : base.support,
    (∃ y : torus, (IsKilling.rootSystem cartan).root i y ≠ 0) →
      0 < ((IsKilling.rootSystem cartan).root i x).re

variable [FiniteDimensional ℂ L] [IsSemisimple ℂ L] {θ τ : L ≃ₗ⁅ℂ⁆ L}

noncomputable def SatakeData.restrictedRoot (d : SatakeData θ) (i : d.base.support) :
    Module.Dual ℂ d.torus := by
  letI := d.isCartan
  exact ((IsKilling.rootSystem d.cartan).root i).comp d.torus.subtype

def SatakeData.arrow (d : SatakeData θ) (i j : d.base.support) : Prop :=
  i ≠ j ∧ d.restrictedRoot i ≠ 0 ∧ d.restrictedRoot i = d.restrictedRoot j

def SameSatakeDiagram (θ τ : L ≃ₗ⁅ℂ⁆ L) : Prop := by
  refine ∃ d : SatakeData θ, ∃ e : SatakeData τ, ?_
  letI := d.isCartan
  letI := e.isCartan
  exact ∃ f : d.base.support ≃ e.base.support,
    (∀ i j : d.base.support, (IsKilling.rootSystem d.cartan).pairing i j =
      (IsKilling.rootSystem e.cartan).pairing (f i) (f j)) ∧
    (∀ i : d.base.support, d.restrictedRoot i = 0 ↔ e.restrictedRoot (f i) = 0) ∧
    ∀ i j : d.base.support, d.arrow i j ↔ e.arrow (f i) (f j)

theorem main :
    ∀ θ τ : L ≃ₗ⁅ℂ⁆ L, IsInvolution θ → IsInvolution τ → SameSatakeDiagram θ τ →
      ∃ σ : L ≃ₗ⁅ℂ⁆ L, τ = (σ.symm.trans θ).trans σ := by
  sorry

end OMA.S_mo_275447
