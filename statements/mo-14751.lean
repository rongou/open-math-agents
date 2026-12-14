import Mathlib

/-!
# Pole of a function in a diagonal embedding of a normal affine variety

Source: https://mathoverflow.net/questions/14751
Asked by pinaki.
Credit: @evnsnclr

If a regular function on a normal affine variety has a pole on each boundary
component in both complete normal compactifications, must it have a pole on
each boundary component of the diagonal closure when that closure is normal?

The opening sentence uses algebraic varieties. We use the classical convention
of integral separated schemes of finite type over a common algebraically closed
field. Affineness gives separatedness and quasi-compactness for X over the field,
so local finite type suffices there. Complete means proper over that same field.
Dimension is Krull dimension, with n ranging over the natural numbers.
The dense open inclusions in the opening sentence are dominant open immersions
over the field. Normality means the local rings are integrally closed domains.

In the diagonal-closure sentence the product is over the common field.
The scheme-theoretic image of the diagonal of the integral variety X is its
reduced closed closure, and its map from X is the induced open inclusion.
A regular function is a global section of the structure sheaf. In the pole
conditions, a pole along an irreducible boundary component means failure to
extend regularly to any neighborhood of its generic point. At a boundary
divisor this is exactly negative order. The boundary components are taken in
the full complement of the open image, with codimension one as in the question
following from the affineness of X.

Not stated here: the surface and toric assertions in the final paragraph are
background remarks. The theorem is the general implication the question asks.

As a control, computed Laurent exponent minima in the coordinates (a,b,c)
and (a,b,d), with d = abc, on the dense three-dimensional torus in two
copies of (P¹)³. For f = ab + 1/(ab) + c + 1/c the six coordinate boundary
orders in each compactification are all −1. The graph closure is the
homogenized equation d = abc in (P¹)⁴, with a,b shared by both copies.
The 16 affine charts have a binomial with disjoint square-free monomials.
The Jacobian criterion gives an isolated singularity in each of the six
charts of type xy = zw and smoothness on the other charts. The hypersurface
is therefore normal by Serre's criterion. The divisor a = 0, b = ∞ on the
graph has generic c,d invertible. All four Laurent monomials have order 0
there, and substituting ab = d/c gives a regular extension at that point.
-/

namespace OMA.S_mo_14751

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- Every local ring of the scheme is an integrally closed domain. -/
def Normal (Y : Scheme.{u}) : Prop :=
  ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)

/-- A global section on X extends to a neighborhood of y along j. -/
def ExtendsAt {X Y : Scheme.{u}} (j : X ⟶ Y) (f : Γ(X, ⊤)) (y : Y) : Prop :=
  ∃ U : Y.Opens, y ∈ U ∧ ∃ g : Γ(Y, U),
    (j.app U).hom g =
      (X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op).hom f

/-- The function has a pole at the generic point of every irreducible boundary component. -/
def PolesOnBoundary {X Y : Scheme.{u}} (j : X ⟶ Y) (f : Γ(X, ⊤)) : Prop :=
  ∀ (D : Set Y) (y : Y),
    Maximal (fun C : Set Y ↦ IsIrreducible C ∧ C ⊆ (Set.range (fun x : X ↦ j x))ᶜ) D →
    IsGenericPoint y D → ¬ ExtendsAt j f y

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (n : ℕ) (X Y₁ Y₂ : Scheme.{u})
    (s : X ⟶ Spec (CommRingCat.of k))
    (s₁ : Y₁ ⟶ Spec (CommRingCat.of k))
    (s₂ : Y₂ ⟶ Spec (CommRingCat.of k))
    [IsAffine X] [IsIntegral X] [LocallyOfFiniteType s]
    [IsIntegral Y₁] [IsIntegral Y₂] [IsProper s₁] [IsProper s₂]
    (hn : topologicalKrullDim X = n)
    (hX : Normal X) (hY₁ : Normal Y₁) (hY₂ : Normal Y₂)
    (j₁ : X ⟶ Y₁) (j₂ : X ⟶ Y₂)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] [IsDominant j₁] [IsDominant j₂]
    (w₁ : j₁ ≫ s₁ = s) (w₂ : j₂ ≫ s₂ = s)
    (f : Γ(X, ⊤))
    (p₁ : PolesOnBoundary j₁ f) (p₂ : PolesOnBoundary j₂ f),
    let diagonal := pullback.lift j₁ j₂ (w₁.trans w₂.symm)
    Normal diagonal.image → PolesOnBoundary diagonal.toImage f := by
  sorry

end OMA.S_mo_14751
