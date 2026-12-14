import Mathlib

/-!
# Local cohomology, the formal function theorem, and a relative form of Lichtenbaum's theorem

Asked by Akhil Mathew at https://mathoverflow.net/questions/52714.
Credit: @evnsnclr

For a separated morphism of finite type between noetherian schemes, if every
fiber has dimension at most n, the question asks whether the nth higher
direct image of every coherent module on the source is coherent on the target.

The sentence specifying a separated morphism of finite type between noetherian
schemes gives the scheme and morphism hypotheses. Finite type means locally of
finite type and quasi-compact. In the sentence bounding the fiber dimensions,
the fibers are the scheme-theoretic fibers over all points, and dimension is
Krull dimension, with the empty fiber of dimension bottom. The bound n is a
natural number including zero, as in Bhargav's comment about open immersions.

The sentence asking whether the nth higher direct image of a coherent sheaf
is coherent uses Zariski sheaves of modules. On a noetherian scheme, coherence
means quasi-coherence together with finite generation of sections as a module
over the ring of functions on each affine open
(https://stacks.math.columbia.edu/tag/01XY). The conclusion represents the
higher direct image by the degree-n cohomology sheaf of the direct image of an
injective resolution (https://stacks.math.columbia.edu/tag/01DZ). The resolution
is quantified in the conclusion. Resolutions of a module sheaf exist and yield
isomorphic cohomology sheaves.

Not stated here: the separate questions about formal functions and dimensional
vanishing for local cohomology, since this states the relative finiteness claim.
The affine formulation describes the same claim locally on the target.

As a control, over the field of two elements take the punctured affine plane
with the structure sheaf and n = 1. In the two-open Cech quotient, Laurent
monomials with both exponents strictly negative survive. Enumeration in
exponent boxes [-b,b] squared for b = 1, 2, 3 gave quotient dimensions 1, 4, 9,
agreeing with the predicted b squared. The inclusion has empty or point fibers
and realizes the punctured-spectrum obstruction in Bhargav's comment
(https://mathoverflow.net/questions/52714#comment171533_52714).
-/

namespace OMA.S_mo_52714

open CategoryTheory AlgebraicGeometry

universe u

/-- Coherence of a module sheaf on a noetherian scheme. -/
def Coherent {X : Scheme.{u}} (F : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F ∧
    ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)

/-- The nth higher direct image as computed from an injective resolution. -/
noncomputable def higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : X.Modules} (I : InjectiveResolution F) (n : ℕ) : Y.Modules :=
  (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    I.cocomplex).homology n

theorem main :
    ∀ {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
      (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
      (n : ℕ),
    (∀ y : Y, topologicalKrullDim (f.fiber y : Type u) ≤ (n : WithBot ℕ∞)) →
    ∀ F : X.Modules, Coherent F →
    ∃ I : InjectiveResolution F, Coherent (higherDirectImage f I n) := by
  sorry

end OMA.S_mo_52714

