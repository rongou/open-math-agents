import Mathlib

/-!
# Ample divisors on projective surfaces

MathOverflow question by pinaki, https://mathoverflow.net/questions/78305.

Is the complement of a nonempty affine open subset of a projective surface
the support of an effective ample Cartier divisor on that surface?

The question asks about general projective surfaces in the context of
algebraic varieties. A surface here is integral and has Krull dimension two.
The question leaves the base field unspecified, so the statement quantifies
over fields. Projective means admitting a closed immersion over that field
into finite-dimensional projective space. The affine open is taken to be
nonempty, as in the affine-open boundary problem in the question. In
particular, the open in the cone example discussed by the asker is the
complement of a single ruling line.

The Cartier convention follows the question’s explicit use of effective
ample Cartier divisors in its description of the curve and blow-up cases.
The support condition uses a hyperplane in a possibly different projective
embedding. A sufficiently large positive multiple of an ample Cartier
divisor is very ample and has the same support. The corresponding
nonzero section can be chosen as the first coordinate of the embedding.
Conversely, a hyperplane meeting the surface in a proper closed subset
cuts out an effective Cartier divisor on the integral surface. Its
associated invertible sheaf is very ample.
See https://stacks.math.columbia.edu/tag/01VS and
https://stacks.math.columbia.edu/tag/0C4S.

Controls. Enumerating the seven points of the projective plane over
the field of two elements gives the three points on the first coordinate
line and the four points of its usual affine chart. Over the field of
three elements, the complement of the four points on the conic
X₀X₁ = X₂² consists of the nine points in the first chart of the
quadratic Veronese embedding with first coordinate X₀X₁ − X₂².
In the cone example in the discussion, no positive multiple of the
ruling line is Cartier, which rules out a hyperplane witness.

Not stated here: the follow-up about rational surfaces, which asks about
a separate restricted class.
-/

namespace OMA.S_mo_78305

open AlgebraicGeometry CategoryTheory

universe u

noncomputable local instance (K : Type u) [Field K] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace (K : Type u) [Field K] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)

noncomputable def projectiveSpaceToBase (K : Type u) [Field K] (n : ℕ) :
    projectiveSpace K n ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).comp
        MvPolynomial.C))

noncomputable def firstCoordinateOpen (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)
    (MvPolynomial.X (0 : Fin (n + 1)))

structure ProjectiveEmbedding (K : Type u) [Field K] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of K)) where
  n : ℕ
  ι : X ⟶ projectiveSpace K n
  closed : IsClosedImmersion ι
  overBase : ι ≫ projectiveSpaceToBase K n = p

def IsSupportOfEffectiveAmpleDivisor {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of K)) (Z : Set X) : Prop :=
  Z ≠ Set.univ ∧
    ∃ e : ProjectiveEmbedding K X p, Z = (e.ι ⁻¹' (firstCoordinateOpen K e.n : Set _))ᶜ

theorem main :
    ∀ (K : Type u) [Field K] (X : Scheme.{u}) [IsIntegral X]
      (p : X ⟶ Spec (CommRingCat.of K)),
      Nonempty (ProjectiveEmbedding K X p) →
      topologicalKrullDim X = 2 →
      ∀ U : X.Opens, (U : Set X).Nonempty → IsAffineOpen U →
        IsSupportOfEffectiveAmpleDivisor p (U : Set X)ᶜ := by
  sorry

end OMA.S_mo_78305
