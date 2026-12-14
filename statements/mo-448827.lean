import Mathlib

namespace OMA.S_mo_448827

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable abbrev Base : Scheme := Spec (CommRingCat.of ℂ)

abbrev ComplexScheme := Over Base

noncomputable abbrev Gm : ComplexScheme :=
  (Spec (CommRingCat.of (LaurentPolynomial ℂ))).asOver Base

noncomputable abbrev AffineLine : ComplexScheme :=
  (Spec (CommRingCat.of (AddMonoidAlgebra ℂ ℕ))).asOver Base

noncomputable def unitsInLine : Gm ⟶ AffineLine :=
  (Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ Int.ofNatHom).toRingHom)).asOver Base

noncomputable def projectiveSpace (n : ℕ) : ComplexScheme := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  exact Over.mk (Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading 0))))

def Projective (X : ComplexScheme) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace n), IsClosedImmersion i.left

noncomputable def atOne (T : ComplexScheme) : T ⟶ AffineLine ⊗ T :=
  lift (toUnit T ≫ η[Gm] ≫ unitsInLine) (𝟙 T)

noncomputable def scalarOnProduct (T : ComplexScheme) :
    Gm ⊗ (AffineLine ⊗ T) ⟶ AffineLine ⊗ T :=
  lift
    (lift (fst _ _ ≫ unitsInLine) (snd _ _ ≫ fst _ _) ≫ μ[AffineLine])
    (snd _ _ ≫ snd _ _)

def IsEquivariant {X T : ComplexScheme} (act : ModObj Gm X)
    (f : AffineLine ⊗ T ⟶ X) : Prop :=
  scalarOnProduct T ≫ f = (Gm ◁ f) ≫ act.smul

def RepresentsExtensions {X Y : ComplexScheme} (act : ModObj Gm X)
    (p : Y ⟶ X) : Prop :=
  ∃ U : AffineLine ⊗ Y ⟶ X,
    IsEquivariant act U ∧ atOne Y ≫ U = p ∧
    ∀ (T : ComplexScheme) (t : T ⟶ X) (f : AffineLine ⊗ T ⟶ X),
      IsEquivariant act f → atOne T ≫ f = t →
      ∃! g : T ⟶ Y, g ≫ p = t ∧ (AffineLine ◁ g) ≫ U = f

/--
Białynicki-Birula decomposition for projective schemes.
Source: https://mathoverflow.net/questions/448827, asked by Yikun Qiao.

For every projective complex scheme with an algebraic multiplicative-group action,
does a stratification by locally closed subschemes represent the functor of
equivariant extensions from the slice at 1 to the affine line times the test scheme?

The sentence `Let X be a projective k-scheme` uses projectivity over Spec ℂ,
encoded by a closed immersion into projective space over ℂ. The sentence
`Let 𝔾ₘ act on X` uses the group scheme of Laurent polynomials and its standard
multiplication. In the sentence about scalar multiplication and the trivial
action on T, the affine line is Spec ℂ[ℕ] with its multiplicative monoid
structure. The inclusion of units comes from ℕ → ℤ. The source action
multiplies the affine line coordinate and fixes the test scheme coordinate.
The slice at 1 is given by the multiplicative unit. The sentence defining F uses all schemes over X as
test objects. Such an object gives a complex scheme T and a morphism t over ℂ.
The universal extension U gives the representing bijection by pullback in T.

In `a stratification of locally closed subschemes`, each map is a locally
closed immersion and their images partition the underlying points of X.
The disjoint union is taken in schemes over ℂ.

As a check, for a trivial action the proposed universal map is the projection
from the affine line times X to X. For the nontrivial nodal-curve action in
Halpern-Leistner, Remark 1.4.4, the attractor is a connected affine line and
evaluation at 1 fails to be an immersion at the node.
https://pi.math.cornell.edu/~danielhl/theta_stability_2022_02_02_wide.pdf
A finite-field tangent check in the local model uv = 0 over 𝔽₅ found 25
tangent vectors at the node and 5 in the image from the attracting branch.
At the scalar 2 the two tangent directions have factors 2 and 3, respectively.

Not stated here: the open stratum, the complementary closed subscheme and its
ideal or functor of points, and the questions about the linearized ample line
bundle construction. These are follow-ups to the representability question.
-/
theorem main :
    ∀ (X : ComplexScheme), Projective X → ∀ (act : ModObj Gm X),
    ∃ (I : Type) (Y : I → ComplexScheme) (i : ∀ j, Y j ⟶ X),
      (∀ j, IsImmersion (i j).left) ∧
      (∀ x : X.left, ∃! j, x ∈ Set.range ((i j).left)) ∧
      RepresentsExtensions act (Sigma.desc i) := by
  sorry

end OMA.S_mo_448827
