import Mathlib

namespace OMA.S_mo_249616

open CategoryTheory AlgebraicGeometry

/-- A variety over the complex numbers with structure map p. -/
def IsComplexVariety {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) : Prop :=
  IsIntegral X ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p

/-- A closed embedding over ℂ in projective space of some finite dimension. -/
def IsProjectiveOverC {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) : Prop :=
  ∃ n : ℕ,
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    ∃ e : X ⟶ Proj A, IsClosedImmersion e ∧
      e ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))) = p

/-- Over U the morphism is an isomorphism. Its inverse carries a dense open
of Y to a subset whose reduced closure in X' is the strict transform. -/
def IsStrictTransform {X Y X' Y' : Scheme.{0}} (i : Y ⟶ X) (π : X' ⟶ X)
    (j : Y' ⟶ X') : Prop :=
  IsClosedImmersion j ∧ IsIntegral Y' ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧
      Dense (i ⁻¹' (U : Set X)) ∧
      Set.range j = closure (π ⁻¹' (Set.range i ∩ (U : Set X)))

/--
Edward Teach, Desingularization of subvariety, https://mathoverflow.net/questions/249616

Given a singular closed subvariety Y of a smooth projective complex variety X,
does some birational morphism to X make the strict transform of Y smooth?

In the opening sentence about a smooth projective complex variety, a variety
is an integral separated scheme of finite type over ℂ. Projectivity means
a closed immersion into some ℙⁿ over ℂ. In the sentence introducing Y,
closed subvariety means an integral scheme with a closed immersion into X.
Its structure map is the composite with that of X. Singular means this
composite fails to be smooth. All smoothness is over ℂ.

In the first question, birational morphism means an isomorphism over a
dense open U of X, with the source a variety over ℂ via the composite.
The words proper preimage refer to the strict transform. Thus U meets Y
in a dense open and the transform is the reduced Zariski closure of its
inverse image. This excludes an empty transform. The question places
no properness condition on the morphism itself.

Not stated here: the additional question about obtaining the morphism by
successive blow-ups with smooth centers, which asks for a specific construction.

Controls on the plane cubic y²z = x³ used integer arithmetic. At (s²,s³,1)
for s from −2 to 2 and at (0,1,0), only (0,0,1) had zero gradient.
In the blow-up chart y = xv, z = 1, the grid −4 ≤ x,v ≤ 4 gave 13 points
on the total transform and 5 on the strict transform v² = x. Only (0,0)
remained on x = 0 in the latter, and its gradient was nonzero.
-/
theorem main :
    ∀ (X Y : Scheme.{0}) (p : X ⟶ Spec (.of ℂ)) (i : Y ⟶ X),
      IsComplexVariety p → IsProjectiveOverC p → Smooth p →
      IsIntegral Y → IsClosedImmersion i → ¬ Smooth (i ≫ p) →
      ∃ (X' : Scheme.{0}) (π : X' ⟶ X), IsComplexVariety (π ≫ p) ∧
        ∃ (Y' : Scheme.{0}) (j : Y' ⟶ X'),
          IsStrictTransform i π j ∧ Smooth (j ≫ π ≫ p) := by
  sorry

end OMA.S_mo_249616

