import Mathlib

/-!
# A problem related to deformation of irrational curves

MathOverflow https://mathoverflow.net/questions/168711, asked by Li Yutong.

Given a nonconstant morphism f from a smooth irrational complex curve C to a
projective variety X, consider an irreducible one-dimensional subvariety T of
the space of maps carrying c to f(c), with [f] in T. The claim is that the
evaluation image of C × T in X has dimension greater than one.

The sentence introducing X and C specifies a projective variety X and a
smooth curve C. Here a curve is a one-dimensional variety, so C is integral,
separated and of finite type over ℂ. The question invokes positive genus,
which is interpreted as the genus of the smooth projective model of C.
Irrationality means that C is not birational over ℂ to the affine line,
expressed using isomorphic nonempty opens. Projectivity of X is a closed embedding into
some finite-dimensional projective space. The fixed closed point c and the
parameter [f] are expressed as ℂ-points, since the ground field is algebraically
closed. The value x is written as f(c).

The sentence specifying T as a subvariety of the pointed morphism space is
expressed on families. Its inclusion is an immersion, meaning a locally closed
embedding. Pulling back this inclusion along any pointed family over S gives
an immersion into S representing the locus where that family factors through T.
The equation at the section defined by c expresses the fixed-point condition
over the whole parameter scheme. The equation at the chosen parameter of T
expresses passage through [f]. The displayed image dimension uses the Krull
dimension of its Zariski closure, which gives the dimension of the constructible
evaluation image.

The sample check used the smooth projective cubic x³ + y³ = z³ and
the maps [x:y:z] ↦ [tx:z:0] to the projective plane for nonzero t.
Substitution at t = 1 and 2 gave the identical projective image [1:0:0]
for the marked point [1:−1:0], and distinct images [1:1:0] and [2:1:0]
for [1:0:1]. The family has image dimension one, since all evaluations
lie on the same line and the slice at t = 1 surjects onto the line.
On the open locus in the pointed Hom scheme where both of the first two
coordinates of the evaluation at [1:0:1] are nonzero, their ratio is a
map to the multiplicative group. The family is a section of that map,
so separatedness gives the required immersion. The comment on the
MathOverflow answer identifies the target automorphisms used here.
https://mathoverflow.net/questions/168711#comment427245_168719
-/

namespace OMA.S_mo_168711

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev complexBase : Scheme := Spec (CommRingCat.of ℂ)

abbrev ComplexScheme := Over complexBase

noncomputable abbrev complexPoint : ComplexScheme := Over.mk (𝟙 complexBase)

noncomputable def structureMap (S : ComplexScheme) : S ⟶ complexPoint :=
  Over.mkIdTerminal.from S

noncomputable def projectiveSpace (n : ℕ) : ComplexScheme := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  exact Over.mk (Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading 0))))

def IsProjective (X : ComplexScheme) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace n), IsClosedImmersion i.left

def IsVariety (X : ComplexScheme) : Prop :=
  IsIntegral X.left ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

noncomputable def affineLine : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)))

def IsIrrational (C : ComplexScheme) : Prop :=
  ¬ ∃ (U : ComplexScheme) (i : U ⟶ C) (j : U ⟶ affineLine),
    Nonempty U.left ∧ IsOpenImmersion i.left ∧ IsOpenImmersion j.left

/-- The section of C × S defined by the marked ℂ-point of C. -/
noncomputable def markedSection {C : ComplexScheme} (c : complexPoint ⟶ C)
    (S : ComplexScheme) : S ⟶ C ⨯ S :=
  Limits.prod.lift (structureMap S ≫ c) (𝟙 S)

/-- The inclusion of the slice C × {t} into C × T. -/
noncomputable def parameterSlice (C : ComplexScheme) {T : ComplexScheme}
    (t : complexPoint ⟶ T) : C ⟶ C ⨯ T :=
  Limits.prod.lift (𝟙 C) (structureMap C ≫ t)

/-- The family e classifies an immersed subvariety of the pointed Hom functor.
In each test family a over S, the pair (i, p) is the pullback of the inclusion,
where i maps to the test base and p gives the parameter in T. -/
def IsPointedHomSubvariety {C X T : ComplexScheme}
    (c : complexPoint ⟶ C) (x : complexPoint ⟶ X) (e : C ⨯ T ⟶ X) : Prop :=
  markedSection c T ≫ e = structureMap T ≫ x ∧
    ∀ (S : ComplexScheme) (a : C ⨯ S ⟶ X),
      markedSection c S ≫ a = structureMap S ≫ x →
      ∃ (Z : ComplexScheme) (i : Z ⟶ S) (p : Z ⟶ T),
        IsImmersion i.left ∧
          Limits.prod.map (𝟙 C) i ≫ a = Limits.prod.map (𝟙 C) p ≫ e ∧
          ∀ (W : ComplexScheme) (s : W ⟶ S) (t : W ⟶ T),
            Limits.prod.map (𝟙 C) s ≫ a = Limits.prod.map (𝟙 C) t ≫ e →
            ∃! u : W ⟶ Z, u ≫ i = s ∧ u ≫ p = t

theorem main : ∀ (C X T : ComplexScheme)
    (hC : IsVariety C) (hCsmooth : Smooth C.hom)
    (hCdim : topologicalKrullDim C.left = 1) (hCirrational : IsIrrational C)
    (hX : IsIntegral X.left) (hXproj : IsProjective X)
    (c : complexPoint ⟶ C) (f : C ⟶ X)
    (hf : ∃ p q : C.left, f.left p ≠ f.left q)
    (hT : IsVariety T) (hTdim : topologicalKrullDim T.left = 1)
    (e : C ⨯ T ⟶ X) (hTsub : IsPointedHomSubvariety c (c ≫ f) e)
    (t : complexPoint ⟶ T) (ht : parameterSlice C t ≫ e = f),
    1 < topologicalKrullDim (closure (Set.range e.left)) := by
  sorry

end OMA.S_mo_168711
