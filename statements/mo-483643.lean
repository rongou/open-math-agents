import Mathlib

/-!
# Bertini's theorem at a fixed point

MathOverflow question by MATHQI
https://mathoverflow.net/questions/483643

For a surjective algebraic endomorphism of complex projective space and a
fixed point outside its critical values, the scheme-theoretic inverse image
of a general projective line through that point is a smooth curve.

* The phrase surjective endomorphism of `ℂPⁿ` is read as a surjective
  morphism over `Spec ℂ`. Projective space is `Proj` of the complex
  polynomial ring with its total-degree grading.
* The stated parametrization by `ℂPⁿ⁻¹` presupposes `n ≥ 1`. A vector
  `p` with `p k ≠ 0` represents the fixed point. The hyperplane
  `x k = 0` is a complement to the span of `p`, so the nonzero vectors
  `v` in that hyperplane, up to scaling, parametrize all lines through
  the point. Each line has the reduced closed subscheme structure on
  the common zero locus of the linear forms that vanish on `p` and `v`.
* The condition `P ∈ ℂPⁿ ∖ R` means that the endomorphism is étale at
  every point over `P`. For a surjective complex projective endomorphism
  this is equivalent to having an invertible differential at each point
  over `P`. Automorphisms have an empty critical-value locus.
* Generic in the stated projective parameter space means on a nonempty
  Zariski open, expressed here by the nonvanishing of a nonzero
  homogeneous polynomial in the direction coordinates. These principal
  opens form a basis and every nonempty one is dense.
* The explicitly requested scheme-theoretic preimage is the pullback
  along the line inclusion. A smooth curve, possibly reducible, is a
  nonempty scheme smooth of relative dimension one over `ℂ`.

MATHQI gives the projection argument in
https://mathoverflow.net/posts/comments/1259654.

Not stated here: the ramified cover consequence and the conditional
density question about fixed points. The central claim is smoothness
for each fixed point outside the critical values.

Controls used exact integer and rational arithmetic. In dimension one,
36 direction representatives were checked by the determinant of the
two spanning vectors, giving the whole projective line in every case.
For the coordinate-squaring map in dimension two, 432 pairs of fixed
point and direction representatives were checked across three fixed
points with all coordinates nonzero and all three choices of `k`.
The gradient of the pullback conic had full rank exactly when the
target line avoided the pairwise intersections of the branch axes.
-/

namespace OMA.S_mo_483643

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

noncomputable local instance projectiveGrading (ι : Type) : GradedAlgebra (homogeneousSubmodule ι ℂ) :=
  MvPolynomial.gradedAlgebra

/-- Projective space with homogeneous coordinates indexed by `ι`. -/
noncomputable abbrev ProjectiveSpace (ι : Type) : Scheme :=
  Proj (homogeneousSubmodule ι ℂ)

noncomputable def projectiveToComplex (ι : Type) :
    ProjectiveSpace ι ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (homogeneousSubmodule ι ℂ) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (homogeneousSubmodule ι ℂ)).comp MvPolynomial.C))

/-- The projective span defined by the linear forms vanishing on the given vectors. -/
def linearLocus {ι : Type} (vectors : Set (ι → ℂ)) :
    TopologicalSpace.Closeds (ProjectiveSpace ι) :=
  ⟨ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι ℂ)
      {g | g.IsHomogeneous 1 ∧ ∀ v ∈ vectors, eval v g = 0},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

/-- No point lying over the projective point represented by `p` is critical. -/
def OutsideCriticalValues {ι : Type} (f : ProjectiveSpace ι ⟶ ProjectiveSpace ι)
    (p : ι → ℂ) : Prop :=
  ∀ x, f x ∈ (linearLocus {p} : Set (ProjectiveSpace ι)) →
    ∃ U : (ProjectiveSpace ι).Opens, x ∈ U ∧ Etale (U.ι ≫ f)

/-- A representative of a direction through `p` in the hyperplane with coordinate `k` zero. -/
def liftDirection {n : ℕ} (k : Fin (n + 1)) (v : {i : Fin (n + 1) // i ≠ k} → ℂ) :
    Fin (n + 1) → ℂ :=
  fun i ↦ if h : i = k then 0 else v ⟨i, h⟩

/-- The ideal sheaf of the line through `p` in direction `v`. -/
noncomputable def pencilLine {n : ℕ} (p : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    (v : {i : Fin (n + 1) // i ≠ k} → ℂ) :
    (ProjectiveSpace (Fin (n + 1))).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (linearLocus {p, liftDirection k v})

/-- A smooth complex curve, allowing more than one irreducible component. -/
def IsSmoothCurve {X : Scheme} (toComplex : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  Nonempty X ∧ SmoothOfRelativeDimension 1 toComplex

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (f : ProjectiveSpace (Fin (n + 1)) ⟶ ProjectiveSpace (Fin (n + 1))),
    f ≫ projectiveToComplex (Fin (n + 1)) = projectiveToComplex (Fin (n + 1)) →
    Function.Surjective f →
    ∀ (p : Fin (n + 1) → ℂ) (k : Fin (n + 1)), p k ≠ 0 →
    OutsideCriticalValues f p →
    ∃ (d : ℕ) (g : MvPolynomial {i : Fin (n + 1) // i ≠ k} ℂ),
      g.IsHomogeneous d ∧ g ≠ 0 ∧
      ∀ v : {i : Fin (n + 1) // i ≠ k} → ℂ, v ≠ 0 → eval v g ≠ 0 →
        IsSmoothCurve (pullback.fst f (pencilLine p k v).subschemeι ≫
          projectiveToComplex (Fin (n + 1))) := by
  sorry

end OMA.S_mo_483643
