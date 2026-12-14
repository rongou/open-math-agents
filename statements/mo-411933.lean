import Mathlib

namespace OMA.S_mo_411933

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def complexPoint : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable def projectiveSpace (n : ℕ) : Scheme.{0} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveSpaceToComplex (n : ℕ) : projectiveSpace n ⟶ complexPoint :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let constants : ℂ →+* A 0 :=
    { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun x y => Subtype.ext (map_mul MvPolynomial.C x y)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun x y => Subtype.ext (map_add MvPolynomial.C x y) }
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom constants)

def ProjectiveOver {X B : Scheme.{0}} (f : X ⟶ B) (b : B ⟶ complexPoint) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ pullback b (projectiveSpaceToComplex n)),
    IsClosedImmersion i ∧ i ≫ pullback.fst b (projectiveSpaceToComplex n) = f

noncomputable abbrev sectionAlgebra {X : Scheme.{0}} {K : CommRingCat.{0}}
    (f : X ⟶ Spec K) (W : X.Opens) : Algebra K Γ(X, W) :=
  ((Scheme.ΓSpecIso K).inv ≫ f.appLE ⊤ W (by simp)).hom.toAlgebra

def HasGenus {X : Scheme.{0}} {K : CommRingCat.{0}}
    (f : X ⟶ Spec K) (g : ℕ) : Prop :=
  ∃ U V : X.Opens,
    IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      let W := U ⊓ V
      letI := sectionAlgebra f W
      let rU := (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom
      let rV := (X.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op).hom
      let boundaries := Submodule.span K (Set.range rU ∪ Set.range rV)
      Module.Finite K (Γ(X, W) ⧸ boundaries) ∧
        Module.finrank K (Γ(X, W) ⧸ boundaries) = g

def GeneralFiberHasGenus {X B : Scheme.{0}} (π : X ⟶ B) (g : ℕ) : Prop :=
  ∃ U : B.Opens, Dense (U : Set B) ∧ ∀ b ∈ U,
    SmoothOfRelativeDimension 1 (π.fiberToSpecResidueField b) ∧
      GeometricallyIrreducible (π.fiberToSpecResidueField b) ∧
      HasGenus (π.fiberToSpecResidueField b) g

def HasRationalSpecialFiber {X B : Scheme.{0}} (π : X ⟶ B)
    (b : B ⟶ complexPoint) : Prop :=
  ∃ (s : complexPoint ⟶ B) (_ : s ≫ b = 𝟙 complexPoint),
    let X₀ := pullback π s
    let p : X₀ ⟶ complexPoint := pullback.snd π s
    IrreducibleSpace X₀ ∧ topologicalKrullDim X₀ = 1 ∧
      ProjectiveOver p (𝟙 complexPoint) ∧
      ∃ e : X₀.nilradical.subscheme ≅ projectiveSpace 1,
        e.hom ≫ projectiveSpaceToComplex 1 = X₀.nilradical.subschemeι ≫ p

/--
Cranium Clamp, https://mathoverflow.net/questions/411933.

For each genus g, does a connected reduced complex base admit a flat projective family
with a nonsingular genus g general fiber and an irreducible projective curve fiber
whose reduction is the complex projective line?

The opening sentence specifies schemes over the complex numbers. The phrase
‘fix a genus’ ranges over natural numbers, including zero as in the triangular
genus examples. A ‘projective family’ uses a closed immersion into projective
space over the base. The ‘general fiber’ condition holds on a dense Zariski open
and uses the residue fields of its points. A ‘nonsingular curve of genus g’ is
a smooth geometrically irreducible curve of dimension one. Its genus is the
dimension of H¹ of the structure sheaf, computed by the Čech quotient for a
two-affine cover. Such a cover exists for a projective curve over an infinite
field by choosing two hyperplanes with disjoint intersections with the curve.
The ‘special fiber’ in the second bullet is taken over a complex point. Its
reduction is the closed subscheme cut out by the nilradical, and the isomorphism
with the projective line is over the complex numbers.

For g from 0 through 8, enumerated the Laurent exponents missing from the two
restriction images for the quadratic-cover construction with transition
y ↦ x^(-(g+1)) y. Their count agreed with g and with the plane genus formula
after subtracting the contribution of an ordinary point of multiplicity g.
-/
theorem main : ∀ g : ℕ, ∃ (B X : Scheme.{0}) (b : B ⟶ complexPoint) (π : X ⟶ B),
    ConnectedSpace B ∧ IsReduced B ∧ Flat π ∧ ProjectiveOver π b ∧
      GeneralFiberHasGenus π g ∧ HasRationalSpecialFiber π b := by
  sorry

end OMA.S_mo_411933
