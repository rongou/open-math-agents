import Mathlib

namespace OMA.S_mo_462041

open AlgebraicGeometry CategoryTheory

noncomputable local instance (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev complexSpec : Scheme := Spec (CommRingCat.of ℂ)

noncomputable def projectiveSpace (n : ℕ) : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveSpaceToComplexSpec (n : ℕ) : projectiveSpace n ⟶ complexSpec :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))

def QuasiProjectiveOverComplex {X : Scheme} (p : X ⟶ complexSpec) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace n),
    IsImmersion i ∧ i ≫ projectiveSpaceToComplexSpec n = p

/--
MathOverflow 462041, asked by Kim at https://mathoverflow.net/questions/462041.

A smooth surjective morphism between smooth quasi-projective complex varieties is proper
if every fiber over a closed point is isomorphic to the projective line.

In the opening sentence, varieties are integral schemes, with quasi-projectivity encoded
by an immersion over the complex field into some finite-dimensional projective space.
Such an immersion gives separatedness and finite type. Smoothness of each variety means
smoothness of its structure map, and the morphism commutes with those maps.
In the second sentence, closed points have closed singletons in the Zariski topology,
and the fibers are scheme-theoretic fibers. The isomorphisms are over the complex field,
which is the residue field of every closed point. Projective space is the Proj of the
standard total-degree grading on the polynomial ring in n + 1 variables.

As a small-case control, for the one-point base Spec ℂ the fiber is X itself, so the
conclusion agrees with properness of the projective line over ℂ.
-/
theorem main :
    ∀ {X Y : Scheme} (pX : X ⟶ complexSpec) (pY : Y ⟶ complexSpec),
      IsIntegral X → IsIntegral Y → Smooth pX → Smooth pY →
      QuasiProjectiveOverComplex pX → QuasiProjectiveOverComplex pY →
      ∀ (f : X ⟶ Y), f ≫ pY = pX → Smooth f → Surjective f →
        (∀ y : Y, IsClosed ({y} : Set Y) →
          ∃ e : f.fiber y ≅ projectiveSpace 1,
            e.hom ≫ projectiveSpaceToComplexSpec 1 = f.fiberι y ≫ pX) →
        IsProper f := by
  sorry

end OMA.S_mo_462041
