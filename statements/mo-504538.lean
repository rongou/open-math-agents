import Mathlib

/-!
# Formal completion along affine closed subscheme

Source: https://mathoverflow.net/questions/504538
Asked by user14411. Credit: @evnsnclr.

If a closed subscheme Z of an arbitrary scheme X is affine, then the formal
completion of X along Z is an affine formal scheme.

The first question supplies the closed immersion and the affineness of Z.
The EGA comment identifies the completion with the system of thickenings.
We use the subschemes cut out by the positive powers of the defining ideal,
starting with the first power at index zero.

We use the admissible-ring convention identified by the asker in comment
1315350. A countable inverse system of discrete rings with surjective
transition maps and nilpotent kernels presents the admissible ring given by
its inverse limit, with the kernels of the limit projections as a basis of
open ideals. For this completion the countable basis comes from the powers
of the defining ideal, using a finite affine cover along the affine Z.
On affine tests the formal spectrum of the limit is the colimit of the
functors of points of the spectra of its discrete quotients. The same
construction on the thickenings gives the completion on affine tests.
Quasi-compactness of the test scheme gives a common bound on the exponents
of local factorizations. An isomorphism on affine tests determines an
isomorphism of the Zariski functors of points.

Not stated here: the conditional request for sufficient conditions and the
separate follow-up about adic rings. The theorem states the first question
under the admissible-ring convention.

Controls: for the origin in the affine line over the field with two elements,
we enumerated the first four truncated polynomial rings. Their cardinalities
were 2, 4, 8 and 16, and the transition maps were surjective with nilpotent
kernels, as in the truncations of the formal power series ring.
-/

namespace OMA.S_mo_504538

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable def thickenings {X : Scheme.{u}} (I : X.IdealSheafData) :
    ℕ ⥤ Scheme.{u} where
  obj n := (I ^ (n + 1)).subscheme
  map f := Scheme.IdealSheafData.inclusion (by
    intro U
    exact Ideal.pow_le_pow_right (Nat.succ_le_succ f.le))
  map_id _ := Scheme.IdealSheafData.inclusion_id _
  map_comp _ _ := (Scheme.IdealSheafData.inclusion_comp _ _).symm

noncomputable def formalPoints (D : ℕ ⥤ Scheme.{u}) :
    AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  colimit (D ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj AffineScheme.forgetToScheme.op)

def IsAdmissibleTower (A : ℕᵒᵖ ⥤ CommRingCat.{u}) : Prop :=
  ∀ (m n : ℕ) (h : m ≤ n),
    let f := (A.map (homOfLE h).op).hom
    Function.Surjective f ∧ IsNilpotent (RingHom.ker f)

noncomputable def IsAffineFormalScheme (F : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ A : ℕᵒᵖ ⥤ CommRingCat.{u}, IsAdmissibleTower A ∧
    Nonempty (F ≅ formalPoints (A.rightOp ⋙ Scheme.Spec))

theorem main :
    ∀ {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsAffine Z],
      IsAffineFormalScheme (formalPoints (thickenings i.ker)) := by
  sorry

end OMA.S_mo_504538
