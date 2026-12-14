import Mathlib

/-!
# A property of line bundles

Source: https://mathoverflow.net/questions/329973
Asked by user139840.

Must a line bundle on a connected smooth proper complex scheme be ample if each
line bundle acquires a nonzero global section after twisting by some integer
tensor power of the given line bundle?

The opening sentence gives the connectedness condition and the smooth and
proper structure map to the spectrum of the complex numbers. ULift only
places the complex numbers in the universe of the scheme. The phrase
locally free of rank 1 means locally isomorphic to the structure sheaf.
The tensor product is the sheafification of the sectionwise tensor product.

The sentence quantifying over F asks for an integer n(F), so the exponent may
be negative, zero, or positive. Negative powers are specified by the defining
tensor inverse isomorphism, and the zeroth power is the structure sheaf.
The inequality h^0 > 0 means that there is a nonzero global section. The
parenthetical remark asks only for one exponent per F.

For the first question, ampleness means quasi-compactness and an affine
nonvanishing cover by sections of positive powers. A section is viewed as
a morphism out of the structure sheaf. Its nonvanishing locus consists
of points near which that morphism is an isomorphism.
https://stacks.math.columbia.edu/tag/01PR

Mohan gives a surface counterexample at
https://mathoverflow.net/questions/329973#comment822538_329973.

As a check on the exponent convention, on the projective line with L = O(-1)
and F = O(d), I computed h^0 using the degree d - n for each d from -12
through 12. The dimension was 1 at n = d and 0 at n = d + 1.
The first twelve positive powers of L also had zero sections.

Not stated here: The conditional second question asks whether some such scheme
has no line bundle with the twisting property. The theorem states the first
question, which asks about the ampleness of a given line bundle.
-/

namespace OMA.S_mo_329973

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.restrict U.ι ≅ structureModule U.toScheme)

noncomputable def tensor {X : Scheme.{u}} (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)

noncomputable def tensorPower {X : Scheme.{u}} (L : X.Modules) : ℕ → X.Modules
  | 0 => structureModule X
  | k + 1 => tensor (tensorPower L k) L

def IsIntegerTensorPower {X : Scheme.{u}} (L : X.Modules) (n : ℤ) (M : X.Modules) : Prop :=
  match n with
  | .ofNat k => Nonempty (M ≅ tensorPower L k)
  | .negSucc k => Nonempty (tensor M (tensorPower L (k + 1)) ≅ structureModule X)

def nonvanishing {X : Scheme.{u}} {M : X.Modules} (s : structureModule X ⟶ M) : Set X :=
  {x | ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.restrictFunctor U.ι).map s)}

def IsAmple {X : Scheme.{u}} (L : X.Modules) : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ (n : ℕ) (_ : 0 < n)
    (s : structureModule X ⟶ tensorPower L n) (U : X.Opens),
    x ∈ U ∧ IsAffineOpen U ∧ (U : Set X) = nonvanishing s

theorem main :
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))),
      ConnectedSpace X → Smooth f → IsProper f →
      ∀ L : X.Modules, IsLineBundle L →
        (∀ F : X.Modules, IsLineBundle F →
          ∃ (n : ℤ) (M : X.Modules), IsIntegerTensorPower L n M ∧
            ∃ s : Γ(tensor M F, ⊤), s ≠ 0) →
        IsAmple L := by
  sorry

end OMA.S_mo_329973
