import Mathlib

/-!
# Quotient of a finite morphism by an action of a reductive group is still finite?

Source https://mathoverflow.net/questions/298831, asked by Vas.

A finite equivariant morphism of quasi-affine complex schemes induces a finite
morphism of quotient stacks for the same reductive algebraic group.

The phrase 'quasi-affine schemes over ℂ' uses the quasi-compact convention of
Mathlib's `Scheme.IsQuasiAffine`. Schemes and actions are over `Spec ℂ`.
For 'a reductive algebraic group' we use the convention that the identity
component is reductive, which allows disconnected groups. In characteristic zero
this is equivalent to complete reducibility of finite-dimensional rational
representations of the smooth affine group of finite type. Regular matrix
coefficients on the complex points express rationality.

For 'the induced morphism between algebraic stacks', a map from a test scheme
`T` to `[Y/G]` is specified by an fppf `G`-torsor `P → T` and an equivariant
map `P → Y`. The induced map on torsor objects composes their equivariant
maps with `f`. Finiteness means that each such base change is represented
by a finite scheme morphism `Z → T`. In the definition, `Q` is both the
pullback of `P` over `Z` and the equivariant pullback of `X` over `P`.
These two squares express the representing property for the base change.
The action on `Z` is trivial. A finite morphism of algebraic spaces over a
scheme has scheme source, so this test expresses finiteness for stacks.
See https://stacks.math.columbia.edu/tag/04UV and
https://stacks.math.columbia.edu/tag/0CHT.

Not stated here: the separate torus question, which is a special case of the
central reductive-group question.

The pullback along the torsor atlas is pointed out at
https://mathoverflow.net/questions/298831#comment747607_298831.

Numerical controls used the finite map `x ↦ x²` with the weight-one action
on the source and the weight-two action on the target. For a trivial test
torsor with coordinate `t` and target value `t²a`, the two pullback
descriptions give `x² = t²a` and `z² = a`, with `x = tz`.
Exact rational matrix calculations in the bases `(1, x)` and `(1, z)`
compared the multiplication operators under this change of basis for
`a = 0, 1, 4, -1` and `t = -3, 1/2, 2` in the torus case, and for
`t = -1, 1` in the order-two subgroup case. The value `a = 0` tests the
nonreduced fiber.
-/

namespace OMA.S_mo_298831

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable abbrev ComplexBase : Scheme := Spec (CommRingCat.of ℂ)

abbrev ComplexScheme := Over ComplexBase

abbrev ComplexPoint (G : ComplexScheme) := (𝟙_ ComplexScheme) ⟶ G

def IsRegularOnComplexPoints (G : ComplexScheme) (a : ComplexPoint G → ℂ) : Prop :=
  ∃ r : Γ(G.left, ⊤), ∀ g : ComplexPoint G,
    a g = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (g.left.appTop r)

def IsReductive (G : ComplexScheme) [GrpObj G] : Prop :=
  IsAffine G.left ∧ Smooth G.hom ∧ LocallyOfFiniteType G.hom ∧
  ∀ (n : ℕ) (ρ : ComplexPoint G →* Module.End ℂ (Fin n → ℂ)),
    (∀ i j : Fin n,
      IsRegularOnComplexPoints G (fun g => ρ g (Pi.single j (1 : ℂ)) i)) →
    ∀ U : Submodule ℂ (Fin n → ℂ),
      (∀ (g : ComplexPoint G) (v : Fin n → ℂ), v ∈ U → ρ g v ∈ U) →
      ∃ V : Submodule ℂ (Fin n → ℂ), IsCompl U V ∧
        (∀ (g : ComplexPoint G) (v : Fin n → ℂ), v ∈ V → ρ g v ∈ V)

def Equivariant {G X Y : ComplexScheme} [GrpObj G]
    (aX : ModObj G X) (aY : ModObj G Y) (f : X ⟶ Y) : Prop :=
  aX.smul ≫ f = (𝟙 G ⊗ₘ f) ≫ aY.smul

def IsTorsor {G P T : ComplexScheme} [GrpObj G]
    (aP : ModObj G P) (p : P ⟶ T) : Prop :=
  Flat p.left ∧ LocallyOfFinitePresentation p.left ∧ Surjective p.left ∧
    IsPullback aP.smul.left (snd G P).left p.left p.left

def IsFiniteOnQuotientStacks {G X Y : ComplexScheme} [GrpObj G]
    (aX : ModObj G X) (aY : ModObj G Y) (f : X ⟶ Y) : Prop :=
  ∀ (T P : ComplexScheme) (p : P ⟶ T) (aP : ModObj G P), IsTorsor aP p →
    ∀ (y : P ⟶ Y), Equivariant aP aY y →
      ∃ (Z : ComplexScheme) (q : Z ⟶ T) (Q : ComplexScheme)
        (aQ : ModObj G Q) (i : Q ⟶ P) (j : Q ⟶ Z) (x : Q ⟶ X),
        IsFinite q.left ∧ IsPullback i.left j.left p.left q.left ∧
          IsPullback x.left i.left f.left y.left ∧
          Equivariant aQ aP i ∧ Equivariant aQ aX x ∧
          aQ.smul ≫ j = snd G Q ≫ j

theorem main :
    ∀ (G X Y : ComplexScheme) [GrpObj G], IsReductive G →
      X.left.IsQuasiAffine → Y.left.IsQuasiAffine →
      ∀ (aX : ModObj G X) (aY : ModObj G Y) (f : X ⟶ Y),
        IsFinite f.left → Equivariant aX aY f → IsFiniteOnQuotientStacks aX aY f := by
  sorry

end OMA.S_mo_298831
