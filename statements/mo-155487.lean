import Mathlib

namespace OMA.S_mo_155487

open AlgebraicGeometry CategoryTheory

universe u

/-- The order `k` infinitesimal neighbourhood of a closed section. -/
noncomputable def thickening {S X : Scheme.{u}} (s : S ⟶ X) (k : ℕ) : Scheme.{u} :=
  (s.ker ^ (k + 1)).subscheme

/-- The structure map over the original base on an infinitesimal neighbourhood. -/
noncomputable def thickeningToBase {S X : Scheme.{u}} (p : X ⟶ S)
    (s : S ⟶ X) (k : ℕ) : thickening s k ⟶ S :=
  (s.ker ^ (k + 1)).subschemeι ≫ p

/-- The canonical inclusion into the next infinitesimal neighbourhood. -/
noncomputable def nextThickening {S X : Scheme.{u}} (s : S ⟶ X) (k : ℕ) :
    thickening s k ⟶ thickening s (k + 1) :=
  Scheme.IdealSheafData.inclusion (I := s.ker ^ ((k + 1) + 1)) (J := s.ker ^ (k + 1)) (by
    refine Scheme.IdealSheafData.le_def.mpr (fun V => ?_)
    simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] using
      (Ideal.pow_le_pow_right (I := s.ker.ideal V) (Nat.le_succ (k + 1))))

/-- Isomorphism of the marked formal completions over `S`, expressed at all finite orders. -/
def IsomorphicCompletions {S X Y : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S)
    (sX : S ⟶ X) (sY : S ⟶ Y) : Prop :=
  ∃ e : ∀ k : ℕ, thickening sX k ≅ thickening sY k,
    (∀ k, (e k).hom ≫ thickeningToBase pY sY k = thickeningToBase pX sX k) ∧
    (∀ k, nextThickening sX k ≫ (e (k + 1)).hom = (e k).hom ≫ nextThickening sY k)

/--
MathOverflow question 155487, asked by user45908.
https://mathoverflow.net/questions/155487

If two smooth schemes of the same relative dimension over `S` have closed sections
with isomorphic formal completions, must they admit a common étale neighbourhood
with a closed section over `S` that lifts both original sections?

In the opening sentence, *smooth of dimension n over a base scheme S* specifies
the same constant relative dimension `n` for both structure maps. The base `S`
is arbitrary. The next sentence assumes an isomorphism of the completions
along the two sections, interpreted over `S`. For the ideal of each closed
section, order `k` uses the ideal power `k + 1`, so order zero is the marked
copy of `S`. An isomorphism over `S` at order zero identifies these copies by
the identity of `S`. The successor squares express compatibility at all
orders. In the conclusion, the section `S ↪ U` is a closed immersion over the
original base. The requested maps over `S` preserve the sections, as specified
by *compatible with the closed embeddings*.

The order-zero maps were compared with the original closed sections. On an
affine line with zero section, the neighbourhoods at orders zero and one
give the base and the dual numbers respectively, with transition given by
the quotient sending the coordinate to zero. For identical pointed schemes,
identity isomorphisms give the formal hypothesis and the identity maps from
the original scheme give the common neighbourhood.

A dimension-two check uses a base made of two projective lines meeting at
two nodes. Over the components, compare the product torus and product affine
plane, with identity identifications at one node and transitions
`(x, y) ↦ (x, xy)` and `(u, v) ↦ (u, v + u)` at the other. For `a = x - 1`
and `b = y - 1`, exact rational arithmetic through total degree eight gave
equal coefficients for `log(1 + a + b + ab)` and `log(1 + a) + log(1 + b)`.
The degree-one terms of the two logarithm coordinates are `a` and `b`.
-/
theorem main :
    ∀ (S X Y : Scheme.{u}) (n : ℕ) (pX : X ⟶ S) (pY : Y ⟶ S)
      (sX : S ⟶ X) (sY : S ⟶ Y),
      SmoothOfRelativeDimension n pX → SmoothOfRelativeDimension n pY →
      IsClosedImmersion sX → IsClosedImmersion sY →
      sX ≫ pX = 𝟙 S → sY ≫ pY = 𝟙 S →
      IsomorphicCompletions pX pY sX sY →
      ∃ (U : Scheme.{u}) (pU : U ⟶ S) (sU : S ⟶ U) (f : U ⟶ X) (g : U ⟶ Y),
        IsClosedImmersion sU ∧ sU ≫ pU = 𝟙 S ∧
        Etale f ∧ Etale g ∧ f ≫ pX = pU ∧ g ≫ pY = pU ∧
        sU ≫ f = sX ∧ sU ≫ g = sY := by
  sorry

end OMA.S_mo_155487
