import Mathlib

namespace OMA.S_mo_430816

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/-- The affine line over a scheme, indexed by a singleton. -/
noncomputable abbrev Line (W : Scheme.{u}) : Scheme.{u} :=
  AffineSpace (ULift.{u} Unit) W

/-- The section of the affine line over W with constant coordinate c. -/
noncomputable def constantSection (W : Scheme.{u}) (c : Γ(W, ⊤)) : W ⟶ Line W :=
  AffineSpace.homOfVector (𝟙 W) (fun _ => c)

/--
Songhoti, Restriction of a dominant map to a hypersurface.
https://mathoverflow.net/questions/430816

Formalization credit @evnsnclr.

A dominant morphism from the product of the affine line with W to X whose
restrictions at 0 and 1 differ stays dominant on the product with some
hypersurface in W, provided dim W > dim X - 1.

In the sentence declaring W and X varieties over a field k, a variety is
an integral separated scheme of finite type over Spec k. Finite type is
expressed by quasi-compactness and local finite type. The displayed product
and maps are over k. The product is represented by the affine line over W,
using its projection followed by the structure map of W. The restrictions
at 0 and 1 are composites with the corresponding constant sections.
Dominance means dense image.

In the dimension hypothesis, dimension is Krull dimension. For the finite
dimensions of varieties, the stated inequality is written as
`dim X < dim W + 1`. In the same sentence, a hypersurface in W means a
closed subvariety of codimension one, expressed by a closed immersion of
an integral scheme of dimension one less than W. If a hypersurface is
given as a union of codimension-one components, dominance on the union
implies dominance on at least one component because X is irreducible
and there are finitely many components. The restriction uses the map
of affine lines induced by the immersion.

For the small case W = X = the affine line over F₂, the control
enumerated t at each w in F₂ and in F₄ for H(t,w) = t(w² - w). The
rational slices have image {0}. At a root of w² + w + 1 the coefficient
is 1, so the values at t = 0 and 1 differ there and the slice acts by
the identity on the affine coordinate over F₄. The restriction at that
degree-two closed point is the projection from the affine line over F₄ to the affine line over F₂.
-/
theorem main :
    ∀ (k : Type u) [Field k] {W X : Scheme.{u}}
      (w : W ⟶ Spec (CommRingCat.of k)) (x : X ⟶ Spec (CommRingCat.of k))
      [IsIntegral W] [IsIntegral X]
      [IsSeparated w] [QuasiCompact w] [LocallyOfFiniteType w]
      [IsSeparated x] [QuasiCompact x] [LocallyOfFiniteType x]
      (H : Line W ⟶ X)
      (hOver : H ≫ x = (Line W ↘ W) ≫ w)
      (hDominant : IsDominant H)
      (hEndpoints : constantSection W 0 ≫ H ≠ constantSection W 1 ≫ H)
      (hDim : topologicalKrullDim X < topologicalKrullDim W + 1),
    ∃ (W' : Scheme.{u}) (i : W' ⟶ W),
      IsIntegral W' ∧ IsClosedImmersion i ∧
      topologicalKrullDim W' + 1 = topologicalKrullDim W ∧
      IsDominant (AffineSpace.map (ULift.{u} Unit) i ≫ H) := by
  sorry

end OMA.S_mo_430816
