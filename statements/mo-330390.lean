import Mathlib

/-!
# Schemes admitting a cover by isomorphic affine opens

Source: https://mathoverflow.net/questions/330390
Credit: @bufoproover

Let X be a Noetherian integral scheme. When does X have a cover by affine
open subschemes that are isomorphic as abstract schemes? Can X have a cover
by n affine opens and a cover by some number of mutually isomorphic affine
opens, but no cover by n mutually isomorphic affine opens? The suggested
restriction to integral separated schemes of finite type over a field is
optional and is not imposed.

The first part of `main` gives a criterion using any fixed finite affine
atlas of X. Form candidate opens W by taking finite unions of principal
opens from that atlas. Compute the section ring of W by gluing sections
that agree on the overlaps of the pieces. Keep W if its section ring has
elements generating the unit ideal whose principal opens in W are exactly
the chosen pieces, in the given indexing. The criterion is that, for some
commutative ring R, the retained unions with section ring isomorphic to R
contain every point of X.

The unit-ideal test ensures that W is affine because the pieces are affine
principal opens of the given atlas. Conversely, every affine open has a
finite cover by opens that are principal both in it and in a member of the
given atlas, by Stacks Project, Lemma 26.11.6. Thus the test recovers all
affine opens from the atlas without assuming affineness of a candidate
union. Affine scheme duality identifies the common section-ring type with
the common abstract scheme type, and quasi-compactness gives a finite
subcover.

The second part of `main` states the covering-number gap question
affirmatively. A cover by n opens is a family indexed by `Fin n`, starting
at zero, whose union is all of X. All sizes are natural numbers. Repetitions
are allowed, minimality is not required, and the empty family cannot cover
an integral scheme. Isomorphisms are between the restricted schemes, with
no compatibility required over X or over a base field.
-/

namespace OMA.S_mo_330390

open AlgebraicGeometry CategoryTheory

def IsAffineCover (X : Scheme) {n : ℕ} (U : Fin n → X.Opens) : Prop :=
  (⨆ i, U i) = ⊤ ∧ ∀ i, IsAffineOpen (U i)

def HasIsomorphicAffineCover (X : Scheme) (n : ℕ) : Prop :=
  ∃ U : Fin n → X.Opens, IsAffineCover X U ∧
    ∀ i j, Nonempty ((U i : Scheme) ≅ (U j : Scheme))

def SatisfiesPrincipalOpenCriterion (X : Scheme) {k : ℕ}
    (V : Fin k → X.Opens) : Prop :=
  ∃ R : CommRingCat, ∀ x : X,
    ∃ (r : ℕ) (v : Fin r → Fin k)
      (g : ∀ j : Fin r, ↥(X.presheaf.obj (Opposite.op (V (v j))))),
      let P : Fin r → X.Opens := fun j => X.basicOpen (g j)
      let W : X.Opens := ⨆ j, P j
      x ∈ W ∧ Nonempty (X.presheaf.obj (Opposite.op W) ≅ R) ∧
        ∃ f : Fin r → ↥(X.presheaf.obj (Opposite.op W)),
          Ideal.span (Set.range f) = ⊤ ∧ ∀ j, X.basicOpen (f j) = P j

theorem main :
    (∀ (X : Scheme) (k : ℕ) (V : Fin k → X.Opens),
      AlgebraicGeometry.IsNoetherian X → AlgebraicGeometry.IsIntegral X →
      IsAffineCover X V →
      ((∃ m : ℕ, HasIsomorphicAffineCover X m) ↔ SatisfiesPrincipalOpenCriterion X V)) ∧
    (∃ (X : Scheme) (n : ℕ),
      AlgebraicGeometry.IsNoetherian X ∧ AlgebraicGeometry.IsIntegral X ∧
      (∃ U : Fin n → X.Opens, IsAffineCover X U) ∧
      (∃ m : ℕ, HasIsomorphicAffineCover X m) ∧
      ¬ HasIsomorphicAffineCover X n) := by
  sorry

end OMA.S_mo_330390
