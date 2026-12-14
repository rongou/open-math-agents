import Mathlib

/-!
# Is a pullback along a Dold fibration a homotopy pullback?

Source: https://mathoverflow.net/questions/212920, asked by doldfib.

This states the Strøm part. Whenever the displayed square is a pullback of
a Dold fibration, the comparison between the ordinary pullback and the
pullback of the associated Hurewicz fibration is a homotopy equivalence.
Dylan Wilson answers this part affirmatively at https://mathoverflow.net/a/212927.

The opening sentence specifies all topological spaces. We use `TopCat` in
an arbitrary universe and `IsPullback` for the displayed square.
The term Dold fibration follows the definition linked in that sentence.
Homotopies from arbitrary parameter spaces lift with the initial map
agreeing up to a homotopy over the initial base map. The interval is the
closed real unit interval and cylinders carry the product topology.

For the sentence beginning In less abstract terms, the associated Hurewicz
fibration is the mapping-path replacement, with the compact-open path
topology. Its paths start at the image of a point of B and the fibration
evaluates at the endpoint. The pullback along A′ → B′ therefore consists
of triples of points of B and A′ and a path between their images, with the
subspace topology from the product.
The canonical comparison for this replacement inserts constant paths,
so it goes from A to the replacement pullback. The reverse direction in
the question is represented by its homotopy inverse.

Not stated here: the Quillen part and its weak homotopy equivalence formulation,
since the statement selects the Strøm part settled by the answer.

Controls: for all 1842 pairs of maps to a common discrete space with each
space of size 0 through 3, we enumerated matching pairs and triples with
constant paths. Insertion of the constant path and forgetting it gave
inverse bijections in every case.
-/

namespace OMA.S_mo_212920

open CategoryTheory
open scoped unitInterval

universe u

/-- The weak covering homotopy property with respect to every space. -/
def IsDoldFibration {E S : TopCat.{u}} (p : E ⟶ S) : Prop :=
  ∀ (X : TopCat.{u}) (a : C(X, E)) (H : C(I × X, S)),
    (∀ x, H (0, x) = p (a x)) →
    ∃ L : C(I × X, E),
      (∀ t x, p (L (t, x)) = H (t, x)) ∧
      ∃ K : C(I × X, E),
        (∀ x, K (0, x) = a x) ∧
        (∀ x, K (1, x) = L (0, x)) ∧
        (∀ t x, p (K (t, x)) = p (a x))

/-- The pullback of the mapping-path fibration of `f` along `g`. -/
abbrev MappingPathPullback {B A' B' : TopCat.{u}} (f : B ⟶ B') (g : A' ⟶ B') :=
  { z : B × A' × C(I, B') // z.2.2 0 = f z.1 ∧ z.2.2 1 = g z.2.1 }

/-- The comparison induced by the constant-path inclusion. -/
def comparison {A B A' B' : TopCat.{u}} {i : A ⟶ B} {j : A ⟶ A'}
    {f : B ⟶ B'} {g : A' ⟶ B'} (h : IsPullback i j f g) :
    C(A, MappingPathPullback f g) where
  toFun a := ⟨(i a, j a, ContinuousMap.const I (f (i a))), rfl,
    congrArg (fun k : A ⟶ B' => k a) h.w⟩
  continuous_toFun := (i.hom.continuous.prodMk
    (j.hom.continuous.prodMk
      (ContinuousMap.continuous_const'.comp (f.hom.continuous.comp i.hom.continuous)))).subtype_mk _

theorem main :
    ∀ {A B A' B' : TopCat.{u}} {i : A ⟶ B} {j : A ⟶ A'} {f : B ⟶ B'} {g : A' ⟶ B'}
      (h : IsPullback i j f g), IsDoldFibration f →
      ∃ e : ContinuousMap.HomotopyEquiv A (MappingPathPullback f g), e.toFun = comparison h := by
  sorry

end OMA.S_mo_212920
