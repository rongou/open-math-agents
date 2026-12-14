import Mathlib

/-!
# Realisation problem for the space of knots in the 3-sphere

Source: https://www.openproblemgarden.org/op/realisation_problem_for_the_space_of_knots_in_the_3_sphere
Author: Budney, R. (Open Problem Garden, posted by rybu, 2009-11-07)
Credit: @amsator

## Reading (standard)

Budney asks which restriction representations of the orientation-preserving
symmetry group of a hyperbolic Brunnian link in `S³` can arise. Concretely:

* `L ⊂ S³` is a hyperbolic link with a distinguished component `C` such that
  `L \ C` is an unlink of `k` components (the Brunnian hypothesis of the source);
* `Diff₀(S³, L)` is the group of isotopy classes of orientation-preserving
  diffeomorphisms of `S³` that preserve `L` setwise and preserve the orientation
  of `C` (and of `S³`);
* restriction to the unlink components yields a homomorphism
  `π : Diff₀(S³, L) → Σ_k ≀ ℤ/2` into the signed symmetric group
  (regular wreath product of the symmetric group on `k` letters with `ℤ/2`);
* the source records that `Diff₀(S³, L)` is always cyclic.

The open problem is a characterisation of the image of `π` as `L` varies: which
homomorphisms from a cyclic group into the signed symmetric group arise this way?
An answer would give a closed-form description of the homotopy type of the space
of smooth embeddings `S¹ ↪ S³` (Whitney / C^∞-uniform topology) as iterated fibre
bundles with controlled monodromy.

We formalize that characterisation question as the existence of a decidable
predicate on homomorphisms into the signed symmetric group that cuts out exactly
the obtainable restriction representations. Smooth link geometry is packaged as
an abstract interface (no Mathlib diffeomorphism library for `S³` is assumed);
only the group-theoretic payload of the source is expanded.

Bibliography recorded by the source: Budney, Topology of spaces of knots in
dimension 3; Budney, A family of embedding spaces (GTM 13, 2007); Kojima,
Isometry transformations of hyperbolic 3-manifolds (for peripheral realisation
comparisons).
-/

namespace OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere

open Equiv
open scoped Classical

/-- Ambient three-sphere as the unit sphere in Euclidean 4-space. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev ThreeSphere := ↥(Metric.sphere (0 : Ambient) 1)

/-- Signed symmetric group on `k` letters: regular wreath product `ℤ/2 ≀ Σ_k`.
This is the target of Budney's restriction map. -/
abbrev SignedSymmetric (k : ℕ) :=
  RegularWreathProduct (Multiplicative (ZMod 2)) (Perm (Fin k))

/-- Abstract orientation-preserving symmetry group of a link, required by the
source to be cyclic. We index it by its order. -/
abbrev LinkSymmetry (n : ℕ) := Multiplicative (ZMod n)

/-- A hyperbolic Brunnian link with `k` free unlink components after deleting
one distinguished component, together with its restriction representation.
The geometric carrier is left abstract: only the group homomorphism demanded by
the source is recorded. -/
structure HyperbolicBrunnianLink where
  /-- Number of components of the unlink `L \ C`. -/
  k : ℕ
  /-- Order of the cyclic group `Diff₀(S³, L)`. -/
  order : ℕ
  /-- Restriction homomorphism `Diff₀(S³, L) → Σ_k ≀ ℤ/2`. -/
  restriction : LinkSymmetry order →* SignedSymmetric k

/-- A concrete homomorphism arises as the restriction representation of some
hyperbolic Brunnian link with matching `k` and cyclic order. -/
def IsObtainableHom {k n : ℕ} (ρ : LinkSymmetry n →* SignedSymmetric k) : Prop :=
  ∃ L : HyperbolicBrunnianLink, L.k = k ∧ L.order = n ∧ HEq L.restriction ρ

/-- Budney's realisation problem: the obtainable restriction representations
admit a decidable characterisation (a “closed form” description of which
homomorphisms arise). This is the Lean reading of “What representations can be
obtained?” from the Open Problem Garden entry. -/
theorem main :
    ∃ (test : ∀ k n : ℕ, (LinkSymmetry n →* SignedSymmetric k) → Prop),
      (∀ k n (ρ : LinkSymmetry n →* SignedSymmetric k),
          Nonempty (Decidable (test k n ρ))) ∧
        ∀ k n (ρ : LinkSymmetry n →* SignedSymmetric k),
          test k n ρ ↔ IsObtainableHom ρ := by
  sorry

end OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere
