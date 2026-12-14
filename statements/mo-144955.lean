import Mathlib

/-!
# Flags of varieties

Source: https://mathoverflow.net/questions/144955 (no posted answers).
Daniel Litt (comment 373913) points to flag Hilbert schemes. Allen Knutson
(373987) distinguishes the projective problem with fixed Hilbert polynomials.
Jason Starr (374009) suggests looking at multigraded variants.
For a studied example with prescribed lengths see D. Boccalini,
"Homology of the three flag Hilbert scheme", arXiv:1609.05005.
For fixed graded Hilbert functions see M. Haiman and B. Sturmfels,
"Multigraded Hilbert Schemes", arXiv:math/0201271.

We use the embedded meaning of flags, as for Grassmannians and flag Hilbert
schemes. A parameter variety with a universal closed family must, for each
fixed ambient point, have a closed locus of parameters whose first member
contains that point. Indeed this is the inverse image of the universal closed
set along the constant-point section. Even this necessary condition is
impossible, allowing repetitions of parameters and arbitrary extra fibers.

For every length n + 2 the last variety can be fixed to affine (n + 2)-space.
The intermediate coordinate rings are finite type domains. We include the
closed immersion and point-factorization statements explicitly.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace OMA.S_mo_144955

abbrev Coord (n : ℕ) := Option (Fin (n + 1))
abbrev Pol (K : Type) [Field K] (n : ℕ) := MvPolynomial (Coord n) K

variable {K : Type} [Field K] {n : ℕ}

/-- Strict embedded flags ending in the whole affine space, in ideal coordinates. -/
structure Flag (K : Type) [Field K] (n : ℕ) where
  ideal : Fin (n + 2) → Ideal (Pol K n)
  prime : ∀ i, (ideal i).IsPrime
  strict : StrictAnti ideal
  ambient : ideal (Fin.last (n + 1)) = ⊥

/-- A rational point belongs to the variety cut out by I. -/
def On (I : Ideal (Pol K n)) (x : Coord n → K) : Prop :=
  ∀ p ∈ I, aeval x p = (0 : K)

/-- Coordinate rings and points of the corresponding closed subvarieties. -/
def Geometry (F : Flag K n) : Prop :=
  (∀ i, IsDomain (Pol K n ⧸ F.ideal i) ∧
    Algebra.FiniteType K (Pol K n ⧸ F.ideal i)) ∧
  (∀ i j (h : i < j), IsClosedImmersion (Spec.map
    (CommRingCat.ofHom (Ideal.Quotient.factor (F.strict h).le)))) ∧
  ∀ i x, On (F.ideal i) x ↔
    ∃ e : (Pol K n ⧸ F.ideal i) →ₐ[K] K,
      ∀ p, e (Ideal.Quotient.mk (F.ideal i) p) = aeval x p

open CategoryTheory.Limits

/-- Structure morphism of the ambient affine space. -/
noncomputable def base (K : Type) [Field K] (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Pol K n)))

/-- The section t ↦ (t, x) of the product over the ground field. -/
noncomputable def atPoint {P : Scheme.{0}} (π : P ⟶ Spec (CommRingCat.of K))
    (x : Coord n → K) : P ⟶ pullback π (base K n) :=
  pullback.lift (𝟙 P) (π ≫ Spec.map (CommRingCat.ofHom (aeval x : Pol K n →ₐ[K] K).toRingHom))
    (by
      have e : CommRingCat.ofHom (algebraMap K (Pol K n)) ≫
          CommRingCat.ofHom (aeval x : Pol K n →ₐ[K] K).toRingHom =
          𝟙 (CommRingCat.of K) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact (aeval x : Pol K n →ₐ[K] K).commutes a
      unfold base
      rw [Category.id_comp, Category.assoc, ← Spec.map_comp, e, Spec.map_id, Category.comp_id])

/-- No closed family on a finite type parameter scheme realizes all flags.
Even matching just the rational points of the first member is impossible. -/
theorem main :
    ∀ (K : Type) [Field K] [Infinite K] (n : ℕ),
    (∀ F : Flag K n, Geometry F) ∧
    ∀ (P : Scheme.{0}) (π : P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
      (Z : Set (pullback π (base K n) : Scheme.{0})), IsClosed Z →
      ∃ F : Flag K n, ¬ ∃ t : P, ∀ x : Coord n → K, atPoint π x t ∈ Z ↔ On (F.ideal 0) x := by
  sorry

end OMA.S_mo_144955
