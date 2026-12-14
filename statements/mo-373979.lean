import Mathlib

/-!
# Strict Henselization vs base-change to algebraic closure

Source https://mathoverflow.net/questions/373979
Asked by David Corwin. Lean statement credit @evnsnclr.

At a smooth rational point of a variety over a characteristic-zero field, is
the strict henselization of the local ring canonically isomorphic to the
ordinary henselization tensored over the ground field with its algebraic closure?

The opening sentence supplies the characteristic, variety, rationality and
smoothness conditions. A variety is taken to be an integral separated scheme
of finite type over the field. A rational point is a scheme point at which
the structure map from the ground field to the residue field is an isomorphism.
Corwin confirms the rationality condition in his correction at
https://mathoverflow.net/questions/373979#comment948030_373979.
Smoothness is required on an open neighborhood of that point.

The second sentence specifies the two henselizations and the algebraic
closure. The henselizations are presented by their universal properties,
using Mathlib's henselian local rings. At a rational point in characteristic
zero the algebraic closure of the ground field is also a separable closure
of the residue field, so it supplies the geometric point for the strict
henselization. Being the same means an algebra isomorphism over the stalk
that respects this identification on residue fields, as in the comparison
in https://mathoverflow.net/questions/373979#comment948100_373979.

Small-case controls over the real field used the complex field as its
algebraic closure. Integer structure constants agreed for all four
products of basis elements of the tensor product for the point
`Spec ℝ` and for all sixteen products for the first-order jets of the
affine line at the origin, compared with the complex numbers and
complex dual numbers, respectively.
-/

namespace OMA.S_mo_373979

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped TensorProduct

universe u

/-- The ground-field algebra structure on the stalk of a scheme over k. -/
noncomputable abbrev stalkAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Spec (CommRingCat.of k)).presheaf.germ ⊤ (p x) trivial ≫ p.stalkMap x).hom.toAlgebra

/-- The ordinary henselization at a point whose residue field is k. -/
def IsHenselization {k : Type u} [Field k] {R H : Type u}
    [CommRing R] [IsLocalRing R] [Algebra k R]
    [CommRing H] [HenselianLocalRing H] [Algebra k H]
    (i : R →ₐ[k] H) : Prop :=
  IsLocalHom i.toRingHom ∧ Function.Bijective (algebraMap k (ResidueField H)) ∧
    ∀ (T : Type u) [CommRing T] [HenselianLocalRing T] [Algebra k T]
      (g : R →ₐ[k] T), IsLocalHom g.toRingHom →
        ∃! f : H →ₐ[k] T, IsLocalHom f.toRingHom ∧ f.comp i = g

/-- The strict henselization with residue field identified with the chosen closure. -/
def IsStrictHenselization {k : Type u} [Field k] {R S : Type u}
    [CommRing R] [IsLocalRing R] [Algebra k R]
    [CommRing S] [HenselianLocalRing S] [Algebra k S]
    (i : R →ₐ[k] S) (e : AlgebraicClosure k ≃ₐ[k] ResidueField S) : Prop :=
  IsLocalHom i.toRingHom ∧
    ∀ (T : Type u) [CommRing T] [HenselianLocalRing T] [Algebra k T]
      (g : R →ₐ[k] T) (j : AlgebraicClosure k →ₐ[k] ResidueField T),
        IsLocalHom g.toRingHom →
          ∃! f : S →ₐ[k] T, IsLocalHom f.toRingHom ∧ f.comp i = g ∧
            ∀ s : S, residue T (f s) = j (e.symm (residue S s))

theorem main : ∀ (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p] (x : X),
    (∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ p)) →
    let R := X.presheaf.stalk x
    letI : Algebra k R := stalkAlgebra p x
    Function.Bijective (algebraMap k (ResidueField R)) →
      ∀ (H S : Type u) [CommRing H] [CommRing S]
        [HenselianLocalRing H] [HenselianLocalRing S] [Algebra k H] [Algebra k S]
        (iH : R →ₐ[k] H) (iS : R →ₐ[k] S)
        (eS : AlgebraicClosure k ≃ₐ[k] ResidueField S),
        IsHenselization iH → IsStrictHenselization iS eS →
          ∃ e : (H ⊗[k] AlgebraicClosure k) ≃ₐ[k] S,
            (∀ r : R, e (iH r ⊗ₜ[k] (1 : AlgebraicClosure k)) = iS r) ∧
            (∀ a : AlgebraicClosure k, residue S (e ((1 : H) ⊗ₜ[k] a)) = eS a) := by
  sorry

end OMA.S_mo_373979
