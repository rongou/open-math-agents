import Mathlib

/-!
# Triviality of an affine torsor on the relative formal disc after a base cover

Source: https://mathoverflow.net/questions/313633

The affine form of a torsor on the disc has a smooth, faithfully flat
coordinate algebra A over S = R[[t]]. H is the coordinate algebra of the
group over S. The torsor isomorphism (p,g) ↦ (p,pg) is represented by
the A-algebra isomorphism e. An affine group torsor for a smooth group
is affine and smooth over the base by faithfully flat descent, so these
data apply to the restriction of the bundle in the question. The proof
works directly on that restriction, independently of the trivialization
on the complement of the marked point.

B is the coordinate algebra of the central fiber. The disc over Spec B
is Spec B[[t]] as in the source discussion.
-/

open scoped TensorProduct
open Algebra.TensorProduct

universe u

namespace OMA.S_mo_313633

/-- The algebra structure on the central fiber of the base disc. -/
noncomputable abbrev centerAlgebra (R : Type u) [CommRing R] : Algebra (PowerSeries R) R :=
  PowerSeries.constantCoeff.toAlgebra

/-- The algebra structure on the new disc induced by change of coefficients. -/
noncomputable abbrev discAlgebra (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Algebra (PowerSeries R) (PowerSeries B) :=
  (PowerSeries.map (algebraMap R B)).toAlgebra

/-- The ring of functions on the central fiber. -/
noncomputable abbrev CentralFiber (R A : Type u) [CommRing R] [CommRing A]
    [Algebra (PowerSeries R) A] : Type u :=
  letI : Algebra (PowerSeries R) R := centerAlgebra R
  R ⊗[PowerSeries R] A

/-- A trivialization of the base change, induced by the given torsor action
evaluated at a section lifting c. -/
def Trivializes {S A H B T : Type u}
    [CommRing S] [CommRing A] [CommRing H] [CommRing B] [CommRing T]
    [Algebra S A] [Algebra S H] [Algebra S T]
    (r : T →+* B) (c : A →+* B)
    (e : (A ⊗[S] A) ≃ₐ[A] (A ⊗[S] H)) : Prop :=
  ∃ (p : A →ₐ[S] T) (triv : (T ⊗[S] A) ≃ₐ[T] (T ⊗[S] H)),
    (∀ a : A, r (p a) = c a) ∧
    ∀ a : A, triv (1 ⊗ₜ[S] a) =
      Algebra.TensorProduct.map p (AlgHom.id S H) (e (1 ⊗ₜ[S] a))

/-- The cover is the central fiber itself, with its tautological point. -/
theorem main :
    ∀ (R A H : Type u) [CommRing R] [CommRing A] [CommRing H]
      [Algebra (PowerSeries R) A] [Algebra (PowerSeries R) H]
      [Algebra.Smooth (PowerSeries R) A] [Module.FaithfullyFlat (PowerSeries R) A],
      letI : Algebra (PowerSeries R) R := centerAlgebra R
      letI : Algebra (PowerSeries R) (PowerSeries (CentralFiber R A)) :=
        discAlgebra R (CentralFiber R A)
      ∀ e : (A ⊗[PowerSeries R] A) ≃ₐ[A] (A ⊗[PowerSeries R] H),
        Module.FaithfullyFlat R (CentralFiber R A) ∧
        Trivializes PowerSeries.constantCoeff
          (includeRight : A →ₐ[PowerSeries R] CentralFiber R A).toRingHom e :=
  by sorry

end OMA.S_mo_313633
