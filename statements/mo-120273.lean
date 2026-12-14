import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.Quotient

namespace OMA.S_mo_120273

universe u

/-- An object of the category `Art_k` of local Artinian `k`-algebras with residue field `k`. -/
structure ArtLocalAlg (k : Type u) [Field k] where
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra k carrier]
  [isLocalRing : IsLocalRing carrier]
  [isArtinianRing : IsArtinianRing carrier]
  residueSurjective :
    Function.Surjective ((IsLocalRing.residue carrier).comp (algebraMap k carrier))

instance {k : Type u} [Field k] (A : ArtLocalAlg k) : CommRing A.carrier := A.commRing
instance {k : Type u} [Field k] (A : ArtLocalAlg k) : Algebra k A.carrier := A.algebra
instance {k : Type u} [Field k] (A : ArtLocalAlg k) : IsLocalRing A.carrier := A.isLocalRing
instance {k : Type u} [Field k] (A : ArtLocalAlg k) : IsArtinianRing A.carrier := A.isArtinianRing

/-- The functor of points `h_A` restricted to `Art_k`. -/
abbrev FunctorOfPoints (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    (B : ArtLocalAlg k) : Type u :=
  A →ₐ[k] B.carrier

/-- The natural transformation `φ* : h_R → h_S` on `Art_k` induced by `φ : S →ₐ[k] R`. -/
def inducedMap {k : Type u} [Field k] {S R : Type u}
    [CommRing S] [Algebra k S] [CommRing R] [Algebra k R]
    (φ : S →ₐ[k] R) (B : ArtLocalAlg k) :
    FunctorOfPoints k R B → FunctorOfPoints k S B :=
  fun f => f.comp φ

/-- The fiber of `φ* : h_R → h_S` over `ξ ∈ h_S(A)` evaluated at an object `(C, g)` of `Art_k / A`. -/
def Fiber (k : Type u) [Field k] {S R : Type u}
    [CommRing S] [Algebra k S] [CommRing R] [Algebra k R]
    (φ : S →ₐ[k] R) {A : ArtLocalAlg k} (ξ : FunctorOfPoints k S A)
    (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier) : Type u :=
  { η : FunctorOfPoints k R C // inducedMap φ C η = g.comp ξ }

/-- The formal flatness criterion on `φ* : h_R|_{Art_k} → h_S|_{Art_k}`:
for every `A ∈ Art_k` and `ξ ∈ h_S(A)`, the fiber functor `* ×_{ξ, h_S} h_R` on `Art_k / A`
is representable by an object `B ∈ Art_k` which is finite and flat over `A`. -/
def HasFiniteFlatArtinianFibers {k : Type u} [Field k] {S R : Type u}
    [CommRing S] [Algebra k S] [CommRing R] [Algebra k R] (φ : S →ₐ[k] R) : Prop :=
  ∀ (A : ArtLocalAlg k) (ξ : FunctorOfPoints k S A),
    ∃ (B : ArtLocalAlg k) (ι : A.carrier →ₐ[k] B.carrier),
      letI : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
      Module.Finite A.carrier B.carrier ∧
      Module.Flat A.carrier B.carrier ∧
      ∃ (α : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier),
          { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g } ≃ Fiber k φ ξ C g),
        ∀ (C D : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier)
          (h : C.carrier →ₐ[k] D.carrier)
          (f : { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g }),
          (α D (h.comp g) ⟨h.comp f.1, by rw [AlgHom.comp_assoc, f.2]⟩).1 =
            h.comp (α C g f).1

/-- Formal criterion of flatness for a finite local homomorphism of local `k`-algebras
with residue field `k` (with `S` Noetherian): `R` is flat over `S` if and only if
every fiber of the induced map of functors of points `h_R|_{Art_k} → h_S|_{Art_k}`
over an Artinian local `k`-algebra `A` is representable by a finite flat `A`-algebra
in `Art_k`. -/
theorem main :
    ∀ {k : Type u} [Field k] {S R : Type u}
      [CommRing S] [Algebra k S] [IsNoetherianRing S] [IsLocalRing S]
      [CommRing R] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
      [IsLocalRing R] [IsLocalHom (algebraMap S R)] [Module.Finite S R],
      Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S)) →
      Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)) →
      (Module.Flat S R ↔ HasFiniteFlatArtinianFibers (IsScalarTower.toAlgHom k S R)) := by
  sorry

end OMA.S_mo_120273
