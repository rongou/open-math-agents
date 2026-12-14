import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.DualNumber
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Functor of points characterization of the tangent bundle

For any commutative ring `R` and any commutative `R`-algebra `S` (without smoothness,
finiteness, or locally-free assumptions), the total space of the tangent bundle
`TX = Spec(Sym_S(Omega_{S/R}))` of `X = Spec S` represents the Weil restriction functor
`A ↦ X(A[epsilon]) = AlgHom_R(S, DualNumber A)` naturally in `A`, compatibly with the
projection `TX -> X`, the zero section `X -> TX`, fibers over points (derivations and
Zariski tangent spaces `(m_p / m_p^2)^*`), and Zariski localization on distinguished opens.
-/

universe u

namespace OMA.S_mo_389007

/-- The coordinate ring `Sym_S(Omega_{S/R})` of the total space of the tangent bundle
`TX = Spec_X(Sym Omega_{X/R})` for an affine scheme `X = Spec S` over `R`. -/
abbrev TangentBundleRing (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Type u :=
  SymmetricAlgebra S (KaehlerDifferential R S)

/-- The canonical `R`-algebra structure on `Sym_S(Omega_{S/R})`. -/
noncomputable instance instAlgebraTangentBundleRing {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] :
    Algebra R (SymmetricAlgebra S (KaehlerDifferential R S)) :=
  Algebra.compHom (SymmetricAlgebra S (KaehlerDifferential R S)) (algebraMap R S)

/-- The canonical `R`-algebra homomorphism `S -> Sym_S(Omega_{S/R})` corresponding
to the bundle projection `TX -> X`. -/
noncomputable def tangentProjHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₐ[R] TangentBundleRing R S where
  toRingHom := algebraMap S (TangentBundleRing R S)
  commutes' _ := rfl

/-- The canonical augmentation `Sym_S(Omega_{S/R}) -> S` sending `Omega_{S/R}` to `0`,
corresponding to the zero section `X -> TX`. -/
noncomputable def tangentZeroSectionHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    TangentBundleRing R S →ₐ[R] S where
  toRingHom := (SymmetricAlgebra.algebraMapInv (R := S) (M := KaehlerDifferential R S)).toRingHom
  commutes' r := by
    change SymmetricAlgebra.algebraMapInv (R := S) (M := KaehlerDifferential R S)
      (algebraMap S (SymmetricAlgebra S (KaehlerDifferential R S)) (algebraMap R S r)) =
      algebraMap R S r
    exact SymmetricAlgebra.algebraMap_leftInverse (R := S) (M := KaehlerDifferential R S)
      (algebraMap R S r)

/-- Functoriality of dual numbers: an `R`-algebra map `f : A -> B` induces
`A[epsilon] -> B[epsilon]` sending `a + a' epsilon` to `f(a) + f(a') epsilon`. -/
def dualNumberMap {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    DualNumber A →ₐ[R] DualNumber B where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp [map_mul, map_add]
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp [map_add]
  commutes' r := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      change f (TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)) =
        TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R B r) : DualNumber B)
      simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      change f (TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)) =
        TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R B r) : DualNumber B)
      simp

/-- The Zariski cotangent space `m_p / m_p^2` at a `k`-rational point `p : S ->_k k`,
where `m_p = ker p`. -/
abbrev zariskiCotangentSpace {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (p : S →ₐ[k] k) : Type u :=
  ↥(RingHom.ker p.toRingHom) ⧸
    Submodule.comap (RingHom.ker p.toRingHom).subtype ((RingHom.ker p.toRingHom) ^ 2)

/-- The functor of points `A ↦ X(A[epsilon])` unconditionally represents the tangent bundle
`TX = Spec_X(Sym Omega_{X/R})` for every commutative `R`-algebra `S` (no smoothness or
locally-free hypothesis needed):
1. Natural isomorphism of functors `AlgHom_R(Sym_S(Omega_{S/R}), A) ≃ AlgHom_R(S, A[epsilon])`
   compatible with the projection `TX -> X`, the zero section `X -> TX`, and base change `A -> B`.
2. Over any `A`-point `S -> A`, the fiber of `X(A[epsilon]) -> X(A)` is canonically identified
   with `Derivation R S A` and `KaehlerDifferential R S ->_S A`.
3. Over any `k`-rational point `p : S ->_k k` (for a field `k`), the fiber of `X(k[epsilon]) -> X(k)`
   is canonically identified with the Zariski tangent space `(m_p / m_p^2)^*`.
4. Compatibility with Zariski localization on every distinguished open `D(f)` (showing why the
   representation glues from affine opens to arbitrary schemes): a dual-number point lands in `D(f)`
   iff its underlying point does, and `Sym_{S_f}(Omega_{S_f/R}) ≃_R (Sym_S(Omega_{S/R}))_f`
   compatibly with the projection maps. -/
theorem main :
    (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S],
      ∃ Φ : ∀ (A : Type u) [CommRing A] [Algebra R A],
        (TangentBundleRing R S →ₐ[R] A) ≃ (S →ₐ[R] DualNumber A),
        (∀ (A : Type u) [CommRing A] [Algebra R A] (ψ : TangentBundleRing R S →ₐ[R] A),
          (TrivSqZeroExt.fstHom R A A).comp (Φ A ψ) = ψ.comp (tangentProjHom R S)) ∧
        (∀ (A : Type u) [CommRing A] [Algebra R A] (φ : S →ₐ[R] A),
          Φ A (φ.comp (tangentZeroSectionHom R S)) = (TrivSqZeroExt.inlAlgHom R A A).comp φ) ∧
        (∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
            (f : A →ₐ[R] B) (ψ : TangentBundleRing R S →ₐ[R] A),
          Φ B (f.comp ψ) = (dualNumberMap f).comp (Φ A ψ))) ∧
    (∀ (R S A : Type u) [CommRing R] [CommRing S] [Algebra R S]
        [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A],
      ∃ (e₁ : { ψ : S →ₐ[R] DualNumber A //
            (TrivSqZeroExt.fstHom R A A).comp ψ = IsScalarTower.toAlgHom R S A } ≃
            Derivation R S A)
        (e₂ : { ψ : S →ₐ[R] DualNumber A //
            (TrivSqZeroExt.fstHom R A A).comp ψ = IsScalarTower.toAlgHom R S A } ≃
            (KaehlerDifferential R S →ₗ[S] A)),
        (∀ ψ s, e₁ ψ s = (ψ.1 s).snd) ∧
        (∀ ψ, KaehlerDifferential.linearMapEquivDerivation R S (e₂ ψ) = e₁ ψ)) ∧
    (∀ (k S : Type u) [Field k] [CommRing S] [Algebra k S] (p : S →ₐ[k] k),
      ∃ e : { ψ : S →ₐ[k] DualNumber k // (TrivSqZeroExt.fstHom k k k).comp ψ = p } ≃
          (zariskiCotangentSpace p →ₗ[k] k),
        ∀ (ψ : { ψ : S →ₐ[k] DualNumber k // (TrivSqZeroExt.fstHom k k k).comp ψ = p })
          (x : RingHom.ker p.toRingHom),
          e ψ (Submodule.Quotient.mk x) = (ψ.1 x.1).snd) ∧
    (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (f : S),
      (∀ (A : Type u) [CommRing A] [Algebra R A] (ψ : S →ₐ[R] DualNumber A),
        IsUnit (ψ f) ↔ IsUnit (TrivSqZeroExt.fstHom R A A (ψ f))) ∧
      ∃ e : TangentBundleRing R (Localization.Away f) ≃ₐ[R]
          Localization.Away (tangentProjHom R S f),
        ∀ s : S,
          e (tangentProjHom R (Localization.Away f) (algebraMap S (Localization.Away f) s)) =
            algebraMap (TangentBundleRing R S) (Localization.Away (tangentProjHom R S f))
              (tangentProjHom R S s)) := by
  sorry

end OMA.S_mo_389007
