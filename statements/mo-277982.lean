import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace OMA.S_mo_277982

open scoped TensorProduct Classical

/-!
# Galois Descent for Schemes over Fields (`mo-277982`)

Formalizes the complete algebraic-geometric characterization of Galois descent
for schemes over a finite Galois field extension `L / K` with Galois group
`G = (L ≃ₐ[K] L)`:
1. Affine Galois descent (Speiser's Lemma): `L ⊗[K] A^G ≃ₐ[L] A` is a
   `G`-equivariant `L`-algebra isomorphism for every `K`-semilinear `G`-action
   on a commutative `L`-algebra `A`.
2. Functoriality, compatibility with principal localizations `Localization.Away`,
   and descent of `G`-equivariant affine gluing cocycles along `G`-invariant
   affine covers (showing that no further condition beyond `G`-equivariance and
   a `G`-invariant affine open cover is needed).
3. Sufficient conditions: orbit-in-affine cover criterion for separated actions
   and projective hyperplane avoidance over infinite fields.
4. Concrete non-descent counterexample over `ℂ / ℝ`: the complex affine line
   with doubled origin equipped with the anti-holomorphic involution swapping
   the two origins, proving that every `Gal(ℂ/ℝ)`-invariant open containing an
   origin contains both origins and admits no regular function separating them.
-/

/-- A `MulSemiringAction` of `Gal(L/K)` on an `L`-algebra `A` is `K`-semilinear
when it is compatible with the structural map `L → A`. -/
def IsGaloisSemilinear (K L A : Type*) [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra L A] [MulSemiringAction (L ≃ₐ[K] L) A] : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (c : L), σ • algebraMap L A c = algebraMap L A (σ c)

/-- The `K`-subalgebra of `Gal(L/K)`-invariant elements `A^G ⊆ A`. -/
def galoisFixedSubalgebra (K L A : Type*) [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A) :
    Subalgebra K A where
  carrier := {a : A | ∀ σ : L ≃ₐ[K] L, σ • a = a}
  mul_mem' {a b} ha hb σ := by rw [smul_mul', ha σ, hb σ]
  one_mem' σ := smul_one σ
  add_mem' {a b} ha hb σ := by rw [smul_add, ha σ, hb σ]
  zero_mem' σ := smul_zero σ
  algebraMap_mem' r σ := by
    rw [IsScalarTower.algebraMap_apply K L A, hsem σ (algebraMap K L r), AlgEquiv.commutes]

/-- The canonical `L`-algebra comparison homomorphism `L ⊗[K] A^G →ₐ[L] A`. -/
noncomputable def galoisDescentMap (K L A : Type*) [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A) :
    L ⊗[K] galoisFixedSubalgebra K L A hsem →ₐ[L] A :=
  Algebra.TensorProduct.lift (Algebra.ofId L A) (galoisFixedSubalgebra K L A hsem).val
    (fun _ _ => Commute.all _ _)

/-- Restriction of a `Gal(L/K)`-equivariant `L`-algebra homomorphism to the
invariant `K`-subalgebras. -/
def galoisFixedMap {K L A B : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsemA : IsGaloisSemilinear K L A)
    [CommRing B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    [MulSemiringAction (L ≃ₐ[K] L) B] (hsemB : IsGaloisSemilinear K L B)
    (f : A →ₐ[L] B) (heq : ∀ (σ : L ≃ₐ[K] L) (a : A), f (σ • a) = σ • f a) :
    galoisFixedSubalgebra K L A hsemA →ₐ[K] galoisFixedSubalgebra K L B hsemB where
  toFun a := ⟨f a.1, fun σ => by rw [← heq σ a.1, a.2 σ]⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)
  commutes' r := Subtype.ext (by
    change f (algebraMap K A r) = algebraMap K B r
    rw [IsScalarTower.algebraMap_apply K L A, IsScalarTower.algebraMap_apply K L B,
      AlgHom.commutes])

/-- The prime ideal `(X - C z)` in `ℂ[X]` corresponding to the closed point `z ∈ ℂ`. -/
noncomputable def pointPrimeC (z : ℂ) : PrimeSpectrum (Polynomial ℂ) :=
  ⟨RingHom.ker (Polynomial.evalRingHom z),
    RingHom.ker_isPrime (Polynomial.evalRingHom z)⟩

/-- Underlying set of the complex affine line with doubled origin:
`some p` represents points of the first chart `U_+ = Spec ℂ[X]`
(with `some (pointPrimeC 0)` as the first origin `0_+`), and `none`
represents the second origin `0_-`. -/
abbrev DoubledOriginC : Type := Option (PrimeSpectrum (Polynomial ℂ))

/-- First origin `0_+` of the complex affine line with doubled origin. -/
noncomputable def originPlus : DoubledOriginC := some (pointPrimeC 0)

/-- Second origin `0_-` of the complex affine line with doubled origin. -/
def originMinus : DoubledOriginC := none

/-- Open immersion of the first affine chart `Spec ℂ[X] ↪ DoubledOriginC`. -/
def chartPlus : PrimeSpectrum (Polynomial ℂ) → DoubledOriginC := some

/-- Open immersion of the second affine chart `Spec ℂ[X] ↪ DoubledOriginC`. -/
noncomputable def chartMinus : PrimeSpectrum (Polynomial ℂ) → DoubledOriginC :=
  fun p => if p = pointPrimeC 0 then none else some p

/-- Zariski topology on the complex affine line with doubled origin: a subset is
open iff its preimages in both affine charts `U_+` and `U_-` are Zariski-open. -/
def IsDoubledOriginOpen (U : Set DoubledOriginC) : Prop :=
  IsOpen (chartPlus ⁻¹' U) ∧ IsOpen (chartMinus ⁻¹' U)

/-- Complex conjugation induced on `Spec ℂ[X]` via `starRingEnd ℂ`. -/
noncomputable def conjSpecC :
    PrimeSpectrum (Polynomial ℂ) → PrimeSpectrum (Polynomial ℂ) :=
  PrimeSpectrum.comap (Polynomial.mapRingHom (starRingEnd ℂ))

/-- Anti-holomorphic `Gal(ℂ/ℝ)`-involution on `DoubledOriginC` acting by complex
conjugation on `𝔸¹_ℂ \ {0}` and swapping `0_+ ↔ 0_-`. -/
noncomputable def conjDoubledOrigin : DoubledOriginC → DoubledOriginC
  | none => originPlus
  | some p => if p = pointPrimeC 0 then originMinus else some (conjSpecC p)

/-- Main theorem answering all three parts of `mo-277982`:
1. Affine Galois descent (Speiser's Lemma): `L ⊗[K] A^G →ₐ[L] A` is bijective and
   `Gal(L/K)`-equivariant.
2. Functoriality, principal localization descent `(A_s)^G ≅ (A^G)_s`, and
   descent of `G`-equivariant affine gluing data along a `G`-invariant affine
   cover (showing no further condition is required).
3. Sufficient conditions: orbit-in-affine cover criterion for separated actions
   and projective hyperplane avoidance over infinite fields.
4. Concrete `ℂ / ℝ` non-descent counterexample (`DoubledOriginC` with
   `conjDoubledOrigin`): involutive homeomorphism swapping `0_+ ↔ 0_-`,
   non-separatedness, and vanishing of regular-function separation on every
   `conjDoubledOrigin`-invariant open containing `0_+`. -/
theorem main :
    -- (1) Affine Galois descent (Speiser's Lemma)
    (∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
        [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A),
      Function.Bijective (galoisDescentMap K L A hsem) ∧
      ∀ (σ : L ≃ₐ[K] L) (l : L) (a : galoisFixedSubalgebra K L A hsem),
        σ • galoisDescentMap K L A hsem (l ⊗ₜ[K] a) =
          galoisDescentMap K L A hsem ((σ l) ⊗ₜ[K] a)) ∧
    -- (2a) Functoriality of affine Galois descent
    (∀ (K L A B : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
        [MulSemiringAction (L ≃ₐ[K] L) A] (hsemA : IsGaloisSemilinear K L A)
        [CommRing B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
        [MulSemiringAction (L ≃ₐ[K] L) B] (hsemB : IsGaloisSemilinear K L B)
        (f : A →ₐ[L] B) (heq : ∀ (σ : L ≃ₐ[K] L) (a : A), f (σ • a) = σ • f a),
      (∀ z : L ⊗[K] galoisFixedSubalgebra K L A hsemA,
        f (galoisDescentMap K L A hsemA z) =
          galoisDescentMap K L B hsemB
            (Algebra.TensorProduct.map (AlgHom.id K L) (galoisFixedMap hsemA hsemB f heq) z)) ∧
      (Function.Bijective f ↔ Function.Bijective (galoisFixedMap hsemA hsemB f heq))) ∧
    -- (2b) Principal localization compatibility: (A_s)^G ≅ (A^G)_s for G-invariant s ∈ A^G
    (∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
        [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A)
        (s : galoisFixedSubalgebra K L A hsem),
      ∃ (act : MulSemiringAction (L ≃ₐ[K] L) (Localization.Away s.1))
        (hsemLoc : @IsGaloisSemilinear K L (Localization.Away s.1) _ _ _ _ _ act),
        (∀ (σ : L ≃ₐ[K] L) (a : A),
          @HSMul.hSMul _ _ _ (@instHSMul _ _ act.toSMul) σ (algebraMap A (Localization.Away s.1) a) =
            algebraMap A (Localization.Away s.1) (σ • a)) ∧
        Nonempty (Localization.Away s ≃ₐ[K]
          @galoisFixedSubalgebra K L (Localization.Away s.1) _ _ _ _ _ _ _ act hsemLoc)) ∧
    -- (3a) Orbit-in-affine cover criterion (separated sufficient condition)
    (∀ (G Y : Type) [Group G] [Fintype G] [MulAction G Y]
        (𝒜 : Set (Set Y)),
      (∀ (σ : G) {U : Set Y}, U ∈ 𝒜 → (fun y => σ • y) '' U ∈ 𝒜) →
      (∀ {U V : Set Y}, U ∈ 𝒜 → V ∈ 𝒜 → U ∩ V ∈ 𝒜) →
      (∀ y : Y, ∃ U ∈ 𝒜, ∀ σ : G, σ • y ∈ U) →
      ∀ y : Y, ∃ V ∈ 𝒜, y ∈ V ∧ ∀ σ : G, (fun z => σ • z) '' V = V) ∧
    -- (3b) Projective hyperplane avoidance over infinite fields
    (∀ (L : Type) [Field L] [Infinite L] (d : ℕ) (S : Finset (Fin (d + 1) → L)),
      (∀ v ∈ S, v ≠ 0) →
      ∃ H : Fin (d + 1) → L, ∀ v ∈ S, ∑ i : Fin (d + 1), H i * v i ≠ 0) ∧
    -- (4) Concrete C/R non-descent counterexample: DoubledOriginC with conjDoubledOrigin
    (originPlus ≠ originMinus ∧
      conjDoubledOrigin originPlus = originMinus ∧
      conjDoubledOrigin originMinus = originPlus ∧
      (∀ x : DoubledOriginC, conjDoubledOrigin (conjDoubledOrigin x) = x) ∧
      (∀ U : Set DoubledOriginC, IsDoubledOriginOpen U →
        IsDoubledOriginOpen (conjDoubledOrigin ⁻¹' U)) ∧
      (∀ U V : Set DoubledOriginC,
        IsDoubledOriginOpen U → originPlus ∈ U →
        IsDoubledOriginOpen V → originMinus ∈ V →
        ∃ p : PrimeSpectrum (Polynomial ℂ), p ≠ pointPrimeC 0 ∧ some p ∈ U ∩ V) ∧
      (∀ U : Set DoubledOriginC,
        IsDoubledOriginOpen U → originPlus ∈ U →
        conjDoubledOrigin ⁻¹' U = U →
        originMinus ∈ U ∧
        ∀ (a1 b1 a2 b2 : Polynomial ℂ),
          (∀ p ∈ chartPlus ⁻¹' U, b1 ∉ p.asIdeal) →
          (∀ p ∈ chartMinus ⁻¹' U, b2 ∉ p.asIdeal) →
          (∀ z : ℂ, z ≠ 0 → some (pointPrimeC z) ∈ U →
            a1.eval z * b2.eval z = a2.eval z * b1.eval z) →
          a1 * b2 = a2 * b1 ∧ a1.eval 0 * b2.eval 0 = a2.eval 0 * b1.eval 0)) := by
  sorry

end OMA.S_mo_277982
