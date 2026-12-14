import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_226810

/-- Functor-of-points algebraic map from an affine `k`-scheme `Spec A` to `GL₁`:
a natural transformation `(A →ₐ[k] R) → Rˣ` over all commutative `k`-algebras `R`. -/
def IsNaturalSpecMap (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], (A →ₐ[k] R) → Rˣ) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (φ : A →ₐ[k] R),
    ξ S (f.comp φ) = Units.map f.toMonoidHom (ξ R φ)

/-- Functor-of-points 1-dimensional algebraic representation (character) of `𝔾_{m,k}`:
a natural family of group homomorphisms `ξ_R : Rˣ →* Rˣ` for all commutative `k`-algebras `R`. -/
def IsAlgChar (k : Type) [CommRing k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : Rˣ),
    ξ S (Units.map f.toMonoidHom x) = Units.map f.toMonoidHom (ξ R x)

/-- The canonical integer-power algebraic character `x ↦ x ^ n` of `𝔾_{m,k}`. -/
def powChar (k : Type) [CommRing k] (n : Int) :
    ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ :=
  fun _ _ _ =>
    { toFun := fun x => x ^ n
      map_one' := one_zpow n
      map_mul' := fun x y => mul_zpow x y n }

/-- The real-points homomorphism `ℝˣ →* ℂˣ` sending `x ↦ (|x| : ℂ)`. -/
noncomputable def absCharC : ℝˣ →* ℂˣ where
  toFun x :=
    Units.mk0 ((|x.1| : ℝ) : ℂ) (by
      rw [Complex.ofReal_ne_zero]
      exact abs_ne_zero.mpr x.ne_zero)
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp [abs_mul, Complex.ofReal_mul]

/-- Exact characterization of algebraic representations over `ℂ` (and any integral domain `k`)
and refutation of the conjecture that they coincide with representations of `G(ℝ)` or `G(ℂ)`:
1. Yoneda characterization: a functorial family `ξ_R : (A →ₐ[k] R) → Rˣ` on an affine
   `k`-scheme `Spec A` is algebraic (`IsNaturalSpecMap`) iff it is given by evaluating
   a unique regular unit `u ∈ Aˣ`.
2. Exact classification for `𝔾_{m,k}`: for every `n : ℤ`, `powChar k n` is an algebraic
   character; conversely, over any integral domain `k`, every algebraic character
   `ξ` of `𝔾_{m,k}` equals `powChar k n` for a unique `n : ℤ`.
3. Non-algebraic counterexample on `𝔾_m(ℂ) = ℂˣ`: complex conjugation `starRingEnd ℂ`
   induces a group homomorphism `ℂˣ →* ℂˣ` that does not arise from any algebraic
   character `ξ` of `𝔾_{m,ℂ}`.
4. Non-algebraic counterexample on `𝔾_m(ℝ) = ℝˣ`: `absCharC : ℝˣ →* ℂˣ` (`x ↦ |x|`)
   does not arise from restricting any algebraic character `ξ` of `𝔾_{m,ℂ}` to `ℝˣ`. -/
theorem main :
    (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
      (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], (A →ₐ[k] R) → Rˣ),
      IsNaturalSpecMap k A ξ ↔
        ∃! u : Aˣ, ∀ (R : Type) [CommRing R] [Algebra k R] (φ : A →ₐ[k] R),
          ξ R φ = Units.map φ.toMonoidHom u) ∧
    (∀ (k : Type) [CommRing k] (n : Int), IsAlgChar k (powChar k n)) ∧
    (∀ (k : Type) [CommRing k] [IsDomain k]
      (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ),
      IsAlgChar k ξ →
        ∃! n : Int, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
          ξ R x = x ^ n) ∧
    (¬ ∃ (ξ : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Rˣ →* Rˣ),
      IsAlgChar ℂ ξ ∧
      ξ ℂ = Units.map (starRingEnd ℂ).toMonoidHom) ∧
    (¬ ∃ (ξ : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Rˣ →* Rˣ),
      IsAlgChar ℂ ξ ∧
      ∀ x : ℝˣ, ξ ℂ (Units.map Complex.ofRealHom.toMonoidHom x) = absCharC x) := by
  sorry

end OMA.S_mo_226810
