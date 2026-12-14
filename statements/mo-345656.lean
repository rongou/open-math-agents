import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basic

/-!
# Classical Hecke Operators and the Affine Hecke Algebra of Type A₁

Formalization of MathOverflow 345656:
We formalize the two structural bridges between classical Hecke operators,
double-coset Hecke pairs, and the affine Hecke algebra of type `A₁~`:

1. **Positive Hecke Pair Theorem for `(GL₂(ℚ), SL₂(ℤ))`**: Every invertible
   matrix `g ∈ GL₂(ℚ)` commensurates `SL₂(ℤ)` (via a principal congruence
   subgroup of level `M²`), so `(GL₂(ℚ), SL₂(ℤ))` is a valid Hecke pair.
2. **Negative Hecke Pair Theorem for `(SL₂(K), SL₂(ℤ))` with irrational entries**
   (in particular `K = ℝ`): For any field `K` and any `ℤ`-irrational `α ∈ K`,
   the unipotent matrix `[[1, α], [0, 1]] ∈ SL₂(K)` does NOT commensurate
   `SL₂(ℤ)`, proving `(SL₂(ℝ), SL₂(ℤ))` is not a Hecke pair.
3. **Extended Affine `A₁~` Hecke Algebra & Satake–Hecke Identity**: In any
   unital associative `K`-algebra with `q + 1 ≠ 0` and generators `T₀, T₁, Ω`
   satisfying `(T₁ - q·1)(T₁ + 1) = 0`, `Ω² = 1`, `T₀ = Ω T₁ Ω`, the spherical
   idempotent `e = (q + 1)⁻¹(1 + T₁)` and spherical Hecke operators
   `T_p = (q + 1) e Ω e`, `T_{p²}^{prim} = (q + 1) e T₀ e`, and `T_{p^k}`
   satisfy the dual quadratic relation for `T₀`, `e² = e`, `T_p² = (T_{p²}^{prim} + e) + q·e`,
   `T_{p²} = T_{p²}^{prim} + e`, and spherical commutativity.
4. **Degree / Sublattice Count Character**: Any `K`-linear ring homomorphism
   `ε : A →+* K` with `ε(T₁) = q`, `ε(Ω) = 1` satisfies `ε(T₀) = q`, `ε(e) = 1`,
   and `ε(T_{p^k}) = ∑_{j=0}^k q^j` (matching `σ₁(p^k)` at `q = p`).
-/

namespace OMA.S_mo_345656

/-- Explicit determinant of a `2 × 2` matrix. -/
def det2 {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Membership of a `2 × 2` matrix over `R` in the image of `SL₂(ℤ)`. -/
def IsSL2Z {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) : Prop :=
  (∃ Z : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j : Fin 2, (Z i j : R) = M i j) ∧ det2 M = 1

/-- Finite-index commensurability `[SL₂(ℤ) : SL₂(ℤ) ∩ g SL₂(ℤ) g⁻¹] < ∞`
    for an invertible `2 × 2` matrix pair `(g, gInv)`. -/
def IsCommensurableSL2Z {R : Type*} [Ring R]
    (g gInv : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ (N : ℕ) (φ : {h : Matrix (Fin 2) (Fin 2) R // IsSL2Z h} → Fin N),
    ∀ a b : {h : Matrix (Fin 2) (Fin 2) R // IsSL2Z h},
      φ a = φ b → ∃ c : Matrix (Fin 2) (Fin 2) R,
        IsSL2Z c ∧ a.1 * c = b.1 ∧ IsSL2Z (gInv * c * g)

/-- The spherical idempotent `e = (q + 1)⁻¹ • (1 + T₁)` in the affine `A₁~` Hecke algebra. -/
def sphericalIdem {K A : Type*} [Field K] [Ring A] [Algebra K A] (q : K) (T₁ : A) : A :=
  (q + 1)⁻¹ • ((1 : A) + T₁)

/-- The spherical prime Hecke operator `T_p = (q + 1) • (e * Ω * e)`. -/
def heckeOpP {K A : Type*} [Field K] [Ring A] [Algebra K A] (q : K) (T₁ Ω : A) : A :=
  (q + 1) • (sphericalIdem q T₁ * Ω * sphericalIdem q T₁)

/-- The primitive degree-2 spherical operator `T_{p²}^{prim} = (q + 1) • (e * T₀ * e)`. -/
def heckeOpPrimP2 {K A : Type*} [Field K] [Ring A] [Algebra K A] (q : K) (T₀ T₁ : A) : A :=
  (q + 1) • (sphericalIdem q T₁ * T₀ * sphericalIdem q T₁)

/-- The classical prime-power Hecke operator sequence `T_{p^k}` defined by
    `T_{p⁰} = e`, `T_{p¹} = T_p`, and `T_{p^{k+2}} = T_p * T_{p^{k+1}} - q • T_{p^k}`. -/
def heckeOpPow {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (q : K) (T₁ Ω : A) : ℕ → A
  | 0 => sphericalIdem q T₁
  | 1 => heckeOpP q T₁ Ω
  | k + 2 => heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω (k + 1) - q • heckeOpPow q T₁ Ω k

theorem main :
    (∀ g gInv : Matrix (Fin 2) (Fin 2) ℚ,
      g * gInv = 1 → gInv * g = 1 → IsCommensurableSL2Z g gInv) ∧
    (∀ {K : Type} [Field K] (α : K),
      (∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : K) * α ≠ (k : K)) →
      let g : Matrix (Fin 2) (Fin 2) K :=
        fun i j => if i = 0 ∧ j = 1 then α else if i = j then 1 else 0
      let gInv : Matrix (Fin 2) (Fin 2) K :=
        fun i j => if i = 0 ∧ j = 1 then -α else if i = j then 1 else 0
      det2 g = 1 ∧ g * gInv = 1 ∧ gInv * g = 1 ∧ ¬ IsCommensurableSL2Z g gInv) ∧
    (∀ {K A : Type} [Field K] [Ring A] [Algebra K A]
      (q : K) (hq : q + 1 ≠ 0) (T₀ T₁ Ω : A),
      (T₁ - q • (1 : A)) * (T₁ + 1) = 0 →
      Ω * Ω = 1 →
      T₀ = Ω * T₁ * Ω →
      ((T₀ - q • (1 : A)) * (T₀ + 1) = 0 ∧
       sphericalIdem q T₁ * sphericalIdem q T₁ = sphericalIdem q T₁ ∧
       T₁ * sphericalIdem q T₁ = q • sphericalIdem q T₁ ∧
       sphericalIdem q T₁ * T₁ = q • sphericalIdem q T₁ ∧
       heckeOpP q T₁ Ω * heckeOpP q T₁ Ω =
         (heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁) + q • sphericalIdem q T₁ ∧
       heckeOpPow q T₁ Ω 2 = heckeOpPrimP2 q T₀ T₁ + sphericalIdem q T₁ ∧
       (∀ k : ℕ,
         sphericalIdem q T₁ * heckeOpPow q T₁ Ω k = heckeOpPow q T₁ Ω k ∧
         heckeOpPow q T₁ Ω k * sphericalIdem q T₁ = heckeOpPow q T₁ Ω k ∧
         heckeOpP q T₁ Ω * heckeOpPow q T₁ Ω k =
           heckeOpPow q T₁ Ω k * heckeOpP q T₁ Ω) ∧
       (∀ (ε : A →+* K),
         (∀ (c : K) (a : A), ε (c • a) = c * ε a) →
         ε T₁ = q → ε Ω = 1 →
         ε T₀ = q ∧ ε (sphericalIdem q T₁) = 1 ∧
         ∀ k : ℕ, ε (heckeOpPow q T₁ Ω k) = ∑ j ∈ Finset.range (k + 1), q ^ j))) := by
  sorry

end OMA.S_mo_345656
