import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Complex.Basic

/-!
# Conjugation Action of `Gal(s̄/s)` on the Tame Ramification Group (MO 348091, SGA 7-1 Exp. I (0.3.1))

Let `L / K` be a field extension, `π ∈ K` a nonzero uniformizer, `ϖ ∈ L` an `n`-th root of `π`
(`ϖ ^ n = algebraMap K L π`), and `I ≤ (L ≃ₐ[K] L)` an inertia subgroup acting trivially on the
`n`-th roots of unity `rootsOfUnity n L`. The canonical level-`n` tame character is
`tameCharVal ϖ τ = τ ϖ / ϖ`.

We formalize Deligne's theorem (SGA 7-1, Exposé I, (0.3.1)) in four parts:
1. `tameCharVal ϖ` lands in `rootsOfUnity n L`, is a group homomorphism on `I`, is independent of
   the choice of `n`-th root `ϖ`, and is invariant under scaling the uniformizer by `I`-invariant
   `n`-th powers `v ^ n = algebraMap K L u`.
2. Conjugation equivariance: for any `g : L ≃ₐ[K] L` and `τ ∈ I`,
   `tameCharVal ϖ (g * τ * g⁻¹) = g (tameCharVal ϖ τ)`, and this action depends only on the coset
   `g I` (i.e. factors through the residue Galois group `Gal(s̄/s)`).
3. Compatibility with the inverse system `ℤ̂(1) = lim← μ_n`: for `ϖ ^ (m * n) = algebraMap K L π`,
   `(tameCharVal ϖ τ) ^ m = tameCharVal (ϖ ^ m) τ`.
4. Arithmetic Frobenius cyclotomic law (`g(ζ) = ζ ^ q` implies `tameCharVal ϖ (g * τ * g⁻¹) =
   (tameCharVal ϖ τ) ^ q`), together with a concrete nontrivial witness over `RatFunc ℂ`
   (`ℂ(T) / ℝ(T³)`) where complex conjugation inverts the tame inertia generator (`g * τ * g⁻¹ ≠ τ`).
-/

namespace OMA.S_mo_348091

noncomputable def tameCharVal {K L : Type} [Field K] [Field L] [Algebra K L]
    (ϖ : L) (τ : L ≃ₐ[K] L) : L :=
  τ ϖ / ϖ

def FixesRootsOfUnity {K L : Type} [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] (I : Subgroup (L ≃ₐ[K] L)) : Prop :=
  ∀ τ ∈ I, ∀ ζ : rootsOfUnity n L, τ ((ζ : Lˣ) : L) = ((ζ : Lˣ) : L)

def part1_tame_character_hom_and_independence : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
    (π : K) (ϖ : L) (I : Subgroup (L ≃ₐ[K] L)),
    π ≠ 0 → ϖ ^ n = algebraMap K L π → FixesRootsOfUnity n I →
    (∀ τ ∈ I, (tameCharVal ϖ τ) ^ n = 1) ∧
    (∀ τ₁ ∈ I, ∀ τ₂ ∈ I, tameCharVal ϖ (τ₁ * τ₂) = tameCharVal ϖ τ₁ * tameCharVal ϖ τ₂) ∧
    (∀ ϖ' : L, ϖ' ^ n = algebraMap K L π → ∀ τ ∈ I, tameCharVal ϖ' τ = tameCharVal ϖ τ) ∧
    (∀ (u : K) (v : L), u ≠ 0 → v ^ n = algebraMap K L u → (∀ τ ∈ I, τ v = v) →
      ∀ τ ∈ I, tameCharVal (v * ϖ) τ = tameCharVal ϖ τ)

def part2_conjugation_equivariance_deligne : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
    (π : K) (ϖ : L) (I : Subgroup (L ≃ₐ[K] L)),
    π ≠ 0 → ϖ ^ n = algebraMap K L π → FixesRootsOfUnity n I →
    (∀ (g : L ≃ₐ[K] L) (τ : L ≃ₐ[K] L), τ ∈ I →
      tameCharVal ϖ (g * τ * g⁻¹) = g (tameCharVal ϖ τ)) ∧
    (∀ (g₁ g₂ : L ≃ₐ[K] L) (τ : L ≃ₐ[K] L), g₁⁻¹ * g₂ ∈ I → τ ∈ I →
      g₁ (tameCharVal ϖ τ) = g₂ (tameCharVal ϖ τ))

def part3_compatibility_inverse_system : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (m n : ℕ) [NeZero m] [NeZero n]
    (π : K) (ϖ : L) (I : Subgroup (L ≃ₐ[K] L)),
    π ≠ 0 → ϖ ^ (m * n) = algebraMap K L π → FixesRootsOfUnity (m * n) I →
    ∀ τ ∈ I, (tameCharVal ϖ τ) ^ m = tameCharVal (ϖ ^ m) τ

def part4_frobenius_law_and_nontrivial_witness : Prop :=
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n q : ℕ) [NeZero n]
      (π : K) (ϖ : L) (I : Subgroup (L ≃ₐ[K] L)) (g : L ≃ₐ[K] L),
      π ≠ 0 → ϖ ^ n = algebraMap K L π → FixesRootsOfUnity n I →
      (∀ ζ : rootsOfUnity n L, g ((ζ : Lˣ) : L) = ((ζ : Lˣ) : L) ^ q) →
      ∀ τ ∈ I, tameCharVal ϖ (g * τ * g⁻¹) = (tameCharVal ϖ τ) ^ q) ∧
  (∃ (K : Subfield (RatFunc ℂ)) (π : K) (I : Subgroup (RatFunc ℂ ≃ₐ[K] RatFunc ℂ))
      (g τ : RatFunc ℂ ≃ₐ[K] RatFunc ℂ),
      π ≠ 0 ∧ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) ^ 3 = algebraMap K (RatFunc ℂ) π ∧
      FixesRootsOfUnity 3 I ∧ τ ∈ I ∧
      g * τ * g⁻¹ ≠ τ ∧
      tameCharVal (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) (g * τ * g⁻¹) =
        (tameCharVal (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) τ)⁻¹)

theorem main :
    part1_tame_character_hom_and_independence ∧
    part2_conjugation_equivariance_deligne ∧
    part3_compatibility_inverse_system ∧
    part4_frobenius_law_and_nontrivial_witness := by
  sorry

end OMA.S_mo_348091
