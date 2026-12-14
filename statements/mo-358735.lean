import Mathlib.Algebra.Regular.SMul
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Rat.Defs

/-!
# Local Complete Intersection, Regular Sequences, and Koszul Complexes (MO 358735)

We formalize the core commutative-algebraic relationships between regular sequences,
exactness of the Koszul complex (quasi-isomorphism to the quotient ring), localization,
and global-vs-local subtleties in polynomial rings:

1. Rank-1 Koszul complex: `0 → R →(· f) R → R / (f) → 0` is exact iff `f` is a non-zero-divisor
   (`IsSMulRegular R f`).
2. Rank-2 Koszul complex: for any `f₁, f₂ ∈ R`, `0 → R →(d₂) R × R →(d₁) R → R / (f₁, f₂) → 0`
   always satisfies `d₁ ∘ d₂ = 0` and `ker(mk) = im(d₁)`, and is exact whenever `(f₁, f₂)` is a
   regular sequence (`IsRegSeq2 R f₁ f₂`).
3. Localization preserves regular sequences: if `(f₁, f₂)` is a regular sequence in `R`, then its
   image in `Localization S` is a regular sequence for every submonoid `S : Submonoid R`
   (so a global regular section implies local complete intersection at every localization).
4. Concrete polynomial-ring witnesses:
   (a) In `ℚ[X, Y]`, `(X², X Y)` has injective `d₂` yet fails Koszul exactness (`H₁ ≠ 0`).
   (b) In `ℚ[X, Y, Z]`, `(X, Y (1 - X), Z (1 - X))` is a length-3 regular sequence, whereas its
       permutation `(Y (1 - X), Z (1 - X), X)` is not a regular sequence.
-/

namespace OMA.S_mo_358735

def IsRegSeq2 (R : Type) [CommRing R] (f₁ f₂ : R) : Prop :=
  IsSMulRegular R f₁ ∧
    IsSMulRegular (R ⧸ Ideal.span ({f₁} : Set R)) f₂

def IsRegSeq3 (R : Type) [CommRing R] (f₁ f₂ f₃ : R) : Prop :=
  IsSMulRegular R f₁ ∧
    IsSMulRegular (R ⧸ Ideal.span ({f₁} : Set R)) f₂ ∧
    IsSMulRegular (R ⧸ Ideal.span ({f₁, f₂} : Set R)) f₃

def koszulD1 {R : Type} [CommRing R] (f₁ f₂ : R) (v : R × R) : R :=
  f₁ * v.1 + f₂ * v.2

def koszulD2 {R : Type} [CommRing R] (f₁ f₂ : R) (c : R) : R × R :=
  (-f₂ * c, f₁ * c)

def part1_koszul_rank1_iff_regular : Prop :=
  ∀ (R : Type) [CommRing R] (f : R),
    (Function.Injective (fun x : R => f * x) ∧
      ∀ y : R, Ideal.Quotient.mk (Ideal.span ({f} : Set R)) y = 0 ↔ ∃ x : R, f * x = y) ↔
      IsSMulRegular R f

def part2_koszul_rank2_regular_seq_exact : Prop :=
  ∀ (R : Type) [CommRing R] (f₁ f₂ : R),
    (∀ c : R, koszulD1 f₁ f₂ (koszulD2 f₁ f₂ c) = 0) ∧
    (∀ y : R,
      Ideal.Quotient.mk (Ideal.span ({f₁, f₂} : Set R)) y = 0 ↔
        ∃ v : R × R, koszulD1 f₁ f₂ v = y) ∧
    (IsRegSeq2 R f₁ f₂ →
      Function.Injective (koszulD2 f₁ f₂) ∧
      ∀ v : R × R, koszulD1 f₁ f₂ v = 0 → ∃ c : R, koszulD2 f₁ f₂ c = v)

def part3_localization_preserves_regular_seq : Prop :=
  ∀ (R : Type) [CommRing R] (S : Submonoid R) (f₁ f₂ : R),
    IsRegSeq2 R f₁ f₂ →
    IsRegSeq2 (Localization S)
      (algebraMap R (Localization S) f₁)
      (algebraMap R (Localization S) f₂)

def part4_nonregular_koszul_and_permutation_phenomena : Prop :=
  (let f₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2
   let f₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
   Function.Injective (koszulD2 f₁ f₂) ∧
     ∃ v : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ,
       koszulD1 f₁ f₂ v = 0 ∧ ∀ c, koszulD2 f₁ f₂ c ≠ v) ∧
  (let g₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
   let g₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1 * (1 - MvPolynomial.X 0)
   let g₃ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2 * (1 - MvPolynomial.X 0)
   IsRegSeq3 (MvPolynomial (Fin 3) ℚ) g₁ g₂ g₃ ∧
     ¬ IsRegSeq3 (MvPolynomial (Fin 3) ℚ) g₂ g₃ g₁)

theorem main :
    part1_koszul_rank1_iff_regular ∧
    part2_koszul_rank2_regular_seq_exact ∧
    part3_localization_preserves_regular_seq ∧
    part4_nonregular_koszul_and_permutation_phenomena := by
  sorry

end OMA.S_mo_358735
