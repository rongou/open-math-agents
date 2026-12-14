import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Conj

/-!
# Representation Theory of `GL₂(ℤ/nℤ)` and `PGL₂(ℤ/nℤ)` (`mo-368978`)

Formalization of MathOverflow 368978 (*Representation theory of `GL₂(ℤ/nℤ)`*):

Establishes from first principles the core structural and character-theoretic invariants
governing the characteristic-0 representation theory of `GL₂(ℤ/nℤ)` and `PGL₂(ℤ/nℤ)`:

1. **CRT Product Decomposition**: For coprime `m, n : ℕ`, there is a group isomorphism
   `GL₂(ℤ/(mn)ℤ) ≃* GL₂(ℤ/mℤ) × GL₂(ℤ/nℤ)`, reducing irreducible representations (their
   counts, dimensions, and fields of definition) multiplicatively to prime powers `ℤ/pᵏℤ`.
2. **Exact Group Order of `GL₂(F)`**: For every finite field `F` of cardinality `q` (in
   particular `F = ℤ/pℤ`), `|GL₂(F)| = q (q - 1)² (q + 1)`.
3. **Exact Number of Irreducible Representations of `GL₂(F)` (`q² - 1`)**: By `2 × 2`
   Rational Canonical Form, every `A ∈ GL₂(F)` is conjugate either to a unique scalar matrix
   `a I₂` (`a ∈ Fˣ`) or to a unique companion matrix `C(t, d)` (`t ∈ F`, `d ∈ Fˣ`), yielding
   an explicit bijection `Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (GL₂(F))` of cardinality `q² - 1`.
4. **Center and Projective Conjugacy Classes of `PGL₂(F)` (`q + 2` for odd `q`)**: The
   center of `GL₂(F)` consists precisely of scalar matrices `{a I₂ : a ∈ Fˣ}` (order `q - 1`),
   and when `2 ≠ 0` in `F`, projective conjugacy classes of `GL₂(F)` (i.e. conjugacy classes
   of `PGL₂(F)`) are parametrized bijectively by `Unit ⊕ Fˣ ⊕ Bool` (cardinality `q + 2`).
5. **Burnside Dimension Sum-of-Squares Identities**: For the 4 irreducible representation
   families of `GL₂(𝔽_q)` (dimensions `1, q, q + 1, q - 1` with counts
   `q - 1, q - 1, (q - 1)(q - 2)/2, q(q - 1)/2`) and of `PGL₂(𝔽_q)` for odd `q` (counts
   `2, 2, (q - 3)/2, (q - 1)/2`), the counts sum to `q² - 1` and `q + 2` and the sums of
   squared dimensions equal `|GL₂(𝔽_q)| = q(q - 1)²(q + 1)` and `|PGL₂(𝔽_q)| = q(q - 1)(q + 1)`.
-/

namespace OMA.S_mo_368978

/-- Projective conjugacy in `GL₂(F)` (conjugacy in `PGL₂(F) = GL₂(F)/Fˣ`): `B = a • (P A P⁻¹)`. -/
def IsProjConj {F : Type*} [Field F] (A B : Matrix.GeneralLinearGroup (Fin 2) F) : Prop :=
  ∃ (a : Fˣ) (P : Matrix.GeneralLinearGroup (Fin 2) F),
    (B : Matrix (Fin 2) (Fin 2) F) = a.1 • ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F)

/-- Core representation-theoretic invariants of `GL₂(ℤ/nℤ)` and `PGL₂(ℤ/nℤ)`. -/
theorem main :
    (∀ {m n : ℕ}, Nat.Coprime m n →
      Nonempty (Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n)) ≃*
        Matrix.GeneralLinearGroup (Fin 2) (ZMod m) ×
          Matrix.GeneralLinearGroup (Fin 2) (ZMod n))) ∧
    (∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      Fintype.card (Matrix.GeneralLinearGroup (Fin 2) F) =
        Fintype.card F * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1)) ∧
    ((∀ {F : Type*} [Field F],
        Nonempty (Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (Matrix.GeneralLinearGroup (Fin 2) F))) ∧
      (∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card (Fˣ ⊕ (F × Fˣ)) = Fintype.card F ^ 2 - 1)) ∧
    ((∀ {F : Type*} [Field F] (A : Matrix.GeneralLinearGroup (Fin 2) F),
        (∀ B : Matrix.GeneralLinearGroup (Fin 2) F, A * B = B * A) ↔
          ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • (1 : Matrix (Fin 2) (Fin 2) F)) ∧
      (∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F], (2 : F) ≠ 0 →
        (∃ ψ : Unit ⊕ Fˣ ⊕ Bool → Matrix.GeneralLinearGroup (Fin 2) F,
          (∀ A, ∃ x, IsProjConj A (ψ x)) ∧
          (∀ x y, IsProjConj (ψ x) (ψ y) ↔ x = y)) ∧
        Fintype.card (Unit ⊕ Fˣ ⊕ Bool) = Fintype.card F + 2)) ∧
    ((∀ q : ℕ, 2 ≤ q →
        (q - 1) + (q - 1) + (q - 1) * (q - 2) / 2 + q * (q - 1) / 2 = q ^ 2 - 1 ∧
        (q - 1) * 1 ^ 2 + (q - 1) * q ^ 2 +
          ((q - 1) * (q - 2) / 2) * (q + 1) ^ 2 +
          (q * (q - 1) / 2) * (q - 1) ^ 2 = q * (q - 1) ^ 2 * (q + 1)) ∧
      (∀ q : ℕ, 3 ≤ q → q % 2 = 1 →
        2 + 2 + (q - 3) / 2 + (q - 1) / 2 = q + 2 ∧
        2 * 1 ^ 2 + 2 * q ^ 2 + ((q - 3) / 2) * (q + 1) ^ 2 + ((q - 1) / 2) * (q - 1) ^ 2 =
          q * (q - 1) * (q + 1))) := by
  sorry

end OMA.S_mo_368978
