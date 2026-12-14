import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Defs

/-!
# The Mirabolic Subgroup of GL_n (MO 196006)

For any commutative ring `R` and `n : Nat`, the mirabolic subgroup `P_{n+1}(R) ⊆ GL_{n+1}(R)`
consists of all invertible `(n + 1) × (n + 1)` matrices whose bottom row is `(0, ..., 0, 1)`.

The Bernstein--Zelevinsky miracle explaining why `P_{n+1}` governs Kirillov models, Shalika
Fourier expansions, and multiplicity one for `GL_n` rests on four exact structural facts
formalized here directly on `Matrix (Fin (n + 1)) (Fin (n + 1))`:

1. **Subgroup closure**: `P_{n+1}(R)` contains `1` and is closed under matrix multiplication
   and matrix inversion.
2. **Semidirect product `P_{n+1}(R) ≅ R^n ⋊ GL_n(R)`**: The unipotent radical
   `u(v) = [[I_n, v], [0, 1]]` and Levi subgroup `l(A) = [[A, 0], [0, 1]]` are injective
   homomorphisms into `P_{n+1}(R)`, conjugation of `u(v)` by `l(A)` is the standard vector
   representation `u(A v)`, and every mirabolic matrix factors uniquely as `u(v) * l(A)` with
   `A ∈ GL_n(R)`.
3. **Two-orbit miracle on the dual `(K^{n+1})*`**: Over any field `K`, the right contragredient
   action `ξ ↦ ξ A` of `GL_{n+1}(K)` preserves nonzero covectors and acts transitively on
   `(K^{n+1})* \ {0}`, yielding exactly two orbits `{0}` and `(K^{n+1})* \ {0}`.
4. **Recursive stabilizer miracle**: Over any commutative ring `R`, the stabilizer in
   `GL_{n+1}(R)` of the standard nonzero covector `e_{n+1}* = (0, ..., 0, 1)` is precisely
   the mirabolic subgroup `P_{n+1}(R)`, closing the Bernstein--Zelevinsky induction
   `P_{n+1} -> P_n -> ... -> P_1`.
-/

namespace OMA.S_mo_196006

/-- Standard last dual basis vector `(0, ..., 0, 1)` in `Fin (n + 1) → R`. -/
def eLast (n : Nat) (R : Type) [Zero R] [One R] : Fin (n + 1) → R :=
  fun j => if j = Fin.last n then 1 else 0

/-- Membership in the mirabolic subgroup `P_{n+1}(R) ⊆ GL_{n+1}(R)`: invertible matrices
whose bottom row is `(0, ..., 0, 1)`. -/
def IsMirabolic {n : Nat} {R : Type} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  (∀ j : Fin (n + 1), M (Fin.last n) j = eLast n R j) ∧ IsUnit M

/-- Unipotent radical embedding `u(v) = [[I_n, v], [0, 1]]` of `(R^n, +)` into `P_{n+1}(R)`. -/
def unipotentEmbed {n : Nat} {R : Type} [Zero R] [One R]
    (v : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j =>
    if hi : i.val < n then
      if j.val < n then (if i = j then 1 else 0) else v ⟨i.val, hi⟩
    else
      eLast n R j

/-- Levi embedding `l(A) = [[A, 0], [0, 1]]` of `GL_n(R)` into `P_{n+1}(R)`. -/
def leviEmbed {n : Nat} {R : Type} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      eLast n R j

theorem main :
    (∀ (n : Nat) (R : Type) [CommRing R],
      IsMirabolic (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
      (∀ M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
        IsMirabolic M → IsMirabolic N → IsMirabolic (M * N)) ∧
      (∀ M Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
        IsMirabolic M → M * Minv = 1 → Minv * M = 1 → IsMirabolic Minv)) ∧
    (∀ (n : Nat) (R : Type) [CommRing R],
      unipotentEmbed (0 : Fin n → R) = 1 ∧
      (∀ v w : Fin n → R,
        unipotentEmbed (v + w) = unipotentEmbed v * unipotentEmbed w) ∧
      (∀ v : Fin n → R, IsMirabolic (unipotentEmbed v)) ∧
      (∀ v w : Fin n → R, unipotentEmbed v = unipotentEmbed w → v = w) ∧
      leviEmbed (1 : Matrix (Fin n) (Fin n) R) = 1 ∧
      (∀ A B : Matrix (Fin n) (Fin n) R,
        leviEmbed (A * B) = leviEmbed A * leviEmbed B) ∧
      (∀ A : Matrix (Fin n) (Fin n) R, IsUnit A → IsMirabolic (leviEmbed A)) ∧
      (∀ A B : Matrix (Fin n) (Fin n) R, leviEmbed A = leviEmbed B → A = B) ∧
      (∀ (A Ainv : Matrix (Fin n) (Fin n) R) (v : Fin n → R),
        A * Ainv = 1 →
        leviEmbed A * unipotentEmbed v * leviEmbed Ainv =
          unipotentEmbed (Matrix.mulVec A v)) ∧
      (∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
        IsMirabolic M ↔
          ∃ (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R),
            IsUnit A ∧ M = unipotentEmbed v * leviEmbed A ∧
            ∀ (v' : Fin n → R) (A' : Matrix (Fin n) (Fin n) R),
              M = unipotentEmbed v' * leviEmbed A' → v' = v ∧ A' = A)) ∧
    (∀ (n : Nat) (K : Type) [Field K],
      (∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ξ : Fin (n + 1) → K),
        IsUnit A → ξ ≠ 0 → Matrix.vecMul ξ A ≠ 0) ∧
      (∀ ξ η : Fin (n + 1) → K, ξ ≠ 0 → η ≠ 0 →
        ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
          IsUnit A ∧ Matrix.vecMul ξ A = η)) ∧
    (∀ (n : Nat) (R : Type) [CommRing R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      IsUnit A → (Matrix.vecMul (eLast n R) A = eLast n R ↔ IsMirabolic A)) := by
  sorry

end OMA.S_mo_196006
