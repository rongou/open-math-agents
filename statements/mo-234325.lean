import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat

open scoped BigOperators

namespace OMA.S_mo_234325

/-- Structure constants of an `m`-dimensional Lie algebra over a field `k` in a fixed basis:
`[e_i, e_j] = ∑ s, c i j s • e_s`, satisfying skew-symmetry and the Jacobi identity. -/
structure LieStruct (k : Type) [Field k] (m : ℕ) where
  c : Fin m → Fin m → Fin m → k
  skew : ∀ i j s, c i j s = -c j i s
  jacobi : ∀ i j l t,
    ∑ s : Fin m, (c i j s * c s l t + c j l s * c s i t + c l i s * c s j t) = 0

/-- A bilinear form `B` on a Lie algebra `L` is skew-symmetric. -/
def IsSkew {k : Type} [Field k] {m : ℕ} (B : Fin m → Fin m → k) : Prop :=
  ∀ i j, B i j = -B j i

/-- `R` is the two-sided matrix inverse of `B` in `Mat_m(k)`. -/
def IsMatInv {k : Type} [Field k] {m : ℕ} (B R : Fin m → Fin m → k) : Prop :=
  (∀ i j, ∑ a : Fin m, B i a * R a j = if i = j then 1 else 0) ∧
  (∀ i j, ∑ a : Fin m, R i a * B a j = if i = j then 1 else 0)

/-- The Lie algebra 2-cocycle condition for a skew-symmetric form `B` on `L`:
`B([e_i, e_j], e_l) + B([e_j, e_l], e_i) + B([e_l, e_i], e_j) = 0`. -/
def Is2Cocycle {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (B : Fin m → Fin m → k) : Prop :=
  IsSkew B ∧
  ∀ i j l, ∑ s : Fin m, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j) = 0

/-- The Classical Yang-Baxter Equation (CYBE) `[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] = 0`
in basis coordinates for a skew-symmetric 2-tensor `r = ∑ p q, R p q • (e_p ⊗ e_q)`. -/
def IsCYBE {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (R : Fin m → Fin m → k) : Prop :=
  IsSkew R ∧
  ∀ a b c,
    ∑ p : Fin m, ∑ q : Fin m,
      (R p b * R q c * L.c p q a +
       R a p * R q c * L.c p q b +
       R a p * R b q * L.c p q c) = 0

/-- The coboundary 2-form `B_ℓ(e_i, e_j) = ℓ([e_i, e_j])` associated to a linear functional
`ℓ : Fin m → k` (defines a Frobenius structure when non-degenerate). -/
def coboundaryForm {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (ℓ : Fin m → k) :
    Fin m → Fin m → k :=
  fun i j => ∑ s : Fin m, L.c i j s * ℓ s

/-- Elements of the Lie algebra `sl₃(ℚ)`: `3 × 3` traceless matrices over `ℚ`. -/
structure SL3 where
  entry : Fin 3 → Fin 3 → ℚ
  trace_zero : entry 0 0 + entry 1 1 + entry 2 2 = 0

/-- Matrix commutator `[A, B] = A B - B A` on `3 × 3` matrices over `ℚ`. -/
def sl3Comm (A B : SL3) (u v : Fin 3) : ℚ :=
  ∑ w : Fin 3, (A.entry u w * B.entry w v - B.entry u w * A.entry w v)

/-- An explicit realization of `L : LieStruct ℚ m` as an `m`-dimensional Lie subalgebra
of `sl₃(ℚ)`: linearly independent basis matrices `e : Fin m → SL3` whose commutators match `L.c`. -/
def IsSL3Subalgebra {m : ℕ} (L : LieStruct ℚ m) (e : Fin m → SL3) : Prop :=
  (∀ f : Fin m → ℚ, (∀ u v : Fin 3, ∑ i : Fin m, f i * (e i).entry u v = 0) → ∀ i, f i = 0) ∧
  (∀ i j u v, sl3Comm (e i) (e j) u v = ∑ s : Fin m, L.c i j s * (e s).entry u v)

/-- Complete constructive answer to `mo-234325` (Writing down explicit solutions of the
Classical Yang-Baxter Equation for `sl₃` from Stolin's quasi-Frobenius subalgebras):
1. (Drinfeld-Stolin correspondence) For any field `k`, any `m`-dimensional Lie algebra `L`,
   and any pair of skew-symmetric mutually inverse matrices `(B, R)`, `B` is a 2-cocycle
   (quasi-Frobenius structure) if and only if `R` defines a skew-symmetric solution of the CYBE.
2. (Frobenius construction) For any linear functional `ℓ`, `coboundaryForm L ℓ` is always a
   2-cocycle, so whenever it is invertible its inverse `R` automatically solves the CYBE.
3. (Explicit 2D Stolin solution in `sl₃(ℚ)`) The 2-dimensional Frobenius subalgebra
   `span{diag(1,-1,0), E₁₂} ⊂ sl₃(ℚ)` yields the explicit Jordanian r-matrix `R₂ = B₂⁻¹`
   solving the CYBE.
4. (Explicit 4D Stolin solution in `sl₃(ℚ)`) The 4-dimensional Frobenius subalgebra
   `span{diag(1,0,-1), E₁₃, E₁₂, E₂₃} ⊂ sl₃(ℚ)` yields the explicit 4D Stolin r-matrix
   `R₄ = B₄⁻¹` solving the CYBE. -/
theorem main :
    (∀ {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (B R : Fin m → Fin m → k),
      IsSkew B → IsSkew R → IsMatInv B R →
      (Is2Cocycle L B ↔ IsCYBE L R)) ∧
    (∀ {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (ℓ : Fin m → k),
      Is2Cocycle L (coboundaryForm L ℓ) ∧
      ∀ R, IsSkew R → IsMatInv (coboundaryForm L ℓ) R → IsCYBE L R) ∧
    (∃ (L₂ : LieStruct ℚ 2) (e₂ : Fin 2 → SL3) (ℓ₂ : Fin 2 → ℚ) (R₂ : Fin 2 → Fin 2 → ℚ),
      IsSL3Subalgebra L₂ e₂ ∧
      IsSkew R₂ ∧
      IsMatInv (coboundaryForm L₂ ℓ₂) R₂ ∧
      IsCYBE L₂ R₂) ∧
    (∃ (L₄ : LieStruct ℚ 4) (e₄ : Fin 4 → SL3) (ℓ₄ : Fin 4 → ℚ) (R₄ : Fin 4 → Fin 4 → ℚ),
      IsSL3Subalgebra L₄ e₄ ∧
      IsSkew R₄ ∧
      IsMatInv (coboundaryForm L₄ ℓ₄) R₄ ∧
      IsCYBE L₄ R₄) := by
  sorry

end OMA.S_mo_234325
