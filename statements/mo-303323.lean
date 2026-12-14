import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-! # Symmetry of the totally nonnegative Grassmannian Gr_tnn(2, n) (Plücker relation & cyclic shift)
Source: https://mathoverflow.net/questions/303323
Credit: @yhay81

MO 303323 asks about the symmetry group of the totally nonnegative Grassmannian
`Gr_tnn(k, n)`, highlighting Postnikov's twisted cyclic shift symmetry.

For `k = 2`, letting `minor2 A i j = A 0 i * A 1 j - A 1 i * A 0 j` be the
`2 × 2` minor on columns `i, j`, we formalize:
1. The Plücker 3-term relation for any `2 × 4` matrix `A` over a commutative
   ring `R`: `minor2 A 0 2 * minor2 A 1 3 = minor2 A 0 1 * minor2 A 2 3 + minor2 A 0 3 * minor2 A 1 2`.
2. For any `n : ℕ` and any `2 × (n + 1)` real matrix `A` with all ordered `2 × 2`
   minors nonnegative (`∀ i j : Fin (n + 1), i < j → 0 ≤ minor2 A i j`), the
   twisted cyclic shift `twistedShift A` sending columns `(c₀, c₁, …, cₙ)` to
   `(c₁, …, cₙ, -c₀)` also has all ordered `2 × 2` minors nonnegative.
-/
namespace OMA.S_mo_303323

def minor2 {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin 2) (Fin m) R)
    (i j : Fin m) : R :=
  A 0 i * A 1 j - A 1 i * A 0 j

def twistedShift {n : ℕ} (A : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  fun r j =>
    if h : (j : ℕ) < n then
      A r ⟨(j : ℕ) + 1, Nat.succ_lt_succ h⟩
    else
      -A r 0

theorem main :
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 4) R),
      minor2 A 0 2 * minor2 A 1 3 =
        minor2 A 0 1 * minor2 A 2 3 + minor2 A 0 3 * minor2 A 1 2) ∧
    (∀ (n : ℕ) (A : Matrix (Fin 2) (Fin (n + 1)) ℝ),
      (∀ i j : Fin (n + 1), i < j → 0 ≤ minor2 A i j) →
      (∀ i j : Fin (n + 1), i < j → 0 ≤ minor2 (twistedShift A) i j)) := by
  sorry

end OMA.S_mo_303323
