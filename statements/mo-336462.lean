import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable

/-!
# Characterization and Countable Classes of the Double-Tail Equivalence Relation on Shifts

Source: https://mathoverflow.net/questions/336462 (question body).
In discussing Gibbs and conformal measures on a two-sided shift `X ⊆ A^ℤ` with shift map
`(T x) k = x (k + 1)`, the question defines the double-tail relation
`Γ = {(x, y) | lim_{|n| → ∞} d(T^n x, T^n y) = 0}`.

Conventions: we equip `ℤ → A` with the standard cylinder ultrametric
`shiftDist x y = 0` if `x = y` and `2 ^ (-min {k : ℕ | ∃ z : ℤ, z.natAbs = k ∧ x z ≠ y z})`
otherwise, and write `shift n x := fun k => x (k + n)`. We prove that:
1. `(x, y)` lies in the double-tail relation (`∀ ε > 0, ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs →
   shiftDist (shift n x) (shift n y) < ε`) if and only if `{k : ℤ | x k ≠ y k}.Finite`.
2. This double-tail relation is a shift-invariant equivalence relation on `ℤ → A`.
3. When `A` is finite (`[Finite A]`), every equivalence class of the double-tail relation is
   countable.

Credit: @yhay81

Not stated here: equivalence between Gibbs measures and conformal measures for potentials
of summable variation.
-/

namespace OMA.S_mo_336462

open scoped Classical

/-- The `n`-th iterate of the shift map on `ℤ → A`. -/
def shift {A : Type*} (n : ℤ) (x : ℤ → A) : ℤ → A := fun k => x (k + n)

/-- The standard cylinder ultrametric on `ℤ → A`: `0` if `x = y`, and `2 ^ (-k)` where `k`
is the least `|z|` with `x z ≠ y z`. -/
noncomputable def shiftDist {A : Type*} (x y : ℤ → A) : ℝ :=
  if h : ∃ k : ℕ, ∃ z : ℤ, z.natAbs = k ∧ x z ≠ y z then
    (2 : ℝ) ^ (-(Nat.find h : ℤ))
  else 0

/-- The double-tail relation `Γ` on `ℤ → A`: `lim_{|n| → ∞} d(T^n x, T^n y) = 0`. -/
def DoubleTail {A : Type*} (x y : ℤ → A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → shiftDist (shift n x) (shift n y) < ε

/-- The double-tail relation holds iff `{k : ℤ | x k ≠ y k}.Finite`, is a shift-invariant
equivalence relation, and has countable equivalence classes when `A` is finite. -/
theorem main :
    ∀ (A : Type) [Finite A],
      (∀ x y : ℤ → A, DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite) ∧
      Equivalence (@DoubleTail A) ∧
      (∀ (n : ℤ) (x y : ℤ → A), DoubleTail x y ↔ DoubleTail (shift n x) (shift n y)) ∧
      (∀ x : ℤ → A, {y : ℤ → A | DoubleTail x y}.Countable) := by
  sorry

end OMA.S_mo_336462
