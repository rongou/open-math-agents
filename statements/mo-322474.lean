import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Cross-effect characterization of quadratic maps between additive abelian groups

Source: https://mathoverflow.net/questions/322474 (question body).

The question recalls that a functor `T` is called quadratic if its second cross-effect
`T(X | Y)` is additive in each variable. Here we formalize this classical Eilenberg-MacLane
cross-effect characterization for a pointed map `T : M → N` (`T 0 = 0`) between additive abelian
groups:
1. the second cross-effect `cr2 T x y = T (x + y) - T x - T y` is bi-additive if and only if the
   third cross-effect `cr3 T x y z = T (x + y + z) - T (x + y) - T (x + z) - T (y + z) + T x + T y + T z`
   vanishes identically;
2. `cr2 T` is symmetric and vanishes when either argument is `0`;
3. when `cr3 T = 0`, `T` satisfies the quadratic scaling formula
   `T (n • x) = n • T x + (n.choose 2) • cr2 T x x` for all `n : ℕ` and `x : M`.

Credit: @yhay81

Not stated here: categorical cross-effects on pointed categories with coproducts, Karoubi
envelopes, triangulated / DG categories, and deriving the category of quadratic functors.
-/

namespace OMA.S_mo_322474

/-- The second cross-effect `cr₂(x, y) = T(x + y) - T(x) - T(y)` of a map `T : M → N`. -/
def cr2 {M N : Type*} [AddCommGroup M] [AddCommGroup N] (T : M → N) (x y : M) : N :=
  T (x + y) - T x - T y

/-- The third cross-effect of a map `T : M → N`. -/
def cr3 {M N : Type*} [AddCommGroup M] [AddCommGroup N] (T : M → N) (x y z : M) : N :=
  T (x + y + z) - T (x + y) - T (x + z) - T (y + z) + T x + T y + T z

/-- For a pointed map `T : M → N` (`T 0 = 0`) between additive abelian groups, `cr2 T` is
bi-additive iff `cr3 T = 0`, `cr2 T` is symmetric and vanishes at `0`, and `cr3 T = 0` implies
`T (n • x) = n • T x + (n.choose 2) • cr2 T x x`. -/
theorem main :
    ∀ {M N : Type*} [AddCommGroup M] [AddCommGroup N] (T : M → N),
      T 0 = 0 →
      (((∀ x y z : M, cr2 T (x + y) z = cr2 T x z + cr2 T y z) ∧
        (∀ x y z : M, cr2 T x (y + z) = cr2 T x y + cr2 T x z)) ↔
        ∀ x y z : M, cr3 T x y z = 0) ∧
      ((∀ x y : M, cr2 T x y = cr2 T y x) ∧
        (∀ x : M, cr2 T x 0 = 0) ∧
        (∀ y : M, cr2 T 0 y = 0)) ∧
      ((∀ x y z : M, cr3 T x y z = 0) →
        ∀ (n : ℕ) (x : M), T (n • x) = n • T x + (n.choose 2) • cr2 T x x) := by
  sorry

end OMA.S_mo_322474
