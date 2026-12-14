import Mathlib

/-! # How to determine sublattices S of a root lattice R
https://mathoverflow.net/questions/407135 -/
namespace OMA.S_mo_407135
open Matrix
/-- Reduction in a lattice basis. -/
def red (n m : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod m) where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
/-- The finite search: test subgroup closure, stability under the reduced
matrices, and the required number of cosets. -/
def candidates (n k m : ℕ) [NeZero m] (A : Fin k → Matrix (Fin n) (Fin n) ℤ) :
    Finset (Finset (Fin n → ZMod m)) :=
  Finset.univ.powerset.filter fun T =>
    0 ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x - y ∈ T) ∧
    (∀ j, ∀ x ∈ T, ((A j).map (Int.castRingHom (ZMod m))).mulVec x ∈ T) ∧
    m * T.card = m ^ n
/-- Use any integral basis of the root lattice and take the matrices of the
simple reflections for `A`. Stability under these involutions is equivalent to
stability under their generated Weyl group. The algorithm works more generally
for any finite family of integral matrices. -/
theorem main : ∀ (n k m : ℕ) [NeZero m] (A : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (S : AddSubgroup (Fin n → ℤ)),
    (Nat.card ((Fin n → ℤ) ⧸ S) = m ∧
      ∀ j x, x ∈ S → (A j).mulVec x ∈ S) ↔
    ∃! T : Finset (Fin n → ZMod m), T ∈ candidates n k m A ∧
      ∀ x, x ∈ S ↔ red n m x ∈ T := by sorry
end OMA.S_mo_407135
