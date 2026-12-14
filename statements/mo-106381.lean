import Mathlib

/-! # Bousfield Lattices for which Minimal Objects Coproduct to Sphere Object
https://mathoverflow.net/questions/106381

Pass to isomorphism classes of objects in a stable homotopy category. Smash
product gives a commutative monoid, with zero the zero object and unit the
sphere. Smash preserves coproducts, and a coproduct is zero precisely when all
summands are zero. The theorem uses just these properties of smash and
countable coproducts. Its equality is an equality of Bousfield classes, not an
isomorphism of objects. -/
namespace OMA.S_mo_106381

/-- Bousfield order: reverse inclusion of smash annihilators. -/
def BLe {M : Type*} [CommMonoidWithZero M] (x y : M) : Prop :=
  ∀ z : M, y * z = 0 → x * z = 0

/-- The Bousfield class represented by `x` is minimal among nonzero classes. -/
def Atom {M : Type*} [CommMonoidWithZero M] (x : M) : Prop :=
  x ≠ 0 ∧ ∀ y : M, y ≠ 0 → BLe y x → BLe x y

/-- The sphere class is a countable join of minimal nonzero classes exactly
when there are a nonempty countable number of distinct minimal classes, every
nonzero class lies above a minimal class, and no minimal class has zero
self-smash. The countability condition enumerates classes, not objects up to
isomorphism, and allows repetitions. -/
theorem main :
    ∀ {M : Type*} [CommMonoidWithZero M] [Nontrivial M]
      (wedge : (ℕ → M) → M),
      (∀ (f : ℕ → M) (z : M), wedge f * z = 0 ↔ ∀ n, f n * z = 0) →
    ((∃ f : ℕ → M, (∀ n, Atom (f n)) ∧
        ∀ z : M, wedge f * z = 0 ↔ 1 * z = 0) ↔
      ((∃ f : ℕ → M, (∀ n, Atom (f n)) ∧
          ∀ a : M, Atom a → ∃ n, BLe a (f n) ∧ BLe (f n) a) ∧
       (∀ x : M, x ≠ 0 → ∃ a : M, Atom a ∧ BLe a x) ∧
       (∀ a : M, Atom a → a * a ≠ 0))) := by sorry
end OMA.S_mo_106381
