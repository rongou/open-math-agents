import Mathlib.Algebra.Group.Basic

/-! # Commutative Hopf monoids in (Type, ×, PUnit) are precisely abelian groups
Source: https://mathoverflow.net/questions/285204
Credit: @yhay81

MO 285204 notes that in the cartesian monoidal category `(Type, ×, PUnit)`,
commutative and cocommutative Hopf monoids recover abelian groups.

We formalize this correspondence:
1. Every type `X` carries a unique counital comonoid structure `(Δ, ε)` in
   `(Type, ×, PUnit)` (namely `Δ x = (x, x)` and `ε x = PUnit.unit`), which is
   automatically coassociative and cocommutative.
2. Every commutative Hopf monoid `H : CommHopfType X` has `H.Δ x = (x, x)` and
   induces a `CommGroup X` structure whose multiplication, unit, and inverse are
   `H.m`, `H.e`, and `H.S`.
3. Conversely, every `[CommGroup X]` determines a unique `H : CommHopfType X`
   with `H.m = (· * ·)` and `H.e = 1` (forcing `H.S = (·⁻¹)` and `H.Δ x = (x, x)`).
-/
namespace OMA.S_mo_285204

structure CommHopfType (X : Type) where
  m : X → X → X
  e : X
  Δ : X → X × X
  ε : X → PUnit
  S : X → X
  mul_assoc : ∀ x y z, m (m x y) z = m x (m y z)
  mul_comm : ∀ x y, m x y = m y x
  one_mul : ∀ x, m e x = x
  mul_one : ∀ x, m x e = x
  counit_left : ∀ x, (Δ x).1 = x
  counit_right : ∀ x, (Δ x).2 = x
  antipode_left : ∀ x, m (S (Δ x).1) (Δ x).2 = e
  antipode_right : ∀ x, m (Δ x).1 (S (Δ x).2) = e

theorem main :
    (∀ (X : Type),
      ∃! p : (X → X × X) × (X → PUnit),
        (∀ x : X, (p.1 x).1 = x) ∧ (∀ x : X, (p.1 x).2 = x)) ∧
    (∀ (X : Type) (H : CommHopfType X),
      (∀ x : X, H.Δ x = (x, x)) ∧
      ∃ g : CommGroup X,
        (∀ x y : X, @HMul.hMul X X X (@instHMul X g.toMul) x y = H.m x y) ∧
        (@OfNat.ofNat X 1 (@One.toOfNat1 X g.toOne) = H.e) ∧
        (∀ x : X, @Inv.inv X g.toInv x = H.S x)) ∧
    (∀ (X : Type) [CommGroup X],
      ∃! H : CommHopfType X,
        (∀ x y : X, H.m x y = x * y) ∧ H.e = 1) := by
  sorry

end OMA.S_mo_285204
