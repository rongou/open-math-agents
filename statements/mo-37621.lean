import Mathlib

namespace OMA.S_mo_37621

/-- A ZFC encoding of a binary operation `op` on a carrier set `R` as a set of
Kuratowski pairs `((a, b), op a b)`. -/
def isOpGraph (R opSet : ZFSet) (op : {x // x ∈ R} → {x // x ∈ R} → {x // x ∈ R}) : Prop :=
  ∀ z, z ∈ opSet ↔
    ∃ (a b : {x // x ∈ R}), z = ZFSet.pair (ZFSet.pair a.1 b.1) (op a b).1

/-- A ZFC encoding `(R, (add, mul))` of a ring isomorphic to `ℤ`. -/
def isIntRing (R add mul : ZFSet) : Prop :=
  ∃ e : ℤ ≃ {x // x ∈ R},
    isOpGraph R add (fun a b => e (e.symm a + e.symm b)) ∧
    isOpGraph R mul (fun a b => e (e.symm a * e.symm b))

/-- If `(R, add, mul)` is any ZFC encoding of `(ℤ, +, *)` whose elements have rank at least `ω`
(such as the standard construction of `ℤ` via equivalence classes of pairs of natural numbers),
then there exists a ZFC encoding `(R', add', mul')` of a ring isomorphic to `(ℤ, +, *)`
with strictly smaller von Neumann rank. -/
theorem main :
    ∀ R add mul : ZFSet,
      isIntRing R add mul →
      (∀ x ∈ R, Ordinal.omega0 ≤ ZFSet.rank x) →
      ∃ R' add' mul' : ZFSet,
        isIntRing R' add' mul' ∧
        ZFSet.rank (ZFSet.pair R' (ZFSet.pair add' mul')) <
          ZFSet.rank (ZFSet.pair R (ZFSet.pair add mul)) := by
  sorry

end OMA.S_mo_37621
