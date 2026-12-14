import Mathlib

/-!
# The weak Bruhat order of a Coxeter group is inclusion of inversion sets
Source: https://mathoverflow.net/questions/404976

The asker knows that on the symmetric group the weak (Bruhat) order is containment of inversion sets
and asks whether, for an arbitrary Coxeter group, there is similarly a set of objects attached to each
element such that the weak order is containment of these sets.

Answer (a theorem of Bjorner, see Bjorner-Brenti, Combinatorics of Coxeter groups, Prop. 3.1.3): the
objects are the reflections.  For an element `w` of a Coxeter group `W` with Coxeter system `cs`, its
(left) inversion set is the set of reflections `t` with `ℓ(t w) < ℓ(w)`.  The (right) weak order is
`u ≤ w` iff `ℓ(w) = ℓ(u) + ℓ(u⁻¹ w)` (that is, `u` is a prefix of a reduced word of `w`).  We prove
that, for every Coxeter system (any generating set, finite or infinite), `u ≤ w` iff the inversion set
of `u` is contained in the inversion set of `w`.
-/

namespace OMA.S_mo_404976

/-- The right weak order on a Coxeter group: `u ≤ w` iff lengths add in `w = u * (u⁻¹ * w)`. -/
def WeakLE {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u w : W) : Prop :=
  cs.length w = cs.length u + cs.length (u⁻¹ * w)

/-- The (left) inversion set of `w`: the reflections `t` with `ℓ(t w) < ℓ(w)`. -/
def invSet {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : Set W :=
  {t | cs.IsLeftInversion w t}

theorem main : ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (u w : W),
    WeakLE cs u w ↔ invSet cs u ⊆ invSet cs w := by
  sorry

end OMA.S_mo_404976
