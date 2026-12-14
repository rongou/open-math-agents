import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Existence and uniqueness of the largest normal subgroup contained in a subgroup

Source: https://mathoverflow.net/questions/507073, question body ("Let $L < H$ be the
largest normal subgroup of $G$ that is contained in $H$").

In Mathlib, subgroups of a group `G` have type `Subgroup G` and normality is `L.Normal`.
We formalize that for every group `G` and every subgroup `H : Subgroup G`, there exists a
unique largest normal subgroup `L` of `G` contained in `H`, and it equals `H.normalCore`.

Credit: @yhay81

Not stated here: Berger's theorem on quasiprimitive irreducible characters of finite
solvable groups or an elementary proof for prime-power degree characters.
-/

namespace OMA.S_mo_507073

theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G),
      (∃! L : Subgroup G, L.Normal ∧ L ≤ H ∧ ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ L) ∧
      (H.normalCore.Normal ∧ H.normalCore ≤ H ∧
        ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore) := by
  sorry

end OMA.S_mo_507073
