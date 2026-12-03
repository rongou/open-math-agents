import Mathlib

/-!
# Solvable groups in which all subgroups are supplemented

Source: https://mathoverflow.net/questions/128930
Credit: @bufoproover

Let G be a solvable group, meaning that its derived series starts at G and
reaches the trivial subgroup after finitely many steps. Assume that every
subgroup H other than the trivial subgroup has a supplement in G. A supplement
of H is a proper subgroup K of G such that the set of products hk, with h in H
and k in K, is all of G. The hypothesis includes H = G when G is nontrivial,
and the supplement K is allowed to be trivial.

Suppose G has a subgroup M maximal among proper subgroups and that the set of
all supplements of M in G is finite, counting distinct subgroups separately.
Is G necessarily finite? The statement below asserts the affirmative answer.
-/

namespace OMA.S_mo_128930

open scoped Pointwise

def IsSupplement {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  K ≠ ⊤ ∧ (H : Set G) * (K : Set G) = Set.univ

def Claim : Prop :=
    ∀ {G : Type*} [Group G],
      Group.IsSolvable G →
      (∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, IsSupplement H K) →
      (∃ M : Subgroup G, IsCoatom M ∧
        Set.Finite {K : Subgroup G | IsSupplement M K}) →
      Finite G


theorem main : Claim := by
  sorry

end OMA.S_mo_128930
