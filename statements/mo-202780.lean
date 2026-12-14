import Mathlib

/-!
# Topological primitivity is not the stated transitivity-plus-overlap condition

Source: https://mathoverflow.net/questions/202780 (Topological systems of imprimitivity), the
question body. For a group `G` acting by homeomorphisms on a space `X`: `G` is topologically
transitive if every open `G`-invariant subset of `X` is empty or dense; a topological system
of imprimitivity is a set `P` of pairwise disjoint open subsets of `X`, preserved setwise by
`G`, whose union is dense; it is non-trivial if `|P| > 1` and the elements of `P` are not all
singletons; the action is topologically primitive if no non-trivial system exists. The body
then says: Equivalently, `G` is topologically transitive, and for every non-empty open subset
`U` of `X` there is `g ∈ G` such that `U` and `gU` are neither equal nor disjoint.

This file states that equivalence for all actions; it is false (prove `OMA.disproof`). The
permutation group of a two-point discrete space is topologically primitive, but for
`U = {pt}` every `gU` is equal to `U` or disjoint from it (so the failure is not only the
degenerate case `U = X`).

Conventions: the elements of a system are taken non-empty (otherwise `{∅, X}` would be a
non-trivial system of every action on a space with two or more points, which is not the
intended notion); acting by homeomorphisms is `[MulAction G X] [ContinuousConstSMul G X]`;
`G`-invariant means `g • U = U` for all `g`; `|P|` is `Set.encard`.

Credit: @yhay81

Not stated: the question's actual ask (what is known about topologically primitive actions).
-/

namespace OMA.S_mo_202780

open scoped Pointwise

/-- Every open `G`-invariant subset is empty or dense. -/
def TopTransitive (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ U : Set X, IsOpen U → (∀ g : G, g • U = U) → U = ∅ ∨ Dense U

/-- A topological system of imprimitivity (with non-empty members). -/
def IsSystem (G : Type) {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (P : Set (Set X)) : Prop :=
  (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧ P.PairwiseDisjoint id ∧
    (∀ g : G, ∀ U ∈ P, g • U ∈ P) ∧ Dense (⋃₀ P)

/-- A system is non-trivial if it has more than one member and not all members are singletons. -/
def NontrivialSystem {X : Type} (P : Set (Set X)) : Prop :=
  1 < P.encard ∧ ¬ ∀ U ∈ P, ∃ x, U = {x}

/-- No non-trivial system of imprimitivity exists. -/
def TopPrimitive (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ P : Set (Set X), IsSystem G P → ¬ NontrivialSystem P

theorem main : ∀ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X],
    TopPrimitive G X ↔
      (TopTransitive G X ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ g : G, g • U ≠ U ∧ (g • U ∩ U).Nonempty) := by
  sorry

end OMA.S_mo_202780
