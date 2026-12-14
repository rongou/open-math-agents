import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Block systems of a finite transitive permutation group

Source: https://mathoverflow.net/questions/295329 (question body).

In defining a structure tree for a transitive permutation group `G` acting on a finite set `Ω`,
the question forms a block system `B₁, ..., B_k` from a block of imprimitivity. We state the
fundamental partition and divisibility property of blocks: if `G` acts transitively on a finite
set `Ω` and `B ⊆ Ω` is a nonempty block (every translate `g • B` is either equal to `B` or
disjoint from `B`), then the translates `B.image (g • ·)` cover `Ω`, any two translates are
either equal or disjoint, every translate has cardinality `B.card`, and `B.card ∣ Fintype.card Ω`.

Credit: @yhay81

Not stated here: the historical origin of the term structure tree or the recursive construction
of a structure tree from a maximal non-trivial block system.
-/

namespace OMA.S_mo_295329

theorem main :
    ∀ (G Ω : Type) [Group G] [Fintype Ω] [DecidableEq Ω]
      [MulAction G Ω] [MulAction.IsPretransitive G Ω]
      (B : Finset Ω),
      B.Nonempty →
      (∀ g : G, B.image (g • ·) = B ∨ Disjoint (B.image (g • ·)) B) →
      (∀ x : Ω, ∃ g : G, x ∈ B.image (g • ·)) ∧
      (∀ g h : G, B.image (g • ·) = B.image (h • ·) ∨
        Disjoint (B.image (g • ·)) (B.image (h • ·))) ∧
      (∀ g : G, (B.image (g • ·)).card = B.card) ∧
      B.card ∣ Fintype.card Ω := by
  sorry

end OMA.S_mo_295329
