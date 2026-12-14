import Mathlib.GroupTheory.Sylow

/-!
# Counting non-identity `p`-elements in finite groups with TI Sylow `p`-subgroups

Source: https://mathoverflow.net/questions/395779 (question body introducing finite groups
with trivial-intersection (TI) Sylow `p`-subgroups).
Credit: @yhay81

A Sylow `p`-subgroup `P` of a finite group `G` has the trivial intersection (TI) property if
every conjugate of `P` distinct from `P` intersects `P` trivially, i.e., for every `g : G`,
either `g ∈ Subgroup.normalizer (P : Set G)` or
`(P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g) = ⊥`.

We prove that under this TI hypothesis, the number of non-identity `p`-elements of `G`
(elements `x ≠ 1` with `x ^ (p ^ k) = 1` for some `k : ℕ`) equals
`(Subgroup.normalizer (P : Set G)).index * (Nat.card P - 1)`.

Not stated here: Broué's abelian defect group conjecture for `p`-ATI-groups.
-/

namespace OMA.S_mo_395779

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (∀ g : G, g ∈ Subgroup.normalizer (P : Set G) ∨
        (P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥) →
      Nat.card {x : G // x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1} =
        (Subgroup.normalizer (P : Set G)).index * (Nat.card P - 1) := by
  sorry

end OMA.S_mo_395779
