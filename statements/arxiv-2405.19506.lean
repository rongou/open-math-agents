import Mathlib

/-!
# Transitive Sylow subgroups on sets of prime-power size

Kevin Coulembier and Johannes Flake,
*Towards higher Frobenius functors for symmetric tensor categories*,
Lemma 5.1.3, the equivalence of clauses (3) and (4).
https://arxiv.org/abs/2405.19506

A finite permutation group has a transitive p-subgroup exactly when
the whole group is transitive and the degree is a power of p.
As in the proof of (4) implies (3), every Sylow p-subgroup then acts transitively.
-/

namespace OMA.S_arxiv_2405_19506

theorem main : ∀ (p : ℕ) [Fact p.Prime] (W : Type) [Finite W] [Nonempty W]
    (G : Subgroup (Equiv.Perm W)),
    ((∃ H : Subgroup G, IsPGroup p H ∧ MulAction.IsPretransitive H W) ↔
      (∃ n : ℕ, Nat.card W = p ^ n) ∧ MulAction.IsPretransitive G W) ∧
    ((∃ n : ℕ, Nat.card W = p ^ n) → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W) := by
  sorry

end OMA.S_arxiv_2405_19506
