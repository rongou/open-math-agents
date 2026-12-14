import OMAStatements.S_opg_friendly_partitions

/-!
# Friendly partitions: reduction R2 (split by degree)

Credit: @bigdegenenergy

H1 (special case we can prove now): the statement for `r ≤ 2`.
* `r = 0`: any singleton `{v}` works once there are at least 2 vertices.
* `r = 1`: `G` is a perfect matching; take `A` = the ends of one edge.
* `r = 2`: `G` is a disjoint union of cycles. If `G` is disconnected, take a component.
  If `G` is a single cycle `C_n` with `n ≥ 4`, cut it into two arcs of at least 2 vertices each.
  So `N = 4` works for every `r ≤ 2`. (A Python brute force confirmed this for up to 14 vertices.)

H2 (open remainder): the statement for `r ≥ 3`. Note that it needs `N > 6`, because
`K₄` and `K₃,₃` have no friendly partition.

To combine them, split on whether `r ≤ 2` or `3 ≤ r`.
-/

namespace OMA.R_opg_friendly_partitions_R2

/-- Degree at most 2: all but finitely many such regular graphs have a friendly partition. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 2 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
    ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A

/-- Degree at least 3: the open remainder. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree r →
    ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A

theorem main : H1 → H2 → type_of% @OMA.S_opg_friendly_partitions.main := by
  intro h1 h2 r
  rcases Nat.lt_or_ge r 3 with h | h
  · exact h1 r (by omega)
  · exact h2 r h

end OMA.R_opg_friendly_partitions_R2
