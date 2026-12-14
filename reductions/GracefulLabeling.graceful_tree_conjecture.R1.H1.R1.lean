import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Tight-Span Single-Step Compression & Star-Tree Discharge for `GracefulLabeling.graceful_tree_conjecture.R1.H1`

Reduces `OMA.R_GracefulLabeling_graceful_tree_conjecture_R1.H1` (compressing an edge-covering
labeling of a tree from range `[0, m + (m - 1) / 2]` all the way down to `[0, m + 1]`) to a
**single-unit tight-span compression step** (`K → K - 1`) on non-star trees with at least 5 edges:

* `H1`: **Untight Shift Compression, Extremal Non-Adjacency & Star-Tree Graceful Labeling** —
  1. For any finite graph with `m + 2 ≤ K` and an injective edge-covering labeling `f ≤ K`,
     omitting `K` or `0` immediately compresses the range to `≤ K - 1`, while attaining both
     `f u = 0` and `f v = K` forces `u ≠ v` and `¬ T.Adj u v`.
  2. Every finite star tree (having a universal center `c` adjacent to all other vertices) admits
     an explicit graceful labeling `g ≤ m + 1`.
* `H2`: **Single-Step Tight-Span Compression (`K → K - 1`) on Non-Star Trees (`5 ≤ m`)** —
  given a non-star tree with `5 ≤ m` edges, `m + 2 ≤ K ≤ m + (m - 1) / 2`, and a tight
  edge-covering labeling `f ≤ K` attaining `0` and `K` at non-adjacent vertices `u, v`, produces
  an edge-covering labeling `g ≤ K - 1`. Inside `main`, trees with `m ≤ 4` already satisfy
  `m + (m - 1) / 2 ≤ m + 1`, stars are closed by `H1`, and downward induction iterates single-step
  compression `(m - 1) / 2 - 1` times to reach `m + 1`.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1

open SimpleGraph

/-- Untight-range shift compression, non-adjacency of extremal labels `0` and `K` (`m + 2 ≤ K`),
and explicit graceful labeling of every finite star tree. -/
def H1 : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.edgeFinset.card + 2 ≤ K →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ((¬ ∃ v, f v = K) ∨ (¬ ∃ u, f u = 0) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
        ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d) ∧
    (∀ u v : V, f u = 0 → f v = K → u ≠ v ∧ ¬ T.Adj u v)) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → (∃ c : V, ∀ v : V, v ≠ c → T.Adj c v) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ T.edgeFinset.card + 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d)

/-- Single-unit tight-span compression (`K → K - 1`) for non-star trees with `5 ≤ m` edges and
`m + 2 ≤ K ≤ m + (m - 1) / 2`, where `0` and `K` are attained at non-adjacent vertices `u, v`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    (∃ u v : V, u ≠ v ∧ ¬ T.Adj u v ∧ f u = 0 ∧ f v = K) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1.H1 := by
  intro h1 h2 V _ _ T _ hT m hwide
  obtain ⟨hgaps, hstar⟩ := h1
  by_cases hm4 : m ≤ 4
  · obtain ⟨f, hf, hfb, hfc⟩ := hwide
    exact ⟨f, hf, fun v => (hfb v).trans (by omega), hfc⟩
  · by_cases hc : ∃ c : V, ∀ v : V, v ≠ c → T.Adj c v
    · exact hstar T hT hc
    · have hnonstar : ∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v := by
        intro c
        by_contra hno
        apply hc
        refine ⟨c, fun v hv => ?_⟩
        by_contra hnadj
        exact hno ⟨v, hv, hnadj⟩
      have hdesc : ∀ d : ℕ, m + 1 + d ≤ m + (m - 1) / 2 →
          (∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m + 1 + d) ∧
            ∀ d' ∈ Finset.Icc 1 m, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d') →
          ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ m + 1) ∧
            ∀ d' ∈ Finset.Icc 1 m, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d' := by
        intro d
        induction d with
        | zero =>
          intro _ hex
          simpa using hex
        | succ d ih =>
          intro hle ⟨f, hf, hfb, hfc⟩
          have hK2 : m + 2 ≤ m + 1 + (d + 1) := by omega
          obtain ⟨hcomp, hnonadj⟩ := hgaps T (m + 1 + (d + 1)) hK2 f hf hfb hfc
          have hstep : ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ m + 1 + d) ∧
              ∀ d' ∈ Finset.Icc 1 m, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d' := by
            by_cases htop : ∃ v, f v = m + 1 + (d + 1)
            · by_cases hbot : ∃ u, f u = 0
              · obtain ⟨v, hv⟩ := htop
                obtain ⟨u, hu⟩ := hbot
                obtain ⟨hne, hnadj⟩ := hnonadj u v hu hv
                obtain ⟨g, hg, hgb, hgc⟩ := h2 T (m + 1 + (d + 1)) hT (by omega) hnonstar
                  hK2 hle f hf hfb hfc ⟨u, v, hne, hnadj, hu, hv⟩
                exact ⟨g, hg, fun x => (hgb x).trans (by omega), hgc⟩
              · obtain ⟨g, hg, hgb, hgc⟩ := hcomp (Or.inr hbot)
                exact ⟨g, hg, fun x => (hgb x).trans (by omega), hgc⟩
            · obtain ⟨g, hg, hgb, hgc⟩ := hcomp (Or.inl htop)
              exact ⟨g, hg, fun x => (hgb x).trans (by omega), hgc⟩
          exact ih (by omega) hstep
      have hstart : m + 1 + ((m - 1) / 2 - 1) = m + (m - 1) / 2 := by omega
      apply hdesc ((m - 1) / 2 - 1) (by omega)
      rw [hstart]
      exact hwide

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1
