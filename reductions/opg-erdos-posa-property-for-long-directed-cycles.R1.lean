import OMAStatements.S_opg_erdos_posa_property_for_long_directed_cycles

/-!
# Reduction of the Erdős–Pósa property for long directed cycles

Credit: @bigdegenenergy

We reduce the Erdős–Pósa property for directed cycles of length at least `ℓ` (`ℓ ≥ 2`) on all
finite digraphs to two complementary graph-class regimes:

* `H1`: **Semicomplete digraphs** (`∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u`), generalizing all
  finite tournaments. In any semicomplete digraph, chords shrink any directed cycle of length at
  least `ℓ` to one of bounded length (at most `2 * max (ℓ - 1) 2`), yielding the Erdős–Pósa
  dichotomy by greedy cycle extraction and induction on `n`.
* `H2`: **Non-semicomplete digraphs** (`∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u`), i.e.,
  finite digraphs possessing at least one pair of distinct non-adjacent vertices.

Since the Erdős–Pósa hitting-set bound `t = t(ℓ, n)` is quantified uniformly prior to the digraph
`D`, combining a uniform bound `t₁` on semicomplete digraphs (`H1`) with a uniform bound `t₂` on
non-semicomplete digraphs (`H2`) yields the uniform bound `t = max t₁ t₂` across all finite
digraphs by monotonicity of the hitting-set cardinality constraint.
-/

namespace OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-- **Erdős–Pósa property for long directed cycles in semicomplete digraphs:** for every `ℓ ≥ 2`
and `n : ℕ`, there is a uniform bound `t` such that every finite semicomplete digraph either has
`n` pairwise vertex-disjoint directed cycles of length at least `ℓ`, or has a vertex set of size
at most `t` hitting every directed cycle of length at least `ℓ`. -/
def H1 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ n : ℕ, ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧
          OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
        ∃ i, c i ∈ T)

/-- **Erdős–Pósa property for long directed cycles in non-semicomplete digraphs:** for every
`ℓ ≥ 2` and `n : ℕ`, there is a uniform bound `t` such that every finite digraph with at least
one pair of distinct non-adjacent vertices either has `n` pairwise vertex-disjoint directed cycles
of length at least `ℓ`, or has a vertex set of size at most `t` hitting every directed cycle of
length at least `ℓ`. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ n : ℕ, ∃ t : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧
          OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
        ∃ i, c i ∈ T)

/-- A digraph fails to be semicomplete if and only if it contains two distinct vertices with no arc
between them in either direction. -/
lemma not_semicomplete_iff {V : Type} (D : Digraph V) :
    ¬ (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) ↔
      ∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u := by
  push_neg
  rfl

/-- Monotonicity of the Erdős–Pósa dichotomy in the hitting-set size bound `t`. -/
lemma dichotomy_mono {V : Type} {D : Digraph V} {ℓ n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
            (∀ j, ℓ ≤ len j ∧
              OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
            ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
        (∃ T : Finset V, T.card ≤ t₁ ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
            OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
            ∃ i, c i ∈ T)) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧
          OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ t₂ ∧ ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m →
        OMA.S_opg_erdos_posa_property_for_long_directed_cycles.IsDirectedCycle D c →
        ∃ i, c i ∈ T) := by
  rcases h with hpack | ⟨T, hcard, hhit⟩
  · exact Or.inl hpack
  · exact Or.inr ⟨T, le_trans hcard hle, hhit⟩

/-- Combining the uniform bounds on semicomplete and non-semicomplete digraphs yields the full
Erdős–Pósa property for long directed cycles via `t = max t₁ t₂`. -/
theorem main :
    H1 → H2 → type_of% @OMA.S_opg_erdos_posa_property_for_long_directed_cycles.main := by
  intro h1 h2 ℓ hℓ n
  obtain ⟨t₁, ht₁⟩ := h1 ℓ hℓ n
  obtain ⟨t₂, ht₂⟩ := h2 ℓ hℓ n
  refine ⟨max t₁ t₂, fun V _ D => ?_⟩
  by_cases hsc : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u
  · exact dichotomy_mono (Nat.le_max_left t₁ t₂) (ht₁ V D hsc)
  · exact dichotomy_mono (Nat.le_max_right t₁ t₂) (ht₂ V D ((not_semicomplete_iff D).mp hsc))

end OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1
