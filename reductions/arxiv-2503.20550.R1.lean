import OMAStatements.S_arxiv_2503_20550

/-!
# Special-Case Reduction for arXiv:2503.20550 (Conjecture 2)

Credit: @bigdegenenergy

Nakamigawa and Sakuma (arXiv:2503.20550v10, Conjecture 2) conjecture that any
unbounded family of feasible pebble-motion boards with `n k + 2 ≤ N k` (at least
two blanks), connected non-cycle boards `G k`, and cubic move-graph diameter
`Θ((N k)^3)` must eventually admit a cycle-edge block amalgamation with `O(1)`
non-cycle vertices.

We split this into two independent, substantive mathematical statements:
- `H1` (provable special case): For every board `G` on `Fin N` with `n + 2 ≤ N`
  satisfying Ore's degree-sum condition
  `∀ u v, u ≠ v → ¬ G.Adj u v → N ≤ |N_G(u)| + |N_G(v)|`
  (subsuming Dirac graphs `δ(G) ≥ N / 2`, complete graphs, and balanced complete
  bipartite graphs), the pebble-motion graph has linear diameter at most `12 * n`.
- `H2` (complementary open remainder): Conjecture 2 restricted to board families
  that eventually violate Ore's condition, i.e., eventually possess a pair of
  distinct non-adjacent vertices whose neighborhood sizes sum to strictly less
  than `N k`.

In `main`, we combine `H1` and `H2` asymptotically: if `G k` has cubic move-graph
diameter `≥ c * (N k)^3` with `c > 0` and `N k → ∞`, then for `N k ≥ ⌊12 / c⌋₊ + 1`
the linear upper bound `12 * n k ≤ 12 * N k < c * (N k)^3` from `H1` rules out
Ore's condition, establishing the non-Ore hypothesis of `H2` eventually.
-/

open Filter

namespace OMA.R_arxiv_2503_20550_R1

/-- Special case (Ore boards): on any `N`-vertex graph satisfying Ore's condition
for non-adjacent distinct vertices, pebble motion with at least two blanks
(`n + 2 ≤ N`) has move-graph diameter at most `12 * n`. -/
def H1 : Prop :=
  ∀ (N n : ℕ) (G : SimpleGraph (Fin N)),
    n + 2 ≤ N →
    (∀ u v : Fin N, u ≠ v → ¬ G.Adj u v →
      N ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) →
    (SimpleGraph.fromRel fun (f g : Fin n ↪ Fin N) =>
      ∃ p, G.Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam ≤ 12 * n

/-- Open remainder: Conjecture 2 of Nakamigawa and Sakuma for board families
that eventually violate Ore's degree-sum condition. -/
def H2 : Prop :=
  ∀ (N n : ℕ → ℕ) (G : (k : ℕ) → SimpleGraph (Fin (N k))),
    Tendsto N atTop atTop →
    (∀ᶠ k in atTop,
      ∃ u v : Fin (N k), u ≠ v ∧ ¬ (G k).Adj u v ∧
        ((G k).neighborSet u).ncard + ((G k).neighborSet v).ncard < N k) →
    (∀ᶠ k in atTop,
      n k + 2 ≤ N k ∧ (G k).Connected ∧
      ¬ Nonempty (G k ≃g SimpleGraph.cycleGraph (N k)) ∧
      (SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
        ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).Connected) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ k in atTop,
        c * (N k : ℝ) ^ 3 ≤
          ((SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
            ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam : ℝ) ∧
        ((SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
            ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam : ℝ) ≤
          C * (N k : ℝ) ^ 3) →
    ∃ K : ℕ, ∀ᶠ k in atTop,
      ∃ (r : ℕ) (cycle : Fin (r + 3) ↪ Fin (N k)) (attach : Fin (N k) → Fin (r + 3)),
        N k ≤ r + 3 + K ∧
        let block : Fin (r + 3) → Set (Fin (N k)) := fun i =>
          {v | v = cycle i ∨ v = cycle (i + 1) ∨ (v ∉ Set.range cycle ∧ attach v = i)}
        (∀ v w, (G k).Adj v w → ∃ i, v ∈ block i ∧ w ∈ block i) ∧
        ∀ i,
          ((G k).induce (block i)).Connected ∧
          ((G k).Adj (cycle i) (cycle (i + 1)) ∨
            (2 ≤ (block i ∩ (G k).neighborSet (cycle i)).ncard ∧
             2 ≤ (block i ∩ (G k).neighborSet (cycle (i + 1))).ncard))

/-- Arithmetic helper: above the threshold `⌊12 / c⌋₊ + 1`, `12 * n` is strictly
smaller than `c * N ^ 3` whenever `n + 2 ≤ N`. -/
lemma linear_lt_cubic_of_ge_threshold {c : ℝ} (hc : 0 < c) {N n : ℕ}
    (hM : ⌊12 / c⌋₊ + 1 ≤ N) (hn : n + 2 ≤ N) :
    12 * (n : ℝ) < c * (N : ℝ) ^ 3 := by
  set M : ℕ := ⌊12 / c⌋₊ + 1
  have hdiv : 12 / c < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one (12 / c)
  have h12M : (12 : ℝ) < c * (M : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hdiv hc
    rwa [mul_div_cancel₀ 12 (ne_of_gt hc)] at hmul
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hMN : (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans hM1 hMN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hMN2 : (M : ℝ) ≤ (N : ℝ) ^ 2 := by
    nlinarith
  have h12N2 : (12 : ℝ) < c * (N : ℝ) ^ 2 :=
    lt_of_lt_of_le h12M (mul_le_mul_of_nonneg_left hMN2 (le_of_lt hc))
  have h12N3 : 12 * (N : ℝ) < c * (N : ℝ) ^ 3 := by
    calc
      12 * (N : ℝ) < (c * (N : ℝ) ^ 2) * (N : ℝ) :=
        mul_lt_mul_of_pos_right h12N2 hNpos
      _ = c * (N : ℝ) ^ 3 := by ring
  have hnN : (n : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : n ≤ N)
  have h12nN : 12 * (n : ℝ) ≤ 12 * (N : ℝ) := by
    linarith
  exact lt_of_le_of_lt h12nN h12N3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_20550.main := by
  intro h1 h2 N n G hTendsto hFeas hDiam
  rcases hDiam with ⟨c, C, hc, hC, hDiamBounds⟩
  have hLarge : ∀ᶠ k in atTop, ⌊12 / c⌋₊ + 1 ≤ N k :=
    hTendsto.eventually (eventually_ge_atTop (⌊12 / c⌋₊ + 1))
  have hNotOre : ∀ᶠ k in atTop,
      ∃ u v : Fin (N k), u ≠ v ∧ ¬ (G k).Adj u v ∧
        ((G k).neighborSet u).ncard + ((G k).neighborSet v).ncard < N k := by
    filter_upwards [hLarge, hFeas, hDiamBounds] with k hkLarge hkFeas hkDiam
    by_contra hNoPair
    push_neg at hNoPair
    have hDiamLeNat :
        (SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
          ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam ≤ 12 * n k :=
      h1 (N k) (n k) (G k) hkFeas.1 hNoPair
    have hDiamLeReal :
        ((SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
          ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam : ℝ) ≤
          12 * (n k : ℝ) := by
      exact_mod_cast hDiamLeNat
    have hCubicLt : 12 * (n k : ℝ) < c * (N k : ℝ) ^ 3 :=
      linear_lt_cubic_of_ge_threshold hc hkLarge hkFeas.1
    have hCubicLe : c * (N k : ℝ) ^ 3 ≤
        ((SimpleGraph.fromRel fun (f g : Fin (n k) ↪ Fin (N k)) =>
          ∃ p, (G k).Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q).diam : ℝ) :=
      hkDiam.1
    linarith
  exact h2 N n G hTendsto hNotOre hFeas ⟨c, C, hc, hC, hDiamBounds⟩

end OMA.R_arxiv_2503_20550_R1
