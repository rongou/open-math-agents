import OMAStatements.S_arxiv_2502_10147

/-!
# Reduction of arXiv:2502.10147 (Kempe Recolouring Versions of Reed's Conjecture)

Credit: @bigdegenenergy

We decompose Conjectures 2 and 3 of arXiv:2502.10147 around the classical
Las Vergnas-Meyniel threshold `k ≥ Δ(G) + 1` (the `ε = 0` baseline of Reed's
recolouring conjecture):

* `H1` (provable special case — Las Vergnas-Meyniel theorem): Every finite simple
  graph `G` is `k`-Kempe-recolourable whenever `G.maxDegree + 1 ≤ k`.
* `H2` (open sub-Brooks regime of Conjecture 2): General graphs with
  `4 ≤ G.maxDegree`, `G.cliqueNum + 2 ≤ G.maxDegree`, `k ≤ G.maxDegree`, and
  `G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k` are `k`-recolourable.
* `H3` (open sub-Brooks regime of Conjecture 3): Triangle-free graphs with
  `4 ≤ G.maxDegree`, `k ≤ G.maxDegree`, and `8 + 5 * (G.maxDegree + 1) ≤ 9 * k`
  are `k`-recolourable.

In `main`, we also establish that any graph with positive maximum degree contains
an edge and therefore satisfies `2 ≤ G.cliqueNum`. Combined with `H1`, this
unconditionally resolves both conjectures for all graphs of maximum degree at most 3
and resolves Conjecture 2 whenever `G.maxDegree ≤ G.cliqueNum + 1`, isolating the
genuinely open sub-Brooks regimes `H2` and `H3`.
-/

namespace OMA.R_arxiv_2502_10147_R1

/-- Las Vergnas-Meyniel Kempe-connectivity theorem (`ε = 0` baseline):
every finite simple graph `G` is `k`-recolourable for all `k ≥ Δ(G) + 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.maxDegree + 1 ≤ k → OMA.S_arxiv_2502_10147.IsRecolorable G k

/-- Open sub-Brooks regime of Conjecture 2 (`ε = 1/3` for general graphs):
`k ≤ Δ(G)` with `Δ(G) ≥ 4` and `ω(G) + 2 ≤ Δ(G)`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    4 ≤ G.maxDegree → G.cliqueNum + 2 ≤ G.maxDegree → k ≤ G.maxDegree →
      G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k →
        OMA.S_arxiv_2502_10147.IsRecolorable G k

/-- Open sub-Brooks regime of Conjecture 3 (`ε = 4/9` for triangle-free graphs):
`k ≤ Δ(G)` with `Δ(G) ≥ 4`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 4 ≤ G.maxDegree → k ≤ G.maxDegree →
      8 + 5 * (G.maxDegree + 1) ≤ 9 * k →
        OMA.S_arxiv_2502_10147.IsRecolorable G k

/-- Any finite graph with positive maximum degree has at least one edge, hence `ω(G) ≥ 2`. -/
lemma two_le_cliqueNum_of_maxDegree_pos {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hpos : 0 < G.maxDegree) : 2 ≤ G.cliqueNum := by
  have hne : G ≠ ⊥ := G.maxDegree_eq_zero_iff.not.mp (Nat.ne_of_gt hpos)
  have hadj : ∃ u v : Fin n, G.Adj u v := by
    by_contra hno
    push_neg at hno
    exact hne (SimpleGraph.ext (funext fun u => funext fun v => propext ⟨fun h => (hno u v h).elim, False.elim⟩))
  rcases hadj with ⟨u, v, huv⟩
  have hcl : G.IsClique (↑({u, v} : Finset (Fin n)) : Set (Fin n)) := by
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => huv
  have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv.ne
  simpa [hcard] using hcl.card_le_cliqueNum

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2502_10147.main := by
  intro h1 h2 h3 n G k
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  refine ⟨?_, ?_⟩
  · intro hbound
    rcases le_or_gt (G.maxDegree + 1) k with hge | hlt
    · exact h1 n G k hge
    · have hk : k ≤ G.maxDegree := Nat.lt_succ_iff.mp hlt
      have homega_le : G.cliqueNum + 2 ≤ G.maxDegree := by omega
      have hpos : 0 < G.maxDegree := by omega
      have homega_ge : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_maxDegree_pos G hpos
      have hdeg4 : 4 ≤ G.maxDegree := by omega
      exact h2 n G k hdeg4 homega_le hk hbound
  · intro htf hbound
    rcases le_or_gt (G.maxDegree + 1) k with hge | hlt
    · exact h1 n G k hge
    · have hk : k ≤ G.maxDegree := Nat.lt_succ_iff.mp hlt
      have hdeg4 : 4 ≤ G.maxDegree := by omega
      exact h3 n G k htf hdeg4 hk hbound

end OMA.R_arxiv_2502_10147_R1
