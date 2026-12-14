import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R2 of Erdős Problem 23 — n5
-- Credit: @theSoenke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split of the residual middle range of the n = 5 case of Erdős Problem 23 by the number of edges.

`G` is a maximal triangle-free graph on 25 vertices with all degrees at most 13, in which every
neighbourhood cut leaves more than 25 monochromatic edges and every edge `uv` has fewer than
`m - 51` edges inside `N(u) ∪ N(v)`.  Every hypothesis below is the parent statement with all of its
assumptions kept and only the edge window narrowed, so the proof is a case distinction on the
number of edges.

* `H1`: the residual case with 61 to 77 edges.
* `H2`: the residual case with 78 to 88 edges.
* `H3`: the residual case with exactly 89 edges.
* `H4`: the residual case with 90 to 92 edges.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2

open SimpleGraph Finset

open scoped Classical in
/-- The residual case with 61 to 77 edges. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    61 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 77 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with 78 to 88 edges. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    78 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 88 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with exactly 89 edges. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    G.edgeFinset.card = 89 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with 90 to 92 edges. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    90 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 92 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1.H1 := by
  intro h1 h2 h3 h4 G _ htf hmax hcn hlo hhi hdeg hnb hec
  by_cases c1 : G.edgeFinset.card ≤ 77
  · exact h1 G htf hmax hcn (by omega) (by omega) hdeg hnb hec
  by_cases c2 : G.edgeFinset.card ≤ 88
  · exact h2 G htf hmax hcn (by omega) (by omega) hdeg hnb hec
  by_cases c3 : G.edgeFinset.card ≤ 89
  · exact h3 G htf hmax hcn (by omega) hdeg hnb hec
  exact h4 G htf hmax hcn (by omega) (by omega) hdeg hnb hec

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2
