import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2 of Erdős Problem 23 — n5
-- Credit: @theSoenke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split of the residual middle range of the n = 5 case of Erdős Problem 23 by the number of edges.

`G` is a maximal triangle-free graph on 25 vertices with all degrees at most 13, in which every
neighbourhood cut leaves more than 25 monochromatic edges and every edge `uv` has fewer than
`m - 51` edges inside `N(u) ∪ N(v)`.  Every hypothesis below is the parent statement with all of its
assumptions kept and only the edge window narrowed, so the proof is a case distinction on the
number of edges.

* `H1`: the residual case with 93 to 96 edges.
* `H2`: the residual case with 97 to 99 edges.
* `H3`: the residual case with exactly 100 edges.
* `H4`: the residual case with 101 to 123 edges.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2

open SimpleGraph Finset

open scoped Classical in
/-- The residual case with 93 to 96 edges. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 96 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with 97 to 99 edges. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with exactly 100 edges. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    G.edgeFinset.card = 100 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

open scoped Classical in
/-- The residual case with 101 to 123 edges. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    101 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1.H2 := by
  intro h1 h2 h3 h4 G _ htf hmax hcn hlo hhi hdeg hnb hec
  by_cases c1 : G.edgeFinset.card ≤ 96
  · exact h1 G htf hmax hcn (by omega) (by omega) hdeg hnb hec
  by_cases c2 : G.edgeFinset.card ≤ 99
  · exact h2 G htf hmax hcn (by omega) (by omega) hdeg hnb hec
  by_cases c3 : G.edgeFinset.card ≤ 100
  · exact h3 G htf hmax hcn (by omega) hdeg hnb hec
  exact h4 G htf hmax hcn (by omega) (by omega) hdeg hnb hec

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2
