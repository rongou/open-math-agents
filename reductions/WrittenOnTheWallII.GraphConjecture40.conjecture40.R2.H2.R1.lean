import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2
import Mathlib

/-!
# Reduction of the non-bipartite step `R2.H2` of Written on the Wall II - Conjecture 40

Splits `OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2.H2` (2-connected non-bipartite
minimal counterexamples to Conjecture 40) by the path cover number `p(G)`:

1. `p(G) = 1` is discharged unconditionally: any maximum induced bipartite subgraph `B = X ⊔ Y`
   contains an induced star of size `max(|X|, |Y|) + 1` (or all of `B` if edgeless), giving
   `b(G) + 2 ≤ 2 f(G)`, i.e. `p(G) + b(G) + 1 ≤ 2 f(G)`.
2. `p(G) = 2` (`H1`): if `2 f(G) ≤ b(G) + 2`, we prove that every maximum induced bipartite
   subgraph `B = X ⊔ Y` satisfies a rigid extremal structure:
   - `B` is strictly balanced (`|X| = |Y|`, so `b(G) = 2 |X|` is even) and `f(G) = |X| + 1`;
   - `G[B]` satisfies Salia's **Double Hall Property (DHP)** on **both** sides:
     for every `W ⊆ Y` with `2 ≤ |W|`, `|W| ≤ |{x ∈ X | 2 ≤ |N(x) ∩ W|}|`, and symmetrically for
     every `W ⊆ X` with `2 ≤ |W|`;
   - `G[B]` is traceable (`p(G[B]) = 1`), every vertex `o ∉ B` has `G - o` traceable
     (`p(G - o) = 1`), and whenever `o ∉ B` is non-adjacent to some `y ∈ Y` (resp. `x ∈ X`), `o`
     has at least two neighbours in `X` (resp. `Y`).
3. `p(G) ≥ 3` (`H2`): the residual `R2.H2` class with path cover number at least three.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1

open SimpleGraph

/-- Residual `p(G) = 2` branch of `R2.H2`: `b(G)` is even, every maximum induced bipartite subgraph
`B = X ⊔ Y` is balanced with `f(G) = |X| + 1`, satisfies the two-sided Double Hall Property, is
traceable, has every outside-vertex deletion `G - o` traceable, and satisfies the outside-vertex
cross-degree condition. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) → ¬ G.IsBipartite →
    G.pathCoverNumber = 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize → (G.induce (B : Set V)).pathCoverNumber = 1) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ (B X Y : Finset V), B.card = G.largestInducedBipartiteSubgraphSize →
      Disjoint X Y → X ∪ Y = B →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      X.card = Y.card ∧ G.largestInducedForestSize = X.card + 1 ∧
      (∀ W ⊆ Y, 2 ≤ W.card →
        W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card) ∧
      (∀ W ⊆ X, 2 ≤ W.card →
        W.card ≤ (Y.filter (fun y => 2 ≤ (W.filter (fun x => G.Adj y x)).card)).card) ∧
      (∀ o : V, o ∉ B → (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) ∧
      (∀ o : V, o ∉ B → ∀ y ∈ Y, ¬ G.Adj o y → 2 ≤ (X.filter (fun x => G.Adj o x)).card) ∧
      (∀ o : V, o ∉ B → ∀ x ∈ X, ¬ G.Adj o x → 2 ≤ (Y.filter (fun y => G.Adj o y)).card)) →
    2 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- Residual `p(G) ≥ 3` branch of `R2.H2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    3 ≤ G.pathCoverNumber →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedForestSize =
      G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize
          + 1 ≤ 2 * G.largestInducedForestSize) →
    (∀ v : V, (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber +
        (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize <
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize) →
    (∀ a b : V, G.Adj a b →
      G.largestInducedForestSize < (G.deleteEdges {s(a, b)}).largestInducedForestSize) →
    (∀ R : Finset V, 2 ≤ R.card → R.card < Fintype.card V → (G.induce (R : Set V)).Connected →
      (G.induce (R : Set V)).pathCoverNumber +
          (G.induce (R : Set V)).largestInducedBipartiteSubgraphSize +
          2 * G.largestInducedForestSize <
        G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize +
          2 * (G.induce (R : Set V)).largestInducedForestSize) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_le_forest (G : SimpleGraph V) (F : Finset V)
    (hF : (G.induce (F : Set V)).IsAcyclic) :
    F.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨F, hF, rfl⟩

omit [DecidableEq V] in
private lemma card_le_bipartite (G : SimpleGraph V) (B : Finset V)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    B.card ≤ G.largestInducedBipartiteSubgraphSize := by
  unfold SimpleGraph.largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨B, hB, rfl⟩

private lemma exists_max_bipartite (G : SimpleGraph V) :
    ∃ B : Finset V, (G.induce (B : Set V)).IsBipartite ∧
      B.card = G.largestInducedBipartiteSubgraphSize := by
  have hne : ({ n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n }).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  have hbdd : BddAbove { n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card V, fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

private lemma pathCoverNumber_pos_of_nonempty {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : Nonempty W) : 1 ≤ H.pathCoverNumber := by
  classical
  have hex : ∃ P : Finset (Finset W), H.IsPathCover P := by
    refine ⟨Finset.univ.image (fun v : W => ({v} : Finset W)), ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨v2, _, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq
      exact hne (by subst heq; rfl)
    · intro v _
      rw [Finset.mem_biUnion]
      exact ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Finset.mem_singleton_self v⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
      exact ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  have hne : ({ k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P }).Nonempty := by
    rcases hex with ⟨P, hP⟩
    exact ⟨P.card, P, rfl, hP⟩
  obtain ⟨P, hPcard, hP⟩ := Nat.sInf_mem hne
  change 1 ≤ sInf { k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P }
  rw [← hPcard]
  obtain ⟨w⟩ := hW
  have hw := hP.2.1 (Finset.mem_univ w)
  rw [Finset.mem_biUnion] at hw
  rcases hw with ⟨s, hs, _⟩
  exact Finset.one_le_card.mpr ⟨s, hs⟩

private lemma b_le_b_delete (G : SimpleGraph V) (B : Finset V) (o : V)
    (hB : (G.induce (B : Set V)).IsBipartite) (ho : o ∉ B) :
    B.card ≤ (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).largestInducedBipartiteSubgraphSize := by
  classical
  let W := (({o} : Finset V)ᶜ : Finset V)
  let H := G.induce (W : Set V)
  let B' : Finset (W : Set V) := Finset.univ.filter (fun x : (W : Set V) => x.val ∈ B)
  have hcard : B'.card = B.card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro b hb
      have hbo : b ∈ W := by
        simp only [W, Finset.mem_compl, Finset.mem_singleton]
        exact fun h => ho (h ▸ hb)
      exact ⟨⟨b, hbo⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hbip' : (H.induce (B' : Set (W : Set V))).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hB ⊢
    rcases hB with ⟨c, hc⟩
    refine ⟨fun x => c x.val, ?_⟩
    intro u hu v hv huv
    exact hc u.val (Finset.mem_filter.mp hu).2 v.val (Finset.mem_filter.mp hv).2 huv
  rw [← hcard]
  unfold SimpleGraph.largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card (W : Set V), fun n ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨B', hbip', rfl⟩

/-- Every vertex on a cycle has two distinct neighbours that also lie on the cycle. -/
private lemma cycle_two_distinct_neighbors {W : Type*} {H : SimpleGraph W}
    {u : W} (c : H.Walk u u) (hc : c.IsCycle) :
    ∃ a b : W, a ≠ b ∧ H.Adj u a ∧ H.Adj u b ∧ a ∈ c.support ∧ b ∈ c.support := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ a _ h1 c1 =>
    have hlen1 : 2 ≤ c1.length := by simp at hlen; omega
    have hne_nil : ¬ c1.Nil := by
      intro hnil
      rw [← SimpleGraph.Walk.length_eq_zero_iff] at hnil
      omega
    let b := c1.penultimate
    have hbu : H.Adj b u := c1.adj_penultimate hne_nil
    have hba : a ≠ b := by
      cases c1 with
      | nil => simp at hlen1
      | @cons _ x _ h2 c2 =>
        cases c2 with
        | nil => simp at hlen1
        | @cons _ y _ h3 c3 =>
          have hnodup : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3))).support.tail.Nodup :=
            hc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
          intro heq
          have hb_mem : b ∈ (SimpleGraph.Walk.cons h3 c3).support := by
            show (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3)).penultimate ∈
              (SimpleGraph.Walk.cons h3 c3).support
            have hp : (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 c3)).penultimate =
                (SimpleGraph.Walk.cons h3 c3).penultimate := by
              cases c3 with
              | nil => simp [SimpleGraph.Walk.penultimate]
              | cons _ _ => simp [SimpleGraph.Walk.penultimate]
            rw [hp]
            exact SimpleGraph.Walk.getVert_mem_support (SimpleGraph.Walk.cons h3 c3) _
          have ha_not : a ∉ (SimpleGraph.Walk.cons h3 c3).support := by
            simpa [SimpleGraph.Walk.support_cons] using (List.nodup_cons.mp hnodup).1
          exact ha_not (heq ▸ hb_mem)
    refine ⟨a, b, hba, h1, hbu.symm, ?_, ?_⟩
    · simp [SimpleGraph.Walk.support_cons]
    · exact List.mem_cons_of_mem u (SimpleGraph.Walk.getVert_mem_support c1 _)

omit [Fintype V] in
/-- Core star-leaf acyclicity lemma: if `I` and `S` are disjoint independent sets in `G` and at most
one vertex `x₀ ∈ S` has two or more neighbours in `I`, then `G[I ∪ S]` is acyclic. -/
private lemma isAcyclic_indep_union_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (_hdisj : Disjoint I S)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (x₀ : V)
    (hdeg : ∀ x ∈ S, x ≠ x₀ → (I.filter (fun y => G.Adj x y)).card ≤ 1) :
    (G.induce ((I ∪ S : Finset V) : Set V)).IsAcyclic := by
  intro u c hc
  -- Helper: any vertex of `S` on the cycle must equal `x₀`.
  have hS_eq : ∀ w : ((I ∪ S : Finset V) : Set V), w ∈ c.support → w.val ∈ S → w.val = x₀ := by
    intro w hw hwS
    let cw := c.rotate w hw
    have hcw : cw.IsCycle := hc.rotate hw
    obtain ⟨a, b, hab, hwa, hwb, _, _⟩ := cycle_two_distinct_neighbors cw hcw
    by_contra hne
    have haI : a.val ∈ I := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact h
      · exact False.elim (hS w.val hwS a.val h hwa)
    have hbI : b.val ∈ I := by
      rcases Finset.mem_union.mp b.prop with h | h
      · exact h
      · exact False.elim (hS w.val hwS b.val h hwb)
    have hsub : ({a.val, b.val} : Finset V) ⊆ I.filter (fun y => G.Adj w.val y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haI, hwa⟩
      · exact Finset.mem_filter.mpr ⟨hbI, hwb⟩
    have h2 : 2 ≤ (I.filter (fun y => G.Adj w.val y)).card := by
      have hne_val : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      calc 2 = ({a.val, b.val} : Finset V).card := (Finset.card_pair hne_val).symm
        _ ≤ (I.filter (fun y => G.Adj w.val y)).card := Finset.card_le_card hsub
    have h1 := hdeg w.val hwS hne
    omega
  -- Helper: any vertex of `I` on the cycle yields a contradiction (two distinct cycle-neighbours in `S`).
  have hI_absurd : ∀ w : ((I ∪ S : Finset V) : Set V), w ∈ c.support → w.val ∈ I → False := by
    intro w hw hwI
    let cw := c.rotate w hw
    have hcw : cw.IsCycle := hc.rotate hw
    obtain ⟨a, b, hab, hwa, hwb, ha_mem, hb_mem⟩ := cycle_two_distinct_neighbors cw hcw
    have ha_c : a ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c w hw).mp ha_mem
    have hb_c : b ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c w hw).mp hb_mem
    have haS : a.val ∈ S := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact False.elim (hI w.val hwI a.val h hwa)
      · exact h
    have hbS : b.val ∈ S := by
      rcases Finset.mem_union.mp b.prop with h | h
      · exact False.elim (hI w.val hwI b.val h hwb)
      · exact h
    have ha_eq : a.val = x₀ := hS_eq a ha_c haS
    have hb_eq : b.val = x₀ := hS_eq b hb_c hbS
    exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))
  rcases Finset.mem_union.mp u.prop with huI | huS
  · exact hI_absurd u (SimpleGraph.Walk.start_mem_support c) huI
  · obtain ⟨a, _, _, hua, _, ha_mem, _⟩ := cycle_two_distinct_neighbors c hc
    have haI : a.val ∈ I := by
      rcases Finset.mem_union.mp a.prop with h | h
      · exact h
      · exact False.elim (hS u.val huS a.val h hua)
    exact hI_absurd a ha_mem haI

/-- Unconditional lower bound `b(G) + 2 ≤ 2 f(G)` for any graph with `2 ≤ b(G)`. -/
private lemma b_add_two_le_two_f (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb2 : 2 ≤ G.largestInducedBipartiteSubgraphSize) :
    G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨B, hB, hBcard⟩ := exists_max_bipartite G
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hB
  rcases hB with ⟨c, hc⟩
  let X := B.filter (fun v => c v = 0)
  let Y := B.filter (fun v => c v = 1)
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1; exact absurd h1 (by decide)
  have hunion : X ∪ Y = B := by
    ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      match c v with
      | ⟨0, _⟩ => exact Or.inl ⟨hv, rfl⟩
      | ⟨1, _⟩ => exact Or.inr ⟨hv, rfl⟩
  have hsum : X.card + Y.card = B.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact hc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have isAcyclic_indep : ∀ (I : Finset V), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      (G.induce (I : Set V)).IsAcyclic := by
    intro I hI u c hc
    have hlen := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ w _ hadj _ => exact hI u.val u.prop w.val w.prop hadj
  by_cases hX0 : X = ∅
  · have hYB : Y = B := by rw [← hunion, hX0, Finset.empty_union]
    have hf := card_le_forest G B (isAcyclic_indep B (hYB ▸ hYind))
    omega
  · by_cases hY0 : Y = ∅
    · have hXB : X = B := by rw [← hunion, hY0, Finset.union_empty]
      have hf := card_le_forest G B (isAcyclic_indep B (hXB ▸ hXind))
      omega
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hF1 : (G.induce ((X ∪ {y0} : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_indep_union_leaves G X {y0}
          (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0))
          hXind
          (fun u hu v hv hadj => by
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
          y0
          (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
      have hF2 : (G.induce ((Y ∪ {x0} : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_indep_union_leaves G Y {x0}
          (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0))
          hYind
          (fun u hu v hv hadj => by
            rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
          x0
          (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
      have hc1 : X.card + 1 ≤ G.largestInducedForestSize := by
        have h := card_le_forest G (X ∪ {y0}) hF1
        rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0)),
          Finset.card_singleton] at h
      have hc2 : Y.card + 1 ≤ G.largestInducedForestSize := by
        have h := card_le_forest G (Y ∪ {x0}) hF2
        rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0)),
          Finset.card_singleton] at h
      omega

/-- Any graph with at least 2 vertices has `2 ≤ b(G)`. -/
private lemma two_le_b_of_two_le_card (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    2 ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  have h1 : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
  obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
  have hbip : (G.induce (({u, v} : Finset V) : Set V)).IsBipartite := by
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    refine ⟨fun x => if x = u then 0 else 1, ?_⟩
    intro a ha b hb hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (G.ne_of_adj hadj rfl)
    · simp [huv.symm]
    · simp [huv.symm]
    · exact False.elim (G.ne_of_adj hadj rfl)
  have h := card_le_bipartite G {u, v} hbip
  rwa [Finset.card_pair huv] at h

omit [Fintype V] in
/-- An edgeless induced subgraph on at least two vertices cannot have path cover number 1. -/
private lemma not_indep_of_pathCoverNumber_eq_one (G : SimpleGraph V) (B : Finset V)
    (hB2 : 2 ≤ B.card) (hBind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hp1 : (G.induce (B : Set V)).pathCoverNumber = 1) : False := by
  classical
  let H := G.induce (B : Set V)
  have hne : ({ k | ∃ P : Finset (Finset (B : Set V)), P.card = k ∧ H.IsPathCover P }).Nonempty := by
    refine ⟨(Finset.univ.image (fun x : (B : Set V) => ({x} : Finset (B : Set V)))).card,
      Finset.univ.image (fun x : (B : Set V) => ({x} : Finset (B : Set V))), rfl, ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨x1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨x2, _, rfl⟩
      rw [Finset.disjoint_singleton]
      exact fun heq => hne (by subst heq; rfl)
    · intro x _
      rw [Finset.mem_biUnion]
      exact ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, Finset.mem_singleton_self x⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
      exact ⟨x, x, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  obtain ⟨P, hPcard, hP⟩ := Nat.sInf_mem hne
  change H.pathCoverNumber = 1 at hp1
  unfold SimpleGraph.pathCoverNumber at hp1
  rw [hp1] at hPcard
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hPcard
  obtain ⟨u, v, q, _, hs⟩ := hP.2.2 s (Finset.mem_singleton_self s)
  have hqnil : s.card = 1 := by
    cases q with
    | nil => simp [hs]
    | @cons _ w _ hadj _ => exact False.elim (hBind u.val u.prop w.val w.prop hadj)
  have hcov : (Finset.univ : Finset (B : Set V)).card ≤ s.card := by
    have hsub : (Finset.univ : Finset (B : Set V)) ⊆ s := by
      intro x hx
      have hmem := hP.2.1 hx
      simpa using hmem
    exact Finset.card_le_card hsub
  have hcardB : (Finset.univ : Finset (B : Set V)).card = B.card := by
    simp
  omega

/-- One-sided DHP extraction from `f(G) = |X| + 1` on a bipartition `X ⊔ Y`. -/
private lemma dhp_of_forest_eq_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hf : G.largestInducedForestSize = X.card + 1)
    (W : Finset V) (hWY : W ⊆ Y) (hW2 : 2 ≤ W.card) :
    W.card ≤ (X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)).card := by
  let Z := X.filter (fun x => 2 ≤ (W.filter (fun y => G.Adj x y)).card)
  show W.card ≤ Z.card
  have hZX : Z ⊆ X := Finset.filter_subset _ _
  have hWind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv => hYind u (hWY hu) v (hWY hv)
  by_cases hZ0 : Z = ∅
  · have hacyc : (G.induce ((W ∪ X : Finset V) : Set V)).IsAcyclic := by
      obtain ⟨w0, _⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      apply isAcyclic_indep_union_leaves G W X (Disjoint.mono_left hWY hdisj.symm)
        hWind hXind w0
      intro x hx _
      have hxZ : x ∉ Z := by simp [hZ0]
      simp only [Z, Finset.mem_filter, not_and, not_le] at hxZ
      have := hxZ hx
      omega
    have hle := card_le_forest G (W ∪ X) hacyc
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left hWY hdisj.symm)] at hle
    omega
  · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hZ0
    have hx0X : x0 ∈ X := hZX hx0
    let S := (X \ Z) ∪ {x0}
    have hSX : S ⊆ X := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · rw [Finset.mem_singleton.mp h]; exact hx0X
    have hdisjWS : Disjoint W S := Disjoint.mono hWY hSX hdisj.symm
    have hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv => hXind u (hSX hu) v (hSX hv)
    have hacyc : (G.induce ((W ∪ S : Finset V) : Set V)).IsAcyclic := by
      apply isAcyclic_indep_union_leaves G W S hdisjWS hWind hSind x0
      intro x hx hne
      have hxXZ : x ∈ X \ Z := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hne
      have hxX := (Finset.mem_sdiff.mp hxXZ).1
      have hxnotZ := (Finset.mem_sdiff.mp hxXZ).2
      simp only [Z, Finset.mem_filter, not_and, not_le] at hxnotZ
      have := hxnotZ hxX
      omega
    have hle := card_le_forest G (W ∪ S) hacyc
    have hx0not : x0 ∉ X \ Z := by simp [hx0]
    have hScard : S.card = X.card - Z.card + 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx0not),
        Finset.card_singleton, Finset.card_sdiff_of_subset hZX]
    have hZleX : Z.card ≤ X.card := Finset.card_le_card hZX
    rw [Finset.card_union_of_disjoint hdisjWS, hScard] at hle
    omega

end

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2.H2 := by
  intro h1 h2 V _ _ G hn hconn h2c hnb hsc hsub hA hC hB hE hD
  classical
  have hb2 : 2 ≤ G.largestInducedBipartiteSubgraphSize := two_le_b_of_two_le_card G (by omega)
  have hp1 : 1 ≤ G.pathCoverNumber := pathCoverNumber_pos_of_nonempty G (Fintype.card_pos_iff.mp (by omega))
  by_cases hp_eq1 : G.pathCoverNumber = 1
  · rw [hp_eq1]
    have h := b_add_two_le_two_f G hb2
    omega
  · by_cases hp_eq2 : G.pathCoverNumber = 2
    · by_cases hdone : 2 + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize
      · simpa [hp_eq2] using hdone
      · have hle_f : 2 * G.largestInducedForestSize ≤ G.largestInducedBipartiteSubgraphSize + 2 := by omega
        have hsub1 : ∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
            B.card = G.largestInducedBipartiteSubgraphSize →
            (G.induce (B : Set V)).pathCoverNumber = 1 := by
          intro B hBip hBcard
          have hlt := hsub B hBip hBcard
          have hpos : 1 ≤ (G.induce (B : Set V)).pathCoverNumber := by
            apply pathCoverNumber_pos_of_nonempty
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨⟨b, hb⟩⟩
          omega
        rw [hp_eq2]
        apply h1 V G hn hconn h2c hnb hp_eq2 (by simpa [hp_eq2] using hsc) hsub1 hE
        intro B X Y hBcard hdisj hunion hXind hYind
        have hsum : X.card + Y.card = B.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hBip : (G.induce (B : Set V)).IsBipartite := by
          rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
          refine ⟨fun v => if v ∈ X then 0 else 1, ?_⟩
          intro u hu v hv hadj
          rw [← hunion, Finset.mem_union] at hu hv
          rcases hu with huX | huY <;> rcases hv with hvX | hvY
          · exact False.elim (hXind u huX v hvX hadj)
          · have hvnotX : v ∉ X := Finset.disjoint_right.mp hdisj hvY
            simp [huX, hvnotX]
          · have hunotX : u ∉ X := Finset.disjoint_right.mp hdisj huY
            simp [hunotX, hvX]
          · exact False.elim (hYind u huY v hvY hadj)
        have hBp1 : (G.induce (B : Set V)).pathCoverNumber = 1 := hsub1 B hBip hBcard
        have hXne : X.Nonempty := by
          by_contra hXe
          rw [Finset.not_nonempty_iff_eq_empty] at hXe
          have hYB : Y = B := by rw [← hunion, hXe, Finset.empty_union]
          exact not_indep_of_pathCoverNumber_eq_one G B (by omega) (hYB ▸ hYind) hBp1
        have hYne : Y.Nonempty := by
          by_contra hYe
          rw [Finset.not_nonempty_iff_eq_empty] at hYe
          have hXB : X = B := by rw [← hunion, hYe, Finset.union_empty]
          exact not_indep_of_pathCoverNumber_eq_one G B (by omega) (hXB ▸ hXind) hBp1
        obtain ⟨x0, hx0⟩ := hXne
        obtain ⟨y0, hy0⟩ := hYne
        have hfX : X.card + 1 ≤ G.largestInducedForestSize := by
          have hacyc : (G.induce ((X ∪ {y0} : Finset V) : Set V)).IsAcyclic :=
            isAcyclic_indep_union_leaves G X {y0}
              (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0))
              hXind (fun u hu v hv hadj => by
                rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
              y0 (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
          have h := card_le_forest G (X ∪ {y0}) hacyc
          rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hy0)),
            Finset.card_singleton] at h
        have hfY : Y.card + 1 ≤ G.largestInducedForestSize := by
          have hacyc : (G.induce ((Y ∪ {x0} : Finset V) : Set V)).IsAcyclic :=
            isAcyclic_indep_union_leaves G Y {x0}
              (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0))
              hYind (fun u hu v hv hadj => by
                rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact G.ne_of_adj hadj rfl)
              x0 (fun x hx hne => by rw [Finset.mem_singleton] at hx; exact absurd hx hne)
          have h := card_le_forest G (Y ∪ {x0}) hacyc
          rwa [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hdisj hx0)),
            Finset.card_singleton] at h
        have hXY : X.card = Y.card := by omega
        have hf_eq : G.largestInducedForestSize = X.card + 1 := by omega
        have hf_eqY : G.largestInducedForestSize = Y.card + 1 := by omega
        refine ⟨hXY, hf_eq, ?_, ?_, ?_, ?_, ?_⟩
        · exact dhp_of_forest_eq_succ G X Y hdisj hXind hYind hf_eq
        · exact dhp_of_forest_eq_succ G Y X hdisj.symm hYind hXind hf_eqY
        · intro o ho
          have hble := b_le_b_delete G B o hBip ho
          have hlt := hB o
          have hpos : 1 ≤ (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber := by
            apply pathCoverNumber_pos_of_nonempty
            have hc : 1 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
            obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hc
            by_cases hao : a = o
            · exact ⟨⟨b, by simp [hao ▸ hab.symm]⟩⟩
            · exact ⟨⟨a, by simp [hao]⟩⟩
          omega
        · intro o ho y hy hnoy
          by_contra hlt
          push Not at hlt
          have hdisj_o : Disjoint X ({o, y} : Finset V) := by
            rw [Finset.disjoint_right]
            intro v hv hvX
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact ho (hunion ▸ Finset.mem_union_left Y hvX)
            · exact Finset.disjoint_left.mp hdisj hvX hy
          have hS_ind : ∀ u ∈ ({o, y} : Finset V), ∀ v ∈ ({o, y} : Finset V), ¬ G.Adj u v := by
            intro u hu v hv hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact G.ne_of_adj hadj rfl
            · exact hnoy hadj
            · exact hnoy hadj.symm
            · exact G.ne_of_adj hadj rfl
          have hacyc : (G.induce ((X ∪ ({o, y} : Finset V) : Finset V) : Set V)).IsAcyclic :=
            isAcyclic_indep_union_leaves G X {o, y} hdisj_o hXind hS_ind y
              (fun x hx hne => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · omega
                · exact absurd rfl hne)
          have hle := card_le_forest G (X ∪ {o, y}) hacyc
          have hoy : o ≠ y := fun heq => ho (hunion ▸ Finset.mem_union_right X (heq ▸ hy))
          rw [Finset.card_union_of_disjoint hdisj_o, Finset.card_pair hoy] at hle
          omega
        · intro o ho x hx hnox
          by_contra hlt
          push Not at hlt
          have hdisj_o : Disjoint Y ({o, x} : Finset V) := by
            rw [Finset.disjoint_right]
            intro v hv hvY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact ho (hunion ▸ Finset.mem_union_right X hvY)
            · exact Finset.disjoint_right.mp hdisj hvY hx
          have hS_ind : ∀ u ∈ ({o, x} : Finset V), ∀ v ∈ ({o, x} : Finset V), ¬ G.Adj u v := by
            intro u hu v hv hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact G.ne_of_adj hadj rfl
            · exact hnox hadj
            · exact hnox hadj.symm
            · exact G.ne_of_adj hadj rfl
          have hacyc : (G.induce ((Y ∪ ({o, x} : Finset V) : Finset V) : Set V)).IsAcyclic :=
            isAcyclic_indep_union_leaves G Y {o, x} hdisj_o hYind hS_ind x
              (fun y hy hne => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · omega
                · exact absurd rfl hne)
          have hle := card_le_forest G (Y ∪ {o, x}) hacyc
          have hox : o ≠ x := fun heq => ho (hunion ▸ Finset.mem_union_left Y (heq ▸ hx))
          rw [Finset.card_union_of_disjoint hdisj_o, Finset.card_pair hox] at hle
          omega
    · exact h2 V G hn hconn h2c hnb (by omega) hsc hsub hA hC hB hE hD

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1
