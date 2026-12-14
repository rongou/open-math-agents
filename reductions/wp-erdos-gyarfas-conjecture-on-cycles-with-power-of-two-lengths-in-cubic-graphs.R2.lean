import OMAStatements.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs

/-!
Descend across a cut vertex, allowing one marked vertex to have degree two.
The surviving block has no cut vertex. Its other vertices still have degree
at least three, so the exceptional vertex records the entire loss at the cut.
-/

namespace ErdősGyárfásBridge

open SimpleGraph

private theorem bridge_isBridge {V : Type} (G : SimpleGraph V) (r : V) :
    (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)).IsBridge s(Sum.inl r, Sum.inr r) :=
  isBridge_sup_edge.mpr (IsBridge.of_not_reachable (not_reachable_sum_inl_inr r r))

private theorem cycle_in_sum {V : Type} (G : SimpleGraph V) (r : V) {v : V ⊕ V}
    (p : (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)).Walk v v) (hc : p.IsCycle) :
    ∃ q : (G.sum G).Walk v v, q.IsCycle ∧ q.length = p.length := by
  have h : ∀ e ∈ p.edges, e ∈ (G.sum G).edgeSet := by
    intro e he
    have hm := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at hm
    rcases hm with hd | hd
    · exact hd
    · have heq := edgeSet_edge_subset hd
      have heq' : e = s(Sum.inl r, Sum.inr r) := heq
      subst e
      exact False.elim ((bridge_isBridge G r).notMem_edges_of_isCycle hc he)
  exact ⟨p.transfer _ h, hc.transfer _, p.length_transfer h⟩

private theorem walk_support_stays_in {X : Type} {H : SimpleGraph X} {s : Set X}
    (closed : ∀ {x y}, H.Adj x y → x ∈ s → y ∈ s) {a b : X}
    (p : H.Walk a b) (ha : a ∈ s) : ∀ x ∈ p.support, x ∈ s := by
  induction p with
  | nil => simpa
  | @cons a b c hab q ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun eq => eq ▸ ha) (ih (closed hab ha) x)

private theorem project_cycle {V : Type} {G : SimpleGraph V} {H : SimpleGraph (V ⊕ V)}
    (f : G ↪g H) (proj : V ⊕ V → V) (hproj : ∀ a, proj (f a) = a)
    (closed : ∀ {x y}, H.Adj x y → x ∈ Set.range f → y ∈ Set.range f)
    {a : V} (p : H.Walk (f a) (f a)) (hc : p.IsCycle) :
    ∃ q : G.Walk a a, q.IsCycle ∧ q.length = p.length := by
  let S := Set.range f
  have hs := walk_support_stays_in closed p (Set.mem_range_self a)
  let q := p.induce S hs
  let j : H.induce S →g G := {
    toFun := fun x => proj x.val
    map_rel' := by
      rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩ h
      change G.Adj (proj (f u)) (proj (f v))
      rw [hproj, hproj]
      exact f.map_rel_iff.mp h }
  have hinj : Function.Injective j := by
    rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩ he
    change proj (f u) = proj (f v) at he
    rw [hproj, hproj] at he
    subst v
    rfl
  have eq : q.map (Embedding.induce S (G := H)).toHom = p := p.map_induce hs
  have hq : q.IsCycle :=
    (Walk.isCycle_map_iff_of_injective (Embedding.induce S (G := H)).injective).mp (by rw [eq]; exact hc)
  refine ⟨(q.map j).copy (hproj a) (hproj a), ?_, ?_⟩
  · simpa using (Walk.isCycle_map_iff_of_injective hinj).mpr hq
  · rw [Walk.length_copy, Walk.length_map]
    calc
      q.length = (q.map (Embedding.induce S (G := H)).toHom).length := (Walk.length_map ..).symm
      _ = p.length := congrArg Walk.length eq

private theorem sum_cycle {V : Type} (G : SimpleGraph V) {v : V ⊕ V}
    (p : (G.sum G).Walk v v) (hc : p.IsCycle) :
    ∃ (a : V) (q : G.Walk a a), q.IsCycle ∧ q.length = p.length := by
  cases v with
  | inl a =>
    obtain ⟨q, hq⟩ := project_cycle (Embedding.sumInl : G ↪g G.sum G) (Sum.elim id id)
      (fun _ => rfl) (by rintro x y h ⟨z, rfl⟩; cases y <;> simp_all) p hc
    exact ⟨a, q, hq⟩
  | inr a =>
    obtain ⟨q, hq⟩ := project_cycle (Embedding.sumInr : G ↪g G.sum G) (Sum.elim id id)
      (fun _ => rfl) (by rintro x y h ⟨z, rfl⟩; cases y <;> simp_all) p hc
    exact ⟨a, q, hq⟩


private theorem degree_lower_bound {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : V ↪ W) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    (r : V) (z : W) (hz : H.Adj (f r) z) (hfz : z ∉ Set.range f)
    (hr : 2 ≤ G.degree r) (hothers : ∀ v ≠ r, 3 ≤ G.degree v) (v : V) :
    3 ≤ H.degree (f v) := by
  classical
  let nbrs := (G.neighborFinset v).map f
  have hcard : nbrs.card = G.degree v := Finset.card_map _
  have hsub : nbrs ⊆ H.neighborFinset (f v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact (H.mem_neighborFinset (f v) (f u)).mpr (hf ((G.mem_neighborFinset v u).mp hu))
  by_cases heq : v = r
  · have hn : z ∉ nbrs := fun h => by
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h
      exact hfz ⟨u, hu⟩
    have hi : insert z nbrs ⊆ H.neighborFinset (f v) := by
      apply Finset.insert_subset_iff.mpr
      exact ⟨(H.mem_neighborFinset (f v) z).mpr (heq.symm ▸ hz), hsub⟩
    have hle := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem hn, hcard, card_neighborFinset_eq_degree] at hle
    rw [heq] at hle ⊢
    omega
  · have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at hle
    exact (hothers v heq).trans hle

theorem pointed_of_minDegree
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ G.minDegree → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hr : 2 ≤ G.degree r) (hothers : ∀ v ≠ r, 3 ≤ G.degree v) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  classical
  have : Nonempty (V ⊕ V) := ⟨Sum.inl r⟩
  have hdeg : 3 ≤ (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)).minDegree := by
    apply le_minDegree_of_forall_le_degree
    intro v
    cases v with
    | inl v =>
      exact degree_lower_bound G (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)) ⟨Sum.inl, Sum.inl_injective⟩
        (fun h => Or.inl h) r (.inr r) (by simp [SimpleGraph.edge_adj])
        (by simp) hr hothers v
    | inr v =>
      exact degree_lower_bound G (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)) ⟨Sum.inr, Sum.inr_injective⟩
        (fun h => Or.inl h) r (.inl r) (by simp [SimpleGraph.edge_adj])
        (by simp) hr hothers v
  obtain ⟨v, p, hp, k, hk⟩ := h (V ⊕ V) (G.sum G ⊔ SimpleGraph.edge (.inl r) (.inr r)) hdeg
  obtain ⟨q, hq, hql⟩ := cycle_in_sum G r p hp
  obtain ⟨a, c, hc, hcl⟩ := sum_cycle G q hq
  exact ⟨a, c, hc, k, hcl.trans (hql.trans hk)⟩
end ErdősGyárfásBridge

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2

open SimpleGraph
open scoped Classical

/-- One side of a separation can be retained with just one marked vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) → ¬ (∀ c, (G.induce {v | v ≠ c}).Preconnected) →
    ∃ U : Set V, U ≠ Set.univ ∧ ∃ s : U, (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v)

/-- The remaining case has no cut vertex and only the marked vertex may have degree two. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) → (∀ c, (G.induce {v | v ≠ c}).Preconnected) → (∃ (v : _) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k)

theorem lift_cycle {V : Type} {G : SimpleGraph V} {U : Set V}
    (h : (∃ (v : _) (c : (G.induce U).Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k)) : (∃ (v : _) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k) := by
  obtain ⟨v,c,hc,k,hk⟩ := h
  let e := SimpleGraph.Embedding.induce (G := G) U
  exact ⟨e v, c.map e.toHom, hc.map e.injective, k, by simpa using hk⟩

theorem marked_case (step : H1) (blockCase : H2)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hr : (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v)) : (∃ (v : _) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k) := by
  suffices allSizes : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (s : W), Fintype.card W = n → (2 ≤ H.degree s ∧ ∀ v, v ≠ s → 3 ≤ H.degree v) → (∃ (v : _) (c : H.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k) by
    exact allSizes _ V G r rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H _ s size marked
    by_cases h : (∀ c, (H.induce {v | v ≠ c}).Preconnected)
    · exact blockCase W H s marked h
    · obtain ⟨U, proper, t, ht⟩ := step W H s marked h
      obtain ⟨v,hv⟩ : ∃ v, v ∉ U := by
        by_contra! hall
        exact proper (Set.eq_univ_of_forall hall)
      have smaller : Fintype.card U < n := size ▸ Fintype.card_subtype_lt hv
      exact lift_cycle (ih _ smaller U (H.induce U) t rfl ht)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs.main := by
  intro step blockCase V _ G _ hg
  cases isEmpty_or_nonempty V with
  | inl h => simp at hg
  | inr h =>
    let r : V := Classical.choice h
    exact marked_case step blockCase V G r
      ⟨le_trans (by decide : 2 ≤ 3) (hg.trans (G.minDegree_le_degree r)),
       fun v _ => hg.trans (G.minDegree_le_degree v)⟩


/-- The cut-vertex reduction has a converse: a bridge between two copies
raises the degree of each marked vertex and cannot lie on any simple cycle. -/
theorem equivalent_to_block_case (descent : H1) :
    (type_of% @OMA.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs.main) ↔ H2 := by
  constructor
  · intro original V _ G _ r marked _
    exact ErdősGyárfásBridge.pointed_of_minDegree original G r marked.1 marked.2
  · exact main descent

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2
