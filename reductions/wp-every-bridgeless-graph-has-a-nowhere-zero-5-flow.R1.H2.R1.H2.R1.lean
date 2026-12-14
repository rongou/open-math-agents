import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1

/-!
# Structural reduction of `wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R1.H2`

We establish five unconditional flow theorems for finite bridgeless simple graphs:

1. **Eulerian nowhere-zero `2`-flow theorem**: every finite graph whose vertices all have even
   degree decomposes into edge-disjoint cycles and admits an antisymmetric flow with `|f u v| = 1`
   on every edge (hence a nowhere-zero `5`-flow).
2. **Two-even-subgraph `4`-flow criterion**: if `E(G)` is covered by two even-degree subgraphs
   `H₁, H₂ ≤ G`, combining their `2`-flows via `2 * f₁ + f₂` produces a nowhere-zero `4`-flow
   (`0 < |f u v| ≤ 3 < 5`).
3. **No degree-`1` vertices**: every bridgeless graph has no vertex of degree `1`.
4. **Complete elimination of `|V| = 4`**: every bridgeless simple graph on `4` vertices is either
   Eulerian, the diamond `K_4 - e` (covered by two triangles), or `K_4` (covered by two `4`-cycles),
   hence admits a nowhere-zero `4`-flow; this pushes the order bound to `5 ≤ |V|`.
5. **Non-`2`-even-cover core**: every remaining graph has `5 ≤ |V|`, is non-Eulerian, has no
   covering by two even-degree subgraphs, and has no degree-`1` vertex.

The remaining core splits structurally by minimum degree into:
* `H1`: graphs containing a vertex of degree `0` or `2` (`∃ v, (G.neighborSet v).ncard ≤ 2`).
* `H2`: graphs of minimum degree at least `3` (`∀ v, 3 ≤ (G.neighborSet v).ncard`), the core
  minimum-degree-3 regime on `5 ≤ |V|` vertices.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1

open OMA.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow
open OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
open OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1
open SimpleGraph Finset

/-! ### Part 1: Cycle flow construction and Eulerian nowhere-zero `2`-flows -/

private lemma walk_getElem_support {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.support.length),
      w.support[i]'hi = w.getVert i
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ w', i + 1, hi => by
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact walk_getElem_support w' i (by simpa [Walk.support_cons] using hi)

/-- Directed unit flow supported on a simple cycle `c` of `G`, together with the even-degree
preservation of deleting `c.edges`. -/
private lemma exists_cycle_flow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ f : V → V → ℤ,
      (∀ x y, f y x = -f x y) ∧
      (∀ x y, s(x, y) ∉ c.edges → f x y = 0) ∧
      (∀ x y, s(x, y) ∈ c.edges → |f x y| = 1) ∧
      (∀ x, ∑ y : V, f x y = 0) ∧
      (∀ x : V, Even ((G.neighborFinset x).filter (fun y => s(x, y) ∈ c.edges)).card) := by
  classical
  have hL : 3 ≤ c.length := hc.three_le_length
  let L := c.length
  let gv : Fin L → V := fun i => c.getVert i.1
  have hgv_inj : Function.Injective gv := by
    intro i j hij
    exact Fin.ext (hc.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
      (show j.1 ≤ c.length - 1 by omega) hij)
  let succ : Fin L → Fin L := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let pred : Fin L → Fin L := fun i => ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hsucc_pred : ∀ i : Fin L, succ (pred i) = i := by
    intro i
    apply Fin.ext
    dsimp [succ, pred]
    rw [Nat.mod_add_mod, show i.1 + L - 1 + 1 = i.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hpred_succ : ∀ i : Fin L, pred (succ i) = i := by
    intro i
    apply Fin.ext
    dsimp [succ, pred]
    by_cases hi : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + L - 1 = i.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have heq : i.1 + 1 = L := by omega
      rw [heq, Nat.mod_self, show 0 + L - 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have hsucc_ne_pred : ∀ i : Fin L, succ i ≠ pred i := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp [succ, pred] at hval
    by_cases hi0 : i.1 = 0
    · rw [hi0, Nat.mod_eq_of_lt (by omega), show 0 + L - 1 = L - 1 by omega,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · by_cases him1 : i.1 + 1 = L
      · rw [him1, Nat.mod_self, show i.1 + L - 1 = (i.1 - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega), show i.1 + L - 1 = (i.1 - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega
  have hwrap : c.getVert L = c.getVert 0 := by
    change c.getVert c.length = c.getVert 0
    rw [Walk.getVert_length, Walk.getVert_zero]
  have hgv_adj : ∀ i : Fin L, G.Adj (gv i) (gv (succ i)) := by
    intro i
    have hadj := c.adj_getVert_succ i.2
    by_cases hi : i.1 + 1 < L
    · simpa [gv, succ, Nat.mod_eq_of_lt hi] using hadj
    · have heq : i.1 + 1 = L := by omega
      have hval : c.getVert (i.1 + 1) = c.getVert 0 := by rw [heq, hwrap]
      rw [hval] at hadj
      simpa [gv, succ, heq, Nat.mod_self] using hadj
  have hgv_edges_iff : ∀ x y : V,
      s(x, y) ∈ c.edges ↔ ∃ i : Fin L, (x = gv i ∧ y = gv (succ i)) ∨ (x = gv (succ i) ∧ y = gv i) := by
    have hsup_len : c.support.length = L + 1 := c.length_support
    have htail_len : c.support.tail.length = L := by
      cases hs : c.support with
      | nil => exact absurd hs c.support_ne_nil
      | cons _ _ =>
        rw [hs, List.length_cons] at hsup_len
        simp; omega
    have hedges_map : c.edges =
        (List.range L).map (fun k => s(c.getVert k, c.getVert (k + 1))) := by
      rw [Walk.edges_eq_zipWith_support]
      apply List.ext_getElem
      · simp [hsup_len, htail_len]
      · intro k hk1 hk2
        have hk : k < L := by simpa using hk2
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
        rw [walk_getElem_support c k (by omega), List.getElem_tail,
          walk_getElem_support c (k + 1) (by omega)]
    intro x y
    rw [hedges_map, List.mem_map]
    constructor
    · rintro ⟨k, hk, heq⟩
      rw [List.mem_range] at hk
      let i : Fin L := ⟨k, hk⟩
      have hnext : c.getVert (k + 1) = gv (succ i) := by
        by_cases hlt : k + 1 < L
        · simp [gv, succ, i, Nat.mod_eq_of_lt hlt]
        · have hkeq : k + 1 = L := by omega
          simp [gv, succ, i, hkeq, Nat.mod_self, hwrap]
      rw [hnext, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨i, Or.inr ⟨h2.symm, h1.symm⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨i.1, List.mem_range.mpr i.2, ?_⟩
        have hnext : c.getVert (i.1 + 1) = gv (succ i) := by
          by_cases hlt : i.1 + 1 < L
          · simp [gv, succ, Nat.mod_eq_of_lt hlt]
          · have hkeq : i.1 + 1 = L := by omega
            simp [gv, succ, hkeq, Nat.mod_self, hwrap]
        rw [hnext]
      · refine ⟨i.1, List.mem_range.mpr i.2, ?_⟩
        have hnext : c.getVert (i.1 + 1) = gv (succ i) := by
          by_cases hlt : i.1 + 1 < L
          · simp [gv, succ, Nat.mod_eq_of_lt hlt]
          · have hkeq : i.1 + 1 = L := by omega
            simp [gv, succ, hkeq, Nat.mod_self, hwrap]
        rw [hnext, Sym2.eq_swap]
  let isFwd (x y : V) : Prop := ∃ i : Fin L, x = gv i ∧ y = gv (succ i)
  have hnot_both : ∀ x y : V, ¬ (isFwd x y ∧ isFwd y x) := by
    rintro x y ⟨⟨i, rfl, rfl⟩, ⟨j, hj1, hj2⟩⟩
    have h1 : succ i = j := hgv_inj hj1
    have h2 : i = succ j := hgv_inj hj2
    have h3 : succ (succ i) = i := h1 ▸ h2.symm
    have h4 : succ i = pred i := by
      calc succ i = pred (succ (succ i)) := (hpred_succ (succ i)).symm
        _ = pred i := congrArg pred h3
    exact hsucc_ne_pred i h4
  let f : V → V → ℤ := fun x y =>
    if isFwd x y then 1 else if isFwd y x then -1 else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp [f]
    by_cases hxy : isFwd x y
    · have hyx : ¬ isFwd y x := fun h => hnot_both x y ⟨hxy, h⟩
      simp [hxy, hyx]
    · by_cases hyx : isFwd y x
      · simp [hxy, hyx]
      · simp [hxy, hyx]
  · intro x y hnot
    dsimp [f]
    have h1 : ¬ isFwd x y := fun h => hnot ((hgv_edges_iff x y).mpr (by
      rcases h with ⟨i, hi1, hi2⟩; exact ⟨i, Or.inl ⟨hi1, hi2⟩⟩))
    have h2 : ¬ isFwd y x := fun h => hnot ((hgv_edges_iff x y).mpr (by
      rcases h with ⟨i, hi1, hi2⟩; exact ⟨i, Or.inr ⟨hi2, hi1⟩⟩))
    rw [if_neg h1, if_neg h2]
  · intro x y hmem
    rcases (hgv_edges_iff x y).mp hmem with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h1 : isFwd (gv i) (gv (succ i)) := ⟨i, rfl, rfl⟩
      simp [f, h1]
    · have h2 : isFwd (gv i) (gv (succ i)) := ⟨i, rfl, rfl⟩
      have h1 : ¬ isFwd (gv (succ i)) (gv i) := fun h => hnot_both _ _ ⟨h, h2⟩
      simp [f, h1, h2]
  · intro x
    by_cases hx : ∃ i : Fin L, x = gv i
    · obtain ⟨i, rfl⟩ := hx
      have hne_sp : gv (succ i) ≠ gv (pred i) := fun h => hsucc_ne_pred i (hgv_inj h)
      have hval_s : f (gv i) (gv (succ i)) = 1 := by
        have h1 : isFwd (gv i) (gv (succ i)) := ⟨i, rfl, rfl⟩
        simp [f, h1]
      have hval_p : f (gv i) (gv (pred i)) = -1 := by
        have h2 : isFwd (gv (pred i)) (gv i) := ⟨pred i, rfl, congrArg gv (hsucc_pred i).symm⟩
        have h1 : ¬ isFwd (gv i) (gv (pred i)) := fun h => hnot_both _ _ ⟨h, h2⟩
        simp [f, h1, h2]
      have hval_other : ∀ y : V, y ≠ gv (succ i) → y ≠ gv (pred i) → f (gv i) y = 0 := by
        intro y hys hyp
        have h1 : ¬ isFwd (gv i) y := by
          rintro ⟨j, hj1, hj2⟩
          have hij : i = j := hgv_inj hj1
          exact hys (hj2.trans (congrArg (fun t => gv (succ t)) hij.symm))
        have h2 : ¬ isFwd y (gv i) := by
          rintro ⟨j, hj1, hj2⟩
          have hji : succ j = i := hgv_inj hj2.symm
          have hj_eq : j = pred i := by
            calc j = pred (succ j) := (hpred_succ j).symm
              _ = pred i := congrArg pred hji
          exact hyp (hj1.trans (congrArg gv hj_eq))
        simp [f, h1, h2]
      have hsub : ({gv (succ i), gv (pred i)} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_sp, hval_s, hval_p]; ring
      · intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact hval_other y hy.1 hy.2
    · apply Finset.sum_eq_zero
      intro y _
      have h1 : ¬ isFwd x y := fun ⟨i, hi, _⟩ => hx ⟨i, hi⟩
      have h2 : ¬ isFwd y x := fun ⟨i, _, hi⟩ => hx ⟨succ i, hi⟩
      simp [f, h1, h2]
  · intro x
    by_cases hx : ∃ i : Fin L, x = gv i
    · obtain ⟨i, rfl⟩ := hx
      have hne_sp : gv (succ i) ≠ gv (pred i) := fun h => hsucc_ne_pred i (hgv_inj h)
      have heq_set : (G.neighborFinset (gv i)).filter (fun y => s(gv i, y) ∈ c.edges) =
          {gv (succ i), gv (pred i)} := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hmem⟩
          rcases (hgv_edges_iff (gv i) y).mp hmem with ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
          · left
            have hij : i = j := hgv_inj hj1
            exact hj2.trans (congrArg (fun t => gv (succ t)) hij.symm)
          · right
            have hji : succ j = i := hgv_inj hj1.symm
            have hj_eq : j = pred i := by
              calc j = pred (succ j) := (hpred_succ j).symm
                _ = pred i := congrArg pred hji
            exact hj2.trans (congrArg gv hj_eq)
        · rintro (rfl | rfl)
          · exact ⟨hgv_adj i, (hgv_edges_iff _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
          · have hadj : G.Adj (gv i) (gv (pred i)) := by
              have h := hgv_adj (pred i)
              rw [hsucc_pred i] at h
              exact h.symm
            exact ⟨hadj, (hgv_edges_iff _ _).mpr ⟨pred i, Or.inr ⟨congrArg gv (hsucc_pred i).symm, rfl⟩⟩⟩
      rw [heq_set, Finset.card_pair hne_sp]
      exact even_two
    · have hempty : (G.neighborFinset x).filter (fun y => s(x, y) ∈ c.edges) = ∅ := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨-, hmem⟩
        rcases (hgv_edges_iff x y).mp hmem with ⟨i, ⟨hi, _⟩ | ⟨hi, _⟩⟩
        · exact hx ⟨i, hi⟩
        · exact hx ⟨succ i, hi⟩
      rw [hempty, Finset.card_empty]
      exact Even.zero

/-- In any finite graph where every vertex has even degree, every edge lies in a simple cycle. -/
private lemma exists_cycle_of_even_deg_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ c : G.Walk a a, c.IsCycle := by
  classical
  let G' := G.deleteEdges {s(a, b)}
  -- Show `G'.Reachable a b` via handshaking on the connected component of `a` in `G'`.
  have hreach : G'.Reachable a b := by
    by_contra hnr
    let K : Finset V := Finset.univ.filter (fun v => G'.Reachable a v)
    have haK : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Reachable.refl a⟩
    have hbK : b ∉ K := fun hb => hnr (Finset.mem_filter.mp hb).2
    let HK := G'.induce (K : Set V)
    have hhand := HK.sum_degrees_eq_twice_card_edges
    have hdeg_HK : ∀ v : ↥K, HK.degree v = G'.degree v.1 := by
      intro v
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have himg : (HK.neighborFinset v).image Subtype.val = G'.neighborFinset v.1 := by
        ext w
        simp only [Finset.mem_image, mem_neighborFinset, Subtype.exists]
        constructor
        · rintro ⟨w', hw', hvw', rfl⟩; exact hvw'
        · intro hvw
          have hwK : w ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            (Finset.mem_filter.mp v.2).2.trans hvw.reachable⟩
          exact ⟨w, hwK, hvw, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hdeg_G' : ∀ v ∈ K, v ≠ a → G'.degree v = G.degree v := by
      intro v hv hva
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp only [G', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro hvw
        refine ⟨hvw, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hva rfl
        · exact hbK hv
    have hdeg_a : G'.degree a + 1 = G.degree a := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have heq : G'.neighborFinset a = (G.neighborFinset a).erase b := by
        ext w
        simp only [G', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase]
        constructor
        · rintro ⟨haw, hne⟩
          exact ⟨fun hwb => hne (by rw [hwb]), haw⟩
        · rintro ⟨hwb, haw⟩
          refine ⟨haw, ?_⟩
          rw [Sym2.eq_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hwb h
          · exact G.ne_of_adj hab h
      rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset G a b).mpr hab)]
      have hpos : 0 < (G.neighborFinset a).card :=
        Finset.card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hab⟩
      omega
    have hsum_even : Even (∑ v : ↥K, G'.degree v.1) := by
      have h1 : ∑ v : ↥K, HK.degree v = ∑ v : ↥K, G'.degree v.1 :=
        Finset.sum_congr rfl (fun v _ => hdeg_HK v)
      have h2 : ∑ v : ↥K, HK.degree v = 2 * HK.edgeFinset.card := by
        convert hhand
      rw [← h1, h2]
      exact ⟨HK.edgeFinset.card, by omega⟩
    have hsum_odd : ¬ Even (∑ v : ↥K, G'.degree v.1) := by
      have hsplit : ∑ v : ↥K, G'.degree v.1 =
          G'.degree a + ∑ v ∈ (Finset.univ : Finset ↥K).erase ⟨a, haK⟩, G'.degree v.1 := by
        exact (Finset.add_sum_erase Finset.univ (fun v : ↥K => G'.degree v.1)
          (Finset.mem_univ ⟨a, haK⟩)).symm
      rw [hsplit]
      have hrest : Even (∑ v ∈ (Finset.univ : Finset ↥K).erase ⟨a, haK⟩, G'.degree v.1) := by
        apply Finset.even_sum
        intro v hv
        have hva : v.1 ≠ a := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        rw [hdeg_G' v.1 v.2 hva]
        exact heven v.1
      have ha_odd : ¬ Even (G'.degree a) := by
        have h := heven a
        rw [Nat.even_iff] at h ⊢
        omega
      rcases hrest with ⟨t, ht⟩
      rw [Nat.even_iff] at ha_odd ⊢
      omega
    exact hsum_odd hsum_even
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  let pG : G.Walk b a := p.1.reverse.map (Hom.ofLE (deleteEdges_le _))
  have hpG_path : pG.IsPath := by
    have hrev : p.1.reverse.IsPath := Walk.IsPath.reverse p.2
    rw [Walk.isPath_def] at hrev ⊢
    simp [pG, Walk.support_map]
  have hab_not_mem : s(a, b) ∉ pG.edges := by
    intro hmem
    have hmap : pG.edges = p.1.reverse.edges := by
      simp [pG, Walk.edges_map]
    rw [hmap, Walk.edges_reverse, List.mem_reverse] at hmem
    have hadj' := Walk.adj_of_mem_edges p.1 hmem
    exact (deleteEdges_adj.mp hadj').2 (Set.mem_singleton _)
  refine ⟨Walk.cons hab pG, ?_⟩
  exact (Walk.cons_isCycle_iff pG hab).mpr ⟨hpG_path, hab_not_mem⟩

/-- **Eulerian nowhere-zero `2`-flow theorem**: every finite graph whose vertices all have even
degree admits an antisymmetric flow with `|f u v| = 1` on every edge. -/
lemma exists_two_flow_of_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) :
    ∃ f : V → V → ℤ,
      (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → |f u v| = 1) ∧
      (∀ u, ∑ v : V, f u v = 0) := by
  classical
  have ind_step : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → (∀ v : V, Even (H.degree v)) →
      ∃ f : V → V → ℤ,
        (∀ u v, f v u = -f u v) ∧
        (∀ u v, ¬ H.Adj u v → f u v = 0) ∧
        (∀ u v, H.Adj u v → |f u v| = 1) ∧
        (∀ u, ∑ v : V, f u v = 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H _ hm hHeven
      by_cases hempty : H.edgeFinset = ∅
      · refine ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ _ => rfl, ?_, fun _ => by simp⟩
        intro u v huv
        have hmem : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr huv
        rw [hempty] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · have hne : H.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := mem_edgeFinset.mp he
          obtain ⟨c, hc⟩ := exists_cycle_of_even_deg_adj H hHeven hab
          obtain ⟨fc, hfc_anti, hfc_zero, hfc_one, hfc_cons, hfc_even⟩ :=
            exists_cycle_flow H c hc
          let H' : SimpleGraph V := H.deleteEdges {e | e ∈ c.edges}
          have hH'_card_lt : H'.edgeFinset.card < m := by
            have hsub : H'.edgeFinset ⊂ H.edgeFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun e' he' => ?_, ?_⟩
              · induction e' using Sym2.ind with
                | _ x y => exact mem_edgeFinset.mpr ((deleteEdges_adj.mp (mem_edgeFinset.mp he')).1)
              intro hEq
              have hc_ne : c.edges ≠ [] := by
                intro hnil
                have hlen := c.length_edges
                rw [hnil, List.length_nil] at hlen
                have := hc.three_le_length
                omega
              obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil c.edges hc_ne
              have he0_H : e0 ∈ H.edgeFinset := by
                induction e0 using Sym2.ind with
                | _ x y => exact mem_edgeFinset.mpr (Walk.adj_of_mem_edges c he0)
              rw [← hEq, mem_edgeFinset] at he0_H
              induction e0 using Sym2.ind with
              | _ x y => exact (deleteEdges_adj.mp he0_H).2 he0
            have := Finset.card_lt_card hsub
            omega
          have hH'_even : ∀ v : V, Even (H'.degree v) := by
            intro v
            have hpart : (H'.neighborFinset v).card +
                ((H.neighborFinset v).filter (fun w => s(v, w) ∈ c.edges)).card =
                (H.neighborFinset v).card := by
              have heq1 : H'.neighborFinset v =
                  (H.neighborFinset v).filter (fun w => s(v, w) ∉ c.edges) := by
                ext w
                simp [H', mem_neighborFinset, deleteEdges_adj]
              rw [heq1, add_comm]
              exact Finset.card_filter_add_card_filter_not (fun w => s(v, w) ∈ c.edges)
            rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hpart
            have h1 := hHeven v
            have h2 := hfc_even v
            rw [Nat.even_iff] at h1 h2 ⊢
            omega
          obtain ⟨f', hf'_anti, hf'_zero, hf'_one, hf'_cons⟩ :=
            ih H'.edgeFinset.card hH'_card_lt H' rfl hH'_even
          refine ⟨fun x y => fc x y + f' x y, ?_, ?_, ?_, ?_⟩
          · intro x y; dsimp only; rw [hfc_anti, hf'_anti]; ring
          · intro x y hnot
            dsimp only
            have hnot_c : s(x, y) ∉ c.edges := fun hm => hnot (Walk.adj_of_mem_edges c hm)
            have hnot_H' : ¬ H'.Adj x y := fun h => hnot (deleteEdges_adj.mp h).1
            rw [hfc_zero x y hnot_c, hf'_zero x y hnot_H', add_zero]
          · intro x y hxy
            dsimp only
            by_cases hmem : s(x, y) ∈ c.edges
            · have hnot_H' : ¬ H'.Adj x y := fun h => (deleteEdges_adj.mp h).2 hmem
              rw [hf'_zero x y hnot_H', add_zero]
              exact hfc_one x y hmem
            · have hH'xy : H'.Adj x y := deleteEdges_adj.mpr ⟨hxy, hmem⟩
              rw [hfc_zero x y hmem, zero_add]
              exact hf'_one x y hH'xy
          · intro x
            rw [Finset.sum_add_distrib, hfc_cons x, hf'_cons x, add_zero]
  exact ind_step G.edgeFinset.card G rfl heven

/-! ### Part 2: Two-even-subgraph `4`-flow criterion, no degree-`1` vertices, and `|V| = 4` -/

/-- **Two-even-subgraph `4`-flow criterion**: if `E(G)` is covered by two even-degree subgraphs
`H₁, H₂ ≤ G`, then `G` admits a nowhere-zero `4`-flow (hence a nowhere-zero `5`-flow). -/
lemma exists_five_flow_of_two_even_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    (H₁ H₂ : SimpleGraph V) (h1 : H₁ ≤ G) (h2 : H₂ ≤ G)
    (he1 : ∀ v : V, Even (H₁.neighborSet v).ncard)
    (he2 : ∀ v : V, Even (H₂.neighborSet v).ncard)
    (hcov : ∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v) :
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0 := by
  classical
  have hdeg1 : ∀ v : V, Even (H₁.degree v) := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact he1 v
  have hdeg2 : ∀ v : V, Even (H₂.degree v) := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact he2 v
  obtain ⟨f1, hf1_anti, hf1_zero, hf1_one, hf1_cons⟩ := exists_two_flow_of_even_deg H₁ hdeg1
  obtain ⟨f2, hf2_anti, hf2_zero, hf2_one, hf2_cons⟩ := exists_two_flow_of_even_deg H₂ hdeg2
  refine ⟨fun u v => 2 * f1 u v + f2 u v, ?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only; rw [hf1_anti, hf2_anti]; ring
  · intro u v hnot
    dsimp only
    rw [hf1_zero u v (fun h => hnot (h1 h)), hf2_zero u v (fun h => hnot (h2 h))]
    ring
  · intro u v huv
    dsimp only
    by_cases h1uv : H₁.Adj u v <;> by_cases h2uv : H₂.Adj u v
    · have ha1 := hf1_one u v h1uv
      have ha2 := hf2_one u v h2uv
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha1 with h1e | h1e <;>
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha2 with h2e | h2e <;>
        (rw [h1e, h2e]; norm_num)
    · have ha1 := hf1_one u v h1uv
      rw [hf2_zero u v h2uv, add_zero, abs_mul, ha1]
      norm_num
    · have ha2 := hf2_one u v h2uv
      rw [hf1_zero u v h1uv, mul_zero, zero_add, ha2]
      norm_num
    · exact absurd (hcov u v huv) (by tauto)
  · intro u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf1_cons u, hf2_cons u]
    ring

/-- No vertex in a bridgeless graph has degree `1`. -/
lemma ne_one_deg_of_bridgeless {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (v : V) :
    (G.neighborSet v).ncard ≠ 1 := by
  classical
  intro h1
  have hcard : (G.neighborFinset v).card = 1 := by
    rw [← Set.ncard_coe_finset, coe_neighborFinset]; exact h1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hvw : G.Adj v w := by
    rw [← mem_neighborFinset, hw]
    exact Finset.mem_singleton_self w
  have hnb := hb s(v, w) hvw
  rw [SimpleGraph.isBridge_iff] at hnb
  have hreach : (G.deleteEdges {s(v, w)}).Reachable v w := by
    by_contra hnr; exact hnb hnr
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact G.loopless.irrefl v hvw
  | @cons _ z _ hvz _ =>
    have hdel := deleteEdges_adj.mp hvz
    have hz_mem : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hdel.1
    rw [hw, Finset.mem_singleton] at hz_mem
    subst hz_mem
    exact hdel.2 (Set.mem_singleton _)

/-- **Complete elimination of `|V| = 4`**: every bridgeless simple graph on `4` vertices is
covered by two even-degree subgraphs, hence admits a nowhere-zero `5`-flow. -/
lemma exists_two_even_cover_of_card_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (h4 : Fintype.card V = 4) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v) := by
  classical
  have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := by
    intro v
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h4,
      card_neighborFinset_eq_degree] at hle
    omega
  have hdeg_ne1 : ∀ v : V, G.degree v ≠ 1 := by
    intro v h1
    apply ne_one_deg_of_bridgeless G hb v
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    exact h1
  let OddV : Finset V := Finset.univ.filter (fun v => ¬ Even (G.degree v))
  have hOdd_deg3 : ∀ v ∈ OddV, G.degree v = 3 := by
    intro v hv
    have hodd := (Finset.mem_filter.mp hv).2
    have hle := hdeg_le3 v
    have hne1 := hdeg_ne1 v
    rw [Nat.even_iff] at hodd
    omega
  have hOdd_even : Even OddV.card := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hmod : (∑ v : V, G.degree v) % 2 = 0 := by rw [hhand]; omega
    have hparity : (∑ v : V, G.degree v) % 2 = OddV.card % 2 := by
      have h1 : ∀ S : Finset V, (∑ v ∈ S, G.degree v) % 2 =
          (S.filter (fun v => ¬ Even (G.degree v))).card % 2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih =>
          rw [Finset.sum_insert hx, Finset.filter_insert]
          by_cases he : Even (G.degree x)
          · rw [if_neg (not_not.mpr he)]
            rw [Nat.even_iff] at he
            omega
          · rw [if_pos he, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)]
            rw [Nat.even_iff] at he
            omega
      exact h1 Finset.univ
    rw [Nat.even_iff]
    omega
  have hOdd_le4 : OddV.card ≤ 4 := by
    have := Finset.card_le_univ OddV; omega
  have hcases : OddV.card = 0 ∨ OddV.card = 2 ∨ OddV.card = 4 := by
    rw [Nat.even_iff] at hOdd_even; omega
  rcases hcases with h0 | h2 | h4odd
  · -- Eulerian: `H₁ = G`, `H₂ = ⊥`.
    refine ⟨G, ⊥, le_rfl, bot_le, ?_, ?_, fun _ _ h => Or.inl h⟩
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
      by_contra hodd
      have hmem : v ∈ OddV := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd⟩
      have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    · intro v; simp
  · -- Exactly two odd-degree vertices `a, b` (both of degree `3`, hence universal!): diamond `K_4 - e`.
    obtain ⟨a, b, hab_ne, hOdd_eq⟩ := Finset.card_eq_two.mp h2
    have ha_deg3 : G.degree a = 3 := hOdd_deg3 a (hOdd_eq ▸ Finset.mem_insert_self a {b})
    have hb_deg3 : G.degree b = 3 := hOdd_deg3 b (hOdd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have ha_all : ∀ x : V, x ≠ a → G.Adj a x := by
      intro x hxa
      have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := fun w hw =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G a w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard_er : (Finset.univ.erase a).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h4]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, ha_deg3, hcard_er])
      rw [← mem_neighborFinset, heq]
      exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
    have hb_all : ∀ x : V, x ≠ b → G.Adj b x := by
      intro x hxb
      have hsub : G.neighborFinset b ⊆ Finset.univ.erase b := fun w hw =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G b w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard_er : (Finset.univ.erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, h4]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hb_deg3, hcard_er])
      rw [← mem_neighborFinset, heq]
      exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩
    have hrem_card : (Finset.univ \ OddV).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h4, h2]
    obtain ⟨c, d, hcd_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hc_not : c ∉ OddV := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self c {d})).2
    have hd_not : d ∉ OddV := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
    have hca : c ≠ a := fun h => hc_not (h ▸ hOdd_eq ▸ Finset.mem_insert_self a {b})
    have hcb : c ≠ b := fun h => hc_not (h ▸ hOdd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hda : d ≠ a := fun h => hd_not (h ▸ hOdd_eq ▸ Finset.mem_insert_self a {b})
    have hdb : d ≠ b := fun h => hd_not (h ▸ hOdd_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hnot_cd : ¬ G.Adj c d := by
      intro hcd
      have h3 : ({a, b, d} : Finset V) ⊆ G.neighborFinset c := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl | rfl
        · exact (ha_all c hca).symm
        · exact (hb_all c hcb).symm
        · exact hcd
      have hcard3 : ({a, b, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hdb.symm]
        simp [hab_ne, hda.symm]
      have hdeg_ge : 3 ≤ G.degree c := by
        rw [← card_neighborFinset_eq_degree]
        exact hcard3 ▸ Finset.card_le_card h3
      have hc_deg3 : G.degree c = 3 := le_antisymm (hdeg_le3 c) hdeg_ge
      apply hc_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      rw [hc_deg3]; decide
    have hall4 : ∀ x : V, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      by_cases hx : x ∈ OddV
      · rw [hOdd_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      · have hmem : x ∈ Finset.univ \ OddV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> tauto
    -- Cover by triangles `{a, b, c}` and `{a, b, d}`.
    let H₁ : SimpleGraph V :=
      { Adj := fun x y => x ≠ y ∧ x ≠ d ∧ y ≠ d
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ ⟨h, _, _⟩ => h rfl⟩ }
    let H₂ : SimpleGraph V :=
      { Adj := fun x y => x ≠ y ∧ x ≠ c ∧ y ≠ c
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ ⟨h, _, _⟩ => h rfl⟩ }
    refine ⟨H₁, H₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y ⟨hxy, hxd, hyd⟩
      rcases hall4 x with hx | hx | hx | hx <;> rcases hall4 y with hy | hy | hy | hy <;>
        (rw [hx] at hxy hxd ⊢; rw [hy] at hxy hyd ⊢)
      · exact absurd rfl hxy
      · exact ha_all b hab_ne.symm
      · exact ha_all c hca
      · exact absurd rfl hyd
      · exact (ha_all b hab_ne.symm).symm
      · exact absurd rfl hxy
      · exact hb_all c hcb
      · exact absurd rfl hyd
      · exact (ha_all c hca).symm
      · exact (hb_all c hcb).symm
      · exact absurd rfl hxy
      · exact absurd rfl hyd
      · exact absurd rfl hxd
      · exact absurd rfl hxd
      · exact absurd rfl hxd
      · exact absurd rfl hxy
    · intro x y ⟨hxy, hxc, hyc⟩
      rcases hall4 x with hx | hx | hx | hx <;> rcases hall4 y with hy | hy | hy | hy <;>
        (rw [hx] at hxy hxc ⊢; rw [hy] at hxy hyc ⊢)
      · exact absurd rfl hxy
      · exact ha_all b hab_ne.symm
      · exact absurd rfl hyc
      · exact ha_all d hda
      · exact (ha_all b hab_ne.symm).symm
      · exact absurd rfl hxy
      · exact absurd rfl hyc
      · exact hb_all d hdb
      · exact absurd rfl hxc
      · exact absurd rfl hxc
      · exact absurd rfl hxy
      · exact absurd rfl hxc
      · exact (ha_all d hda).symm
      · exact (hb_all d hdb).symm
      · exact absurd rfl hyc
      · exact absurd rfl hxy
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset]
      rcases hall4 v with hv | hv | hv | hv <;> rw [hv]
      · have heq : H₁.neighborFinset a = {b, c} := by
          ext w; simp only [H₁, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hcb.symm]; exact even_two
      · have heq : H₁.neighborFinset b = {a, c} := by
          ext w; simp only [H₁, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hca.symm]; exact even_two
      · have heq : H₁.neighborFinset c = {a, b} := by
          ext w; simp only [H₁, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hab_ne]; exact even_two
      · have heq : H₁.neighborFinset d = ∅ := by
          ext w; simp [H₁, mem_neighborFinset]
        rw [heq, Finset.card_empty]; exact Even.zero
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset]
      rcases hall4 v with hv | hv | hv | hv <;> rw [hv]
      · have heq : H₂.neighborFinset a = {b, d} := by
          ext w; simp only [H₂, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hdb.symm]; exact even_two
      · have heq : H₂.neighborFinset b = {a, d} := by
          ext w; simp only [H₂, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hda.symm]; exact even_two
      · have heq : H₂.neighborFinset c = ∅ := by
          ext w; simp [H₂, mem_neighborFinset]
        rw [heq, Finset.card_empty]; exact Even.zero
      · have heq : H₂.neighborFinset d = {a, b} := by
          ext w; simp only [H₂, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases hall4 w with hw | hw | hw | hw <;> (rw [hw]; simp [hab_ne, hca, hda, hcb, hdb, hcd_ne, Ne.symm])
        rw [heq, Finset.card_pair hab_ne]; exact even_two
    · intro x y hxy
      rcases hall4 x with hx | hx | hx | hx <;> rcases hall4 y with hy | hy | hy | hy <;>
        (rw [hx] at hxy ⊢; rw [hy] at hxy ⊢)
      · exact absurd hxy (G.loopless.irrefl _)
      · exact Or.inl ⟨hab_ne, hda.symm, hdb.symm⟩
      · exact Or.inl ⟨hca.symm, hda.symm, hcd_ne⟩
      · exact Or.inr ⟨hda.symm, hca.symm, hcd_ne.symm⟩
      · exact Or.inl ⟨hab_ne.symm, hdb.symm, hda.symm⟩
      · exact absurd hxy (G.loopless.irrefl _)
      · exact Or.inl ⟨hcb.symm, hdb.symm, hcd_ne⟩
      · exact Or.inr ⟨hdb.symm, hcb.symm, hcd_ne.symm⟩
      · exact Or.inl ⟨hca, hcd_ne, hda.symm⟩
      · exact Or.inl ⟨hcb, hcd_ne, hdb.symm⟩
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnot_cd
      · exact Or.inr ⟨hda, hcd_ne.symm, hca.symm⟩
      · exact Or.inr ⟨hdb, hcd_ne.symm, hcb.symm⟩
      · exact absurd hxy.symm hnot_cd
      · exact absurd hxy (G.loopless.irrefl _)
  · -- All four vertices have degree `3`: `G = K_4`, covered by two `4`-cycles.
    have hOdd_univ : OddV = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ OddV) (by rw [Finset.card_univ, h4, h4odd])
    have hall_adj : ∀ x y : V, x ≠ y → G.Adj x y := by
      intro x y hxy
      have hx3 : G.degree x = 3 := hOdd_deg3 x (hOdd_univ ▸ Finset.mem_univ x)
      have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G x w).mp hw)).symm, Finset.mem_univ w⟩
      have hcard_er : (Finset.univ.erase x).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, h4]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hx3, hcard_er])
      rw [← mem_neighborFinset, heq]
      exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
    -- `H₁`: cycle `0-1-2-3-0` (missing `{0,2}` and `{1,3}`), `H₂`: cycle `0-2-1-3-0` (missing `{0,1}` and `{2,3}`).
    let H₁ : SimpleGraph V :=
      { Adj := fun x y => (e x + 1 = e y) ∨ (e y + 1 = e x)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => by
          rcases h with h | h <;> (have := e x; fin_cases this <;> simp_all)⟩ }
    let H₂ : SimpleGraph V :=
      { Adj := fun x y => x ≠ y ∧ ¬ (s(e x, e y) = s((0 : Fin 4), 1) ∨ s(e x, e y) = s((2 : Fin 4), 3))
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa [Sym2.eq_swap] using h⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    refine ⟨H₁, H₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      apply hall_adj
      rintro rfl
      exact H₁.loopless.irrefl x hxy
    · intro x y hxy
      exact hall_adj x y hxy.1
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset]
      have heq : H₁.neighborFinset v = {e.symm (e v + 1), e.symm (e v + 3)} := by
        ext w
        simp only [H₁, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact (e.symm_apply_eq.mpr h).symm
          · right
            have h3 : e w = e v + 3 := by
              generalize h1 : e v = a at h ⊢
              generalize h2 : e w = b at h ⊢
              fin_cases a <;> fin_cases b <;> simp_all
            exact (e.symm_apply_eq.mpr h3.symm).symm
        · rintro (rfl | rfl)
          · left; simp
          · right
            simp only [Equiv.apply_symm_apply]
            generalize h1 : e v = a
            fin_cases a <;> decide
      have hne : e.symm (e v + 1) ≠ e.symm (e v + 3) := by
        intro h
        have h' := e.symm.injective h
        generalize h1 : e v = a at h'
        fin_cases a <;> simp_all
      rw [heq, Finset.card_pair hne]; exact even_two
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset]
      have heq_card : (H₂.neighborFinset v).card = 2 := by
        have himg : ((H₂.neighborFinset v).image e).card = 2 := by
          have hset : (H₂.neighborFinset v).image e =
              Finset.univ.filter (fun j : Fin 4 =>
                j ≠ e v ∧ ¬ (s(e v, j) = s((0 : Fin 4), 1) ∨ s(e v, j) = s((2 : Fin 4), 3))) := by
            ext j
            simp only [H₂, Finset.mem_image, mem_neighborFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, ⟨hwv, hnot⟩, rfl⟩
              exact ⟨fun h => hwv (e.injective h.symm), hnot⟩
            · rintro ⟨hj, hnot⟩
              refine ⟨e.symm j, ⟨fun h => hj (by simpa using congrArg e h.symm), by simpa using hnot⟩, by simp⟩
          rw [hset]
          generalize h1 : e v = a
          fin_cases a <;> decide
        rwa [Finset.card_image_of_injective _ e.injective] at himg
      rw [heq_card]; exact even_two
    · intro x y hxy
      have hne : x ≠ y := G.ne_of_adj hxy
      have hne_e : e x ≠ e y := fun h => hne (e.injective h)
      by_cases h2' : H₂.Adj x y
      · exact Or.inr h2'
      · left
        change e x + 1 = e y ∨ e y + 1 = e x
        dsimp [H₂] at h2'
        push Not at h2'
        have hor := h2' hne
        generalize ha : e x = a at hne_e hor ⊢
        generalize hb : e y = b at hne_e hor ⊢
        fin_cases a <;> fin_cases b <;> simp_all

/-! ### Part 3: Reduced hypotheses and main theorem -/

/-- `H1`: Bridgeless non-`4`-edge-connected graphs on `5 ≤ |V|` vertices not covered by two
even-degree subgraphs, having no degree-`1` vertex, and containing at least one vertex of degree
`0` or `2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (¬ ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)) →
    (∃ v : V, (G.neighborSet v).ncard ≤ 2) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

/-- `H2`: Bridgeless non-`4`-edge-connected graphs on `5 ≤ |V|` vertices of minimum degree at
least `3` not covered by two even-degree subgraphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    5 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
    (¬ ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main :
    H1 → H2 → OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hcard4 hb h4ec
  by_cases hcov : ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
  · obtain ⟨H₁, H₂, h1le, h2le, he1, he2, hcover⟩ := hcov
    exact exists_five_flow_of_two_even_cover G H₁ H₂ h1le h2le he1 he2 hcover
  · have h5 : 5 ≤ Fintype.card V := by
      by_contra hlt
      have heq4 : Fintype.card V = 4 := by omega
      exact hcov (exists_two_even_cover_of_card_four G heq4 hb)
    have hne1 : ∀ v : V, (G.neighborSet v).ncard ≠ 1 := ne_one_deg_of_bridgeless G hb
    by_cases hlow : ∃ v : V, (G.neighborSet v).ncard ≤ 2
    · exact h1 V G h5 hb h4ec hne1 hcov hlow
    · push Not at hlow
      exact h2 V G h5 hb h4ec hlow hcov

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1
