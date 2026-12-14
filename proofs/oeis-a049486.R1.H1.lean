import OMAReductions.R_oeis_a049486_R1

-- Step oeis-a049486.R1.H1: hypothesis H1 of reduction oeis-a049486.R1
-- Credit: @byenow
-- H1 := ∀ n : ℕ, 2 < n → answer n ∈ lengths n

namespace OMA_oeis_a049486_R1_H1

open SimpleGraph OMA.S_oeis_a049486

section EulerianTrail

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_filter_not_mem_edges_add_countP {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) (x : V) :
    ((G.incidenceFinset x).filter (fun e => e ∉ p.edges)).card +
      p.edges.countP (fun e => decide (x ∈ e)) = G.degree x := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := G.incidenceFinset x) (p := fun e => e ∉ p.edges)
  rw [SimpleGraph.card_incidenceFinset_eq_degree] at hpart
  have hcount : ((G.incidenceFinset x).filter (fun e => ¬ e ∉ p.edges)).card =
      p.edges.countP (fun e => decide (x ∈ e)) := by
    have hset : (G.incidenceFinset x).filter (fun e => ¬ e ∉ p.edges) =
        hp.edgesFinset.filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
        Set.mem_ofPred_eq, not_not]
      constructor
      · rintro ⟨⟨_, hx⟩, he⟩
        exact ⟨he, hx⟩
      · rintro ⟨he, hx⟩
        exact ⟨⟨p.edges_subset_edgeSet he, hx⟩, he⟩
    rw [hset]
    change Multiset.card (Multiset.filter (fun e => x ∈ e) (p.edges : Multiset (Sym2 V))) = _
    rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]
  linarith

private lemma degree_deleteEdges_walk_add_countP {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) (x : V)
    [DecidableRel (G.deleteEdges p.edgeSet).Adj] :
    (G.deleteEdges p.edgeSet).degree x + p.edges.countP (fun e => decide (x ∈ e)) =
      G.degree x := by
  have hinc : (G.deleteEdges p.edgeSet).incidenceFinset x =
      (G.incidenceFinset x).filter (fun e => e ∉ p.edges) := by
    ext e
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      Finset.mem_filter, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
      SimpleGraph.Walk.mem_edgeSet]
    tauto
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, hinc]
  exact card_filter_not_mem_edges_add_countP hp x

omit [Fintype V] [DecidableEq V] in
private lemma edgesFinset_card_eq_length {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) : hp.edgesFinset.card = p.length := by
  change p.edges.length = p.length
  exact Walk.length_edges p

omit [DecidableEq V] in
private lemma trail_length_le_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  have hsub : hp.edgesFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact p.edges_subset_edgeSet he
  have hcard : hp.edgesFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  rwa [edgesFinset_card_eq_length hp] at hcard

private lemma exists_nonempty_closed_trail_of_even {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ x : V, Even (H.degree x)) {w : V} (hw : 0 < H.degree w) :
    ∃ c : H.Walk w w, c.IsTrail ∧ 0 < c.length := by
  let P : ℕ → Prop := fun k => ∃ z : V, ∃ c : H.Walk w z, c.IsTrail ∧ c.length = k
  classical
  have h1 : P 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hw
    obtain ⟨z, hz⟩ := hw
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine ⟨z, Walk.cons hz Walk.nil, ?_, rfl⟩
    simp [Walk.isTrail_def]
  have h1le : 1 ≤ H.edgeFinset.card := by
    obtain ⟨z, c, hc, hlen⟩ := h1
    rw [← hlen]
    exact trail_length_le_card_edgeFinset hc
  let m := Nat.findGreatest P H.edgeFinset.card
  have hm1 : 1 ≤ m := Nat.le_findGreatest h1le h1
  have hmP : P m := Nat.findGreatest_spec h1le h1
  obtain ⟨z, c, hc, hclen⟩ := hmP
  by_cases hzw : z = w
  · subst hzw
    exact ⟨c, hc, by omega⟩
  · exfalso
    have hcount_odd : ¬ Even (c.edges.countP (fun e => decide (z ∈ e))) := by
      rw [hc.even_countP_edges_iff z]
      intro h
      exact (h (Ne.symm hzw)).2 rfl
    have hsum := card_filter_not_mem_edges_add_countP hc z
    have hrem_pos : 0 < ((H.incidenceFinset z).filter (fun e => e ∉ c.edges)).card := by
      by_contra hzero
      have hzero' : ((H.incidenceFinset z).filter (fun e => e ∉ c.edges)).card = 0 := by omega
      rw [hzero', zero_add] at hsum
      rw [hsum] at hcount_odd
      exact hcount_odd (heven z)
    rw [Finset.card_pos] at hrem_pos
    obtain ⟨e, he⟩ := hrem_pos
    rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨⟨heE, hzmem⟩, henot⟩ := he
    obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.mp hzmem
    have hadj : H.Adj z z' := H.mem_edgeSet.mp heE
    let c' : H.Walk w z' := c.concat hadj
    have hc' : c'.IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_concat, List.concat_eq_append, List.nodup_append]
      refine ⟨hc.edges_nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro hab
      exact henot (hab ▸ ha)
    have hlen' : c'.length = m + 1 := by
      rw [Walk.length_concat, hclen]
    have hle : m + 1 ≤ m := Nat.le_findGreatest
      (by rw [← hlen']; exact trail_length_le_card_edgeFinset hc')
      ⟨z', c', hc', hlen'⟩
    omega

private lemma exists_support_mem_pos_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {a u v : V} (q : G.Walk a u) (p : G.Walk u v) [DecidableRel (G.deleteEdges p.edgeSet).Adj]
    (ha : 0 < (G.deleteEdges p.edgeSet).degree a) :
    ∃ w ∈ p.support, 0 < (G.deleteEdges p.edgeSet).degree w := by
  classical
  induction q with
  | nil =>
    exact ⟨_, Walk.start_mem_support p, ha⟩
  | @cons a b u' hab q' ih =>
    by_cases hap : a ∈ p.support
    · exact ⟨a, hap, ha⟩
    · have hnot : s(a, b) ∉ p.edgeSet := by
        intro hmem
        exact hap (Walk.fst_mem_support_of_mem_edges p hmem)
      have hadjH : (G.deleteEdges p.edgeSet).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hab, hnot⟩
      have hbpos : 0 < (G.deleteEdges p.edgeSet).degree b := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨a, by rw [SimpleGraph.mem_neighborFinset]; exact hadjH.symm⟩
      exact ih p hbpos

private lemma exists_eulerian_trail {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v)
    (hdeg : ∀ x : V, Even (G.degree x) ↔ x ≠ u ∧ x ≠ v)
    (hconn : ∀ x y : V, 0 < G.degree x → 0 < G.degree y → G.Reachable x y) :
    ∃ p : G.Walk u v, p.IsEulerian := by
  classical
  have hdu : 0 < G.degree u := by
    by_contra h
    have h0 : G.degree u = 0 := by omega
    have hev : Even (G.degree u) := by rw [h0]; exact ⟨0, rfl⟩
    exact ((hdeg u).mp hev).1 rfl
  have hdv : 0 < G.degree v := by
    by_contra h
    have h0 : G.degree v = 0 := by omega
    have hev : Even (G.degree v) := by rw [h0]; exact ⟨0, rfl⟩
    exact ((hdeg v).mp hev).2 rfl
  have hreach : G.Reachable u v := hconn u v hdu hdv
  let P : ℕ → Prop := fun k => ∃ p : G.Walk u v, p.IsTrail ∧ p.length = k
  have hex : ∃ k ≤ G.edgeFinset.card, P k := by
    obtain ⟨q⟩ := hreach
    refine ⟨q.toPath.1.length, trail_length_le_card_edgeFinset q.toPath.2.isTrail,
      q.toPath.1, q.toPath.2.isTrail, rfl⟩
  obtain ⟨k0, hk0le, hk0P⟩ := hex
  let m := Nat.findGreatest P G.edgeFinset.card
  have hmP : P m := Nat.findGreatest_spec hk0le hk0P
  obtain ⟨p, hp, hplen⟩ := hmP
  refine ⟨p, ?_⟩
  rw [Walk.isEulerian_iff]
  refine ⟨hp, ?_⟩
  intro e heG
  by_contra hnot
  let H := G.deleteEdges p.edgeSet
  have hHeven : ∀ x : V, Even (H.degree x) := by
    intro x
    have hsum : H.degree x + p.edges.countP (fun e => decide (x ∈ e)) = G.degree x :=
      degree_deleteEdges_walk_add_countP hp x
    have hcp : Even (p.edges.countP (fun e => decide (x ∈ e))) ↔ x ≠ u ∧ x ≠ v := by
      simpa [huv] using hp.even_countP_edges_iff x
    have hgx := hdeg x
    by_cases hx : x ≠ u ∧ x ≠ v
    · have h1 : Even (G.degree x) := hgx.mpr hx
      have h2 : Even (p.edges.countP (fun e => decide (x ∈ e))) := hcp.mpr hx
      rcases h1 with ⟨r1, hr1⟩
      rcases h2 with ⟨r2, hr2⟩
      exact ⟨r1 - r2, by omega⟩
    · have h1 : ¬ Even (G.degree x) := fun h => hx (hgx.mp h)
      have h2 : ¬ Even (p.edges.countP (fun e => decide (x ∈ e))) := fun h => hx (hcp.mp h)
      rw [Nat.not_even_iff_odd] at h1 h2
      rcases h1 with ⟨r1, hr1⟩
      rcases h2 with ⟨r2, hr2⟩
      exact ⟨r1 - r2, by omega⟩
  obtain ⟨a, b⟩ := e
  have habG : G.Adj a b := G.mem_edgeSet.mp heG
  have habH : H.Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨habG, hnot⟩
  have haH : 0 < H.degree a := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨b, by rw [SimpleGraph.mem_neighborFinset]; exact habH⟩
  have haG : 0 < G.degree a := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨b, by rw [SimpleGraph.mem_neighborFinset]; exact habG⟩
  obtain ⟨q⟩ := hconn a u haG hdu
  obtain ⟨w, hwmem, hwH⟩ := exists_support_mem_pos_degree q p haH
  obtain ⟨c, hc, hclen⟩ := exists_nonempty_closed_trail_of_even hHeven hwH
  let cG : G.Walk w w := c.mapLe (SimpleGraph.deleteEdges_le p.edgeSet)
  let p1 : G.Walk u w := p.takeUntil w hwmem
  let p2 : G.Walk w v := p.dropUntil w hwmem
  have hp12 : p1.append p2 = p := Walk.take_spec p hwmem
  let p' : G.Walk u v := p1.append (cG.append p2)
  have hcG_edges : cG.edges = c.edges := by
    simp [cG]
  have hcG_len : cG.length = c.length := by
    simp [cG]
  have hp'_edges : p'.edges = p1.edges ++ (c.edges ++ p2.edges) := by
    simp [p', Walk.edges_append, hcG_edges]
  have hp_edges : p.edges = p1.edges ++ p2.edges := by
    rw [← hp12, Walk.edges_append]
  have hdisj : ∀ e ∈ c.edges, e ∉ p.edges := by
    intro e' he'
    have he'H : e' ∈ H.edgeSet := c.edges_subset_edgeSet he'
    rw [SimpleGraph.edgeSet_deleteEdges] at he'H
    exact he'H.2
  have hp'_trail : p'.IsTrail := by
    rw [Walk.isTrail_def, hp'_edges]
    have hnodup_p : (p1.edges ++ p2.edges).Nodup := by
      rw [← hp_edges]
      exact hp.edges_nodup
    rw [List.nodup_append] at hnodup_p
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hnodup_p.1, ⟨hc.edges_nodup, hnodup_p.2.1, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      exact hdisj x hx (by rw [hp_edges]; exact List.mem_append_right _ hy)
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_append.mp hy with hyc | hyp2
      · exact hdisj x hyc (by rw [hp_edges]; exact List.mem_append_left _ hx)
      · exact hnodup_p.2.2 x hx x hyp2 rfl
  have hp'_len : p'.length = m + c.length := by
    have hlen12 : p1.length + p2.length = p.length := by
      rw [← Walk.length_append, hp12]
    simp only [p', Walk.length_append, hcG_len]
    omega
  have hle : m + c.length ≤ m := Nat.le_findGreatest
    (by rw [← hp'_len]; exact trail_length_le_card_edgeFinset hp'_trail)
    ⟨p', hp'_trail, hp'_len⟩
  omega

end EulerianTrail

section GridSubgraph

private def RemovedEven (n : ℕ) (p q : Point n) : Prop :=
  (p.2 = q.2 ∧ (p.2.val = 0 ∨ p.2.val = n - 1) ∧
    min p.1.val q.1.val % 2 = 1 ∧ min p.1.val q.1.val + 1 < n - 1) ∨
  (p.1 = q.1 ∧ p.1.val = 0 ∧
    min p.2.val q.2.val % 2 = 1 ∧ min p.2.val q.2.val + 1 < n - 1) ∨
  (p.1 = q.1 ∧ p.1.val = n - 1 ∧
    min p.2.val q.2.val % 2 = 1 ∧ min p.2.val q.2.val + 1 < n - 3)

private def RemovedOdd (n : ℕ) (p q : Point n) : Prop :=
  (p.2 = q.2 ∧ p.2.val = 0 ∧
    min p.1.val q.1.val % 2 = 0 ∧ min p.1.val q.1.val + 1 < n - 1) ∨
  (p.2 = q.2 ∧ p.2.val = n - 1 ∧
    min p.1.val q.1.val % 2 = 1 ∧ min p.1.val q.1.val + 1 < n - 2) ∨
  (p.1 = q.1 ∧ p.1.val = 0 ∧
    min p.2.val q.2.val % 2 = 0 ∧ min p.2.val q.2.val + 1 < n - 1) ∨
  (p.1 = q.1 ∧ p.1.val = n - 1 ∧
    min p.2.val q.2.val % 2 = 1 ∧ min p.2.val q.2.val + 1 < n - 2)

private def Removed (n : ℕ) (p q : Point n) : Prop :=
  if Even n then RemovedEven n p q else RemovedOdd n p q

private lemma adjacent_symm {n : ℕ} {p q : Point n} (h : Adjacent p q) : Adjacent q p := by
  unfold Adjacent at *
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma adjacent_irrefl {n : ℕ} (p : Point n) : ¬ Adjacent p p := by
  unfold Adjacent
  omega

private lemma removedEven_symm {n : ℕ} {p q : Point n} (h : RemovedEven n p q) :
    RemovedEven n q p := by
  unfold RemovedEven at *
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4
  · right; left
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4
  · right; right
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4

private lemma removedOdd_symm {n : ℕ} {p q : Point n} (h : RemovedOdd n p q) :
    RemovedOdd n q p := by
  unfold RemovedOdd at *
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4
  · right; left
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4
  · right; right; left
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4
  · right; right; right
    refine ⟨h1.symm, ?_, ?_, ?_⟩
    · rw [← h1]; exact h2
    · rw [min_comm]; exact h3
    · rw [min_comm]; exact h4

private lemma removed_symm {n : ℕ} {p q : Point n} (h : Removed n p q) : Removed n q p := by
  unfold Removed at *
  split_ifs at h ⊢
  · exact removedEven_symm h
  · exact removedOdd_symm h

private def gridSub (n : ℕ) : SimpleGraph (Point n) where
  Adj p q := Adjacent p q ∧ ¬ Removed n p q
  symm := ⟨fun _ _ h => ⟨adjacent_symm h.1, fun hr => h.2 (removed_symm hr)⟩⟩
  loopless := ⟨fun p h => adjacent_irrefl p h.1⟩

private instance (n : ℕ) : DecidableRel (gridSub n).Adj := by
  unfold gridSub Adjacent Removed RemovedEven RemovedOdd
  infer_instance

private lemma gridSub_degree_formula (n : ℕ) (p : Point n) :
    (gridSub n).degree p =
      ((if h : 0 < p.1.val then if (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) then 1 else 0 else 0) +
       (if h : p.1.val + 1 < n then if (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) then 1 else 0 else 0)) +
      ((if h : 0 < p.2.val then if (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) then 1 else 0 else 0) +
       (if h : p.2.val + 1 < n then if (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) then 1 else 0 else 0)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let sL : Finset (Point n) := if h : 0 < p.1.val then
    if (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) then {(⟨p.1.val - 1, by omega⟩, p.2)} else ∅ else ∅
  let sR : Finset (Point n) := if h : p.1.val + 1 < n then
    if (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) then {(⟨p.1.val + 1, h⟩, p.2)} else ∅ else ∅
  let sD : Finset (Point n) := if h : 0 < p.2.val then
    if (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) then {(p.1, ⟨p.2.val - 1, by omega⟩)} else ∅ else ∅
  let sU : Finset (Point n) := if h : p.2.val + 1 < n then
    if (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) then {(p.1, ⟨p.2.val + 1, h⟩)} else ∅ else ∅
  have hunion : (gridSub n).neighborFinset p = (sL ∪ sR) ∪ (sD ∪ sU) := by
    ext q
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, sL, sR, sD, sU]
    constructor
    · intro hq
      have hadj := hq.1
      unfold Adjacent at hadj
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · right; right
        have hy : p.2.val + 1 < n := by omega
        have hqeq : q = (p.1, ⟨p.2.val + 1, hy⟩) := by
          apply Prod.ext
          · exact h1.symm
          · exact Fin.ext h2.symm
        rw [hqeq] at hq ⊢
        simp [hy, hq]
      · right; left
        have hy : 0 < p.2.val := by omega
        have hqeq : q = (p.1, ⟨p.2.val - 1, by omega⟩) := by
          apply Prod.ext
          · exact h1.symm
          · exact Fin.ext (by dsimp; omega)
        rw [hqeq] at hq ⊢
        simp [hy, hq]
      · left; right
        have hx : p.1.val + 1 < n := by omega
        have hqeq : q = (⟨p.1.val + 1, hx⟩, p.2) := by
          apply Prod.ext
          · exact Fin.ext h2.symm
          · exact h1.symm
        rw [hqeq] at hq ⊢
        simp [hx, hq]
      · left; left
        have hx : 0 < p.1.val := by omega
        have hqeq : q = (⟨p.1.val - 1, by omega⟩, p.2) := by
          apply Prod.ext
          · exact Fin.ext (by dsimp; omega)
          · exact h1.symm
        rw [hqeq] at hq ⊢
        simp [hx, hq]
    · intro hmem
      rcases hmem with (h | h) | (h | h)
      · split_ifs at h with h1 h2
        · rw [Finset.mem_singleton] at h; rwa [h]
        · simp at h
        · simp at h
      · split_ifs at h with h1 h2
        · rw [Finset.mem_singleton] at h; rwa [h]
        · simp at h
        · simp at h
      · split_ifs at h with h1 h2
        · rw [Finset.mem_singleton] at h; rwa [h]
        · simp at h
        · simp at h
      · split_ifs at h with h1 h2
        · rw [Finset.mem_singleton] at h; rwa [h]
        · simp at h
        · simp at h
  have hdLR : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    dsimp [sL, sR] at h1 h2
    split_ifs at h1 <;> split_ifs at h2 <;> simp_all [Prod.ext_iff, Fin.ext_iff]
  have hdDU : Disjoint sD sU := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    dsimp [sD, sU] at h1 h2
    split_ifs at h1 <;> split_ifs at h2 <;> simp_all [Prod.ext_iff, Fin.ext_iff]
  have hdLRDU : Disjoint (sL ∪ sR) (sD ∪ sU) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_union] at h1 h2
    dsimp [sL, sR, sD, sU] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      split_ifs at h1 <;> split_ifs at h2 <;> simp_all [Prod.ext_iff, Fin.ext_iff]
  rw [hunion, Finset.card_union_of_disjoint hdLRDU, Finset.card_union_of_disjoint hdLR,
    Finset.card_union_of_disjoint hdDU]
  have hcL : sL.card = if h : 0 < p.1.val then
      if (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) then 1 else 0 else 0 := by
    dsimp [sL]; split_ifs <;> simp
  have hcR : sR.card = if h : p.1.val + 1 < n then
      if (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) then 1 else 0 else 0 := by
    dsimp [sR]; split_ifs <;> simp
  have hcD : sD.card = if h : 0 < p.2.val then
      if (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) then 1 else 0 else 0 := by
    dsimp [sD]; split_ifs <;> simp
  have hcU : sU.card = if h : p.2.val + 1 < n then
      if (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) then 1 else 0 else 0 := by
    dsimp [sU]; split_ifs <;> simp
  rw [hcL, hcR, hcD, hcU]

private abbrev isInterior (n : ℕ) (p : Point n) : Prop :=
  0 < p.1.val ∧ p.1.val + 1 < n ∧ 0 < p.2.val ∧ p.2.val + 1 < n

private lemma adj_left_even {n : ℕ} (heven : Even n) (p : Point n) (h : 0 < p.1.val) :
    (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) ↔
      ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 1) := by
  have hadj : Adjacent p (⟨p.1.val - 1, by omega⟩, p.2) := Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
  simp only [gridSub, hadj, true_and, Removed, if_pos heven, RemovedEven, Fin.ext_iff]
  have hmin : min p.1.val (p.1.val - 1) = p.1.val - 1 := min_eq_right (by omega)
  have hne : p.1.val ≠ p.1.val - 1 := by omega
  simp only [hmin, hne, false_and, or_false]
  constructor <;> intro h1 h2 <;> apply h1 <;> refine ⟨h2.1, h2.2.1, by omega⟩

private lemma adj_right_even {n : ℕ} (heven : Even n) (p : Point n) (h : p.1.val + 1 < n) :
    (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) ↔
      ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 1) := by
  have hadj : Adjacent p (⟨p.1.val + 1, h⟩, p.2) := Or.inr ⟨rfl, Or.inl rfl⟩
  simp only [gridSub, hadj, true_and, Removed, if_pos heven, RemovedEven, Fin.ext_iff]
  have hmin : min p.1.val (p.1.val + 1) = p.1.val := min_eq_left (by omega)
  have hne : p.1.val ≠ p.1.val + 1 := by omega
  simp only [hmin, hne, false_and, or_false]

private lemma adj_down_even {n : ℕ} (heven : Even n) (p : Point n) (h : 0 < p.2.val) :
    (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) ↔
      ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 3)) := by
  have hadj : Adjacent p (p.1, ⟨p.2.val - 1, by omega⟩) := Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
  simp only [gridSub, hadj, true_and, Removed, if_pos heven, RemovedEven, Fin.ext_iff]
  have hmin : min p.2.val (p.2.val - 1) = p.2.val - 1 := min_eq_right (by omega)
  have hne : p.2.val ≠ p.2.val - 1 := by omega
  simp only [hmin, hne, false_and, false_or]
  constructor <;> intro h1 h2 <;> apply h1 <;>
    (rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
     · exact Or.inl ⟨a, b, by omega⟩
     · exact Or.inr ⟨a, b, by omega⟩)

private lemma adj_up_even {n : ℕ} (heven : Even n) (p : Point n) (h : p.2.val + 1 < n) :
    (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) ↔
      ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 3)) := by
  have hadj : Adjacent p (p.1, ⟨p.2.val + 1, h⟩) := Or.inl ⟨rfl, Or.inl rfl⟩
  simp only [gridSub, hadj, true_and, Removed, if_pos heven, RemovedEven, Fin.ext_iff]
  have hmin : min p.2.val (p.2.val + 1) = p.2.val := min_eq_left (by omega)
  have hne : p.2.val ≠ p.2.val + 1 := by omega
  simp only [hmin, hne, false_and, false_or]

private lemma adj_left_odd {n : ℕ} (hodd : ¬ Even n) (p : Point n) (h : 0 < p.1.val) :
    (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) ↔
      ¬ ((p.2.val = 0 ∧ (p.1.val - 1) % 2 = 0 ∧ p.1.val < n - 1) ∨
         (p.2.val = n - 1 ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 2)) := by
  have hadj : Adjacent p (⟨p.1.val - 1, by omega⟩, p.2) := Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
  simp only [gridSub, hadj, true_and, Removed, if_neg hodd, RemovedOdd, Fin.ext_iff]
  have hmin : min p.1.val (p.1.val - 1) = p.1.val - 1 := min_eq_right (by omega)
  have hne : p.1.val ≠ p.1.val - 1 := by omega
  simp only [hmin, hne, false_and, or_false]
  constructor <;> intro h1 h2 <;> apply h1 <;>
    (rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
     · exact Or.inl ⟨a, b, by omega⟩
     · exact Or.inr ⟨a, b, by omega⟩)

private lemma adj_right_odd {n : ℕ} (hodd : ¬ Even n) (p : Point n) (h : p.1.val + 1 < n) :
    (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) ↔
      ¬ ((p.2.val = 0 ∧ p.1.val % 2 = 0 ∧ p.1.val + 1 < n - 1) ∨
         (p.2.val = n - 1 ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 2)) := by
  have hadj : Adjacent p (⟨p.1.val + 1, h⟩, p.2) := Or.inr ⟨rfl, Or.inl rfl⟩
  simp only [gridSub, hadj, true_and, Removed, if_neg hodd, RemovedOdd, Fin.ext_iff]
  have hmin : min p.1.val (p.1.val + 1) = p.1.val := min_eq_left (by omega)
  have hne : p.1.val ≠ p.1.val + 1 := by omega
  simp only [hmin, hne, false_and, or_false]

private lemma adj_down_odd {n : ℕ} (hodd : ¬ Even n) (p : Point n) (h : 0 < p.2.val) :
    (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) ↔
      ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 0 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 2)) := by
  have hadj : Adjacent p (p.1, ⟨p.2.val - 1, by omega⟩) := Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
  simp only [gridSub, hadj, true_and, Removed, if_neg hodd, RemovedOdd, Fin.ext_iff]
  have hmin : min p.2.val (p.2.val - 1) = p.2.val - 1 := min_eq_right (by omega)
  have hne : p.2.val ≠ p.2.val - 1 := by omega
  simp only [hmin, hne, false_and, false_or]
  constructor <;> intro h1 h2 <;> apply h1 <;>
    (rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
     · exact Or.inl ⟨a, b, by omega⟩
     · exact Or.inr ⟨a, b, by omega⟩)

private lemma adj_up_odd {n : ℕ} (hodd : ¬ Even n) (p : Point n) (h : p.2.val + 1 < n) :
    (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) ↔
      ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 0 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 2)) := by
  have hadj : Adjacent p (p.1, ⟨p.2.val + 1, h⟩) := Or.inl ⟨rfl, Or.inl rfl⟩
  simp only [gridSub, hadj, true_and, Removed, if_neg hodd, RemovedOdd, Fin.ext_iff]
  have hmin : min p.2.val (p.2.val + 1) = p.2.val := min_eq_left (by omega)
  have hne : p.2.val ≠ p.2.val + 1 := by omega
  simp only [hmin, hne, false_and, false_or]

private lemma gridSub_degree_even {n : ℕ} (hn : 2 < n) (heven : Even n) (p : Point n) :
    (gridSub n).degree p =
      2 + (if isInterior n p then 2 else 0) +
      (if p = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
          p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) := by
  have ⟨k, hk⟩ := heven
  rw [gridSub_degree_formula]
  have hL : (if h : 0 < p.1.val then if (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) then 1 else 0 else 0) =
      if 0 < p.1.val ∧ ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 1) then 1 else 0 := by
    by_cases h : 0 < p.1.val
    · simp [h, adj_left_even heven p h]
    · simp [h]
  have hR : (if h : p.1.val + 1 < n then if (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) then 1 else 0 else 0) =
      if p.1.val + 1 < n ∧ ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 1) then 1 else 0 := by
    by_cases h : p.1.val + 1 < n
    · simp [h, adj_right_even heven p h]
    · simp [h]
  have hD : (if h : 0 < p.2.val then if (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) then 1 else 0 else 0) =
      if 0 < p.2.val ∧ ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 3)) then 1 else 0 := by
    by_cases h : 0 < p.2.val
    · simp [h, adj_down_even heven p h]
    · simp [h]
  have hU : (if h : p.2.val + 1 < n then if (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) then 1 else 0 else 0) =
      if p.2.val + 1 < n ∧ ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 3)) then 1 else 0 := by
    by_cases h : p.2.val + 1 < n
    · simp [h, adj_up_even heven p h]
    · simp [h]
  rw [hL, hR, hD, hU]
  have hLR : (if 0 < p.1.val ∧ ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 1) then 1 else 0) +
      (if p.1.val + 1 < n ∧ ¬ ((p.2.val = 0 ∨ p.2.val = n - 1) ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 1) then 1 else 0) =
      1 + (if isInterior n p then 1 else 0) := by
    split_ifs <;> omega
  have hDU : (if 0 < p.2.val ∧ ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 3)) then 1 else 0) +
      (if p.2.val + 1 < n ∧ ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 3)) then 1 else 0) =
      1 + (if isInterior n p then 1 else 0) +
      (if p = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
          p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) := by
    split_ifs with h1 h2 h3 h4 <;> simp only [Prod.ext_iff, Fin.ext_iff] at * <;> omega
  rw [hLR, hDU]
  split_ifs <;> omega

private lemma gridSub_degree_odd {n : ℕ} (hn : 2 < n) (hodd : ¬ Even n) (p : Point n) :
    (gridSub n).degree p + (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0) =
      2 + (if isInterior n p then 2 else 0) +
      (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
          p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) := by
  have ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  rw [gridSub_degree_formula]
  have hL : (if h : 0 < p.1.val then if (gridSub n).Adj p (⟨p.1.val - 1, by omega⟩, p.2) then 1 else 0 else 0) =
      if 0 < p.1.val ∧ ¬ ((p.2.val = 0 ∧ (p.1.val - 1) % 2 = 0 ∧ p.1.val < n - 1) ∨
         (p.2.val = n - 1 ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 2)) then 1 else 0 := by
    by_cases h : 0 < p.1.val
    · simp [h, adj_left_odd hodd p h]
    · simp [h]
  have hR : (if h : p.1.val + 1 < n then if (gridSub n).Adj p (⟨p.1.val + 1, h⟩, p.2) then 1 else 0 else 0) =
      if p.1.val + 1 < n ∧ ¬ ((p.2.val = 0 ∧ p.1.val % 2 = 0 ∧ p.1.val + 1 < n - 1) ∨
         (p.2.val = n - 1 ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 2)) then 1 else 0 := by
    by_cases h : p.1.val + 1 < n
    · simp [h, adj_right_odd hodd p h]
    · simp [h]
  have hD : (if h : 0 < p.2.val then if (gridSub n).Adj p (p.1, ⟨p.2.val - 1, by omega⟩) then 1 else 0 else 0) =
      if 0 < p.2.val ∧ ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 0 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 2)) then 1 else 0 := by
    by_cases h : 0 < p.2.val
    · simp [h, adj_down_odd hodd p h]
    · simp [h]
  have hU : (if h : p.2.val + 1 < n then if (gridSub n).Adj p (p.1, ⟨p.2.val + 1, h⟩) then 1 else 0 else 0) =
      if p.2.val + 1 < n ∧ ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 0 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 2)) then 1 else 0 := by
    by_cases h : p.2.val + 1 < n
    · simp [h, adj_up_odd hodd p h]
    · simp [h]
  rw [hL, hR, hD, hU]
  have hLR : (if 0 < p.1.val ∧ ¬ ((p.2.val = 0 ∧ (p.1.val - 1) % 2 = 0 ∧ p.1.val < n - 1) ∨
         (p.2.val = n - 1 ∧ (p.1.val - 1) % 2 = 1 ∧ p.1.val < n - 2)) then 1 else 0) +
      (if p.1.val + 1 < n ∧ ¬ ((p.2.val = 0 ∧ p.1.val % 2 = 0 ∧ p.1.val + 1 < n - 1) ∨
         (p.2.val = n - 1 ∧ p.1.val % 2 = 1 ∧ p.1.val + 1 < n - 2)) then 1 else 0) +
      (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0) =
      1 + (if isInterior n p then 1 else 0) +
      (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 1 else 0) := by
    split_ifs <;> simp only [Prod.ext_iff, Fin.ext_iff] at * <;> omega
  have hDU : (if 0 < p.2.val ∧ ¬ ((p.1.val = 0 ∧ (p.2.val - 1) % 2 = 0 ∧ p.2.val < n - 1) ∨
         (p.1.val = n - 1 ∧ (p.2.val - 1) % 2 = 1 ∧ p.2.val < n - 2)) then 1 else 0) +
      (if p.2.val + 1 < n ∧ ¬ ((p.1.val = 0 ∧ p.2.val % 2 = 0 ∧ p.2.val + 1 < n - 1) ∨
         (p.1.val = n - 1 ∧ p.2.val % 2 = 1 ∧ p.2.val + 1 < n - 2)) then 1 else 0) +
      (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0) =
      1 + (if isInterior n p then 1 else 0) +
      (if p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) := by
    split_ifs <;> simp only [Prod.ext_iff, Fin.ext_iff] at * <;> omega
  have hdisj : ¬ (p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∧
      p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)) := by
    rintro ⟨h1, h2⟩
    have := h1.symm.trans h2
    simp [Prod.ext_iff, Fin.ext_iff] at this
    omega
  have h0 : (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0) =
      (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0) +
      (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0) := by
    split_ifs <;> rfl
  have hint2 : (if isInterior n p then 2 else 0) =
      (if isInterior n p then 1 else 0) + (if isInterior n p then 1 else 0) := by
    split_ifs <;> rfl
  have huv : (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
          p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) =
      (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 1 else 0) +
      (if p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) := by
    by_cases h1 : p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
    · have h2 : p ≠ (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) := fun h2 => hdisj ⟨h1, h2⟩
      simp only [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
      · simp only [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · have h12 : ¬ (p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
            p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)) := by tauto
        simp only [if_neg h12, if_neg h1, if_neg h2, add_zero]
  linarith

private lemma card_interior (n : ℕ) (hn : 2 < n) :
    (Finset.univ.filter (fun p : Point n => isInterior n p)).card = (n - 2) * (n - 2) := by
  have h1 : (Finset.univ.filter (fun p : Point n => isInterior n p)) =
      (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val + 1 < n)) ×ˢ
      (Finset.univ.filter (fun y : Fin n => 0 < y.val ∧ y.val + 1 < n)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, isInterior,
      and_assoc]
  rw [h1, Finset.card_product]
  have hside : (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val + 1 < n)).card = n - 2 := by
    have hcomp : Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val + 1 < n) =
        Finset.univ \ ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    rw [Finset.card_pair hne]
  rw [hside]

private lemma gridSub_card_edges {n : ℕ} (hn : 2 < n) :
    (gridSub n).edgeFinset.card = answer n := by
  have hshake := SimpleGraph.sum_degrees_eq_twice_card_edges (gridSub n)
  have hcardV : (Finset.univ : Finset (Point n)).card = n * n := by
    simp [Point, Fintype.card_prod, Fintype.card_fin]
  have hint := card_interior n hn
  have hsq2 : (n - 2) * (n - 2) + 4 * n = n ^ 2 + 4 := by
    zify [show 2 ≤ n by omega]; ring
  have hsq : n ^ 2 = n * n := sq n
  have hge : 8 * n ≤ 4 * n ^ 2 := by nlinarith
  by_cases heven : Even n
  · have hsum : ∑ p : Point n, (gridSub n).degree p =
        2 * (n * n) + 2 * ((n - 2) * (n - 2)) + 2 := by
      have hrewrite : ∑ p : Point n, (gridSub n).degree p =
          ∑ p : Point n, (2 + (if isInterior n p then 2 else 0) +
            (if p = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
                p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0)) := by
        refine Finset.sum_congr rfl fun p _ => gridSub_degree_even hn heven p
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ _p : Point n, 2 = 2 * (n * n) := by
        rw [Finset.sum_const, hcardV, smul_eq_mul, mul_comm]
      have hs2 : ∑ p : Point n, (if isInterior n p then 2 else 0) = 2 * ((n - 2) * (n - 2)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hint,
          smul_eq_mul, mul_comm]
      have hs3 : ∑ p : Point n,
          (if p = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
              p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) = 2 := by
        let u : Point n := (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩)
        let v : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
        have huv : u ≠ v := by
          intro h; simp [u, v, Prod.ext_iff, Fin.ext_iff] at h; omega
        rw [Finset.sum_boole]
        have hf : Finset.univ.filter (fun p : Point n => p = u ∨ p = v) = {u, v} := by
          ext p; simp
        rw [hf, Finset.card_pair huv]
        rfl
      rw [hs1, hs2, hs3]
    rw [hsum] at hshake
    unfold answer
    simp only [if_pos heven]
    omega
  · have hsum : ∑ p : Point n, (gridSub n).degree p + 2 =
        2 * (n * n) + 2 * ((n - 2) * (n - 2)) + 2 := by
      have hrewrite : ∑ p : Point n,
          ((gridSub n).degree p + (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0)) =
          ∑ p : Point n, (2 + (if isInterior n p then 2 else 0) +
            (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
                p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0)) := by
        refine Finset.sum_congr rfl fun p _ => gridSub_degree_odd hn heven p
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hrewrite
      have hs0 : ∑ p : Point n, (if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0) = 2 := by
        simp
      have hs1 : ∑ _p : Point n, 2 = 2 * (n * n) := by
        rw [Finset.sum_const, hcardV, smul_eq_mul, mul_comm]
      have hs2 : ∑ p : Point n, (if isInterior n p then 2 else 0) = 2 * ((n - 2) * (n - 2)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hint,
          smul_eq_mul, mul_comm]
      have hs3 : ∑ p : Point n,
          (if p = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
              p = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) then 1 else 0) = 2 := by
        let u : Point n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
        let v : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
        have huv : u ≠ v := by
          intro h; simp [u, v, Prod.ext_iff, Fin.ext_iff] at h; omega
        rw [Finset.sum_boole]
        have hf : Finset.univ.filter (fun p : Point n => p = u ∨ p = v) = {u, v} := by
          ext p; simp
        rw [hf, Finset.card_pair huv]
        rfl
      rw [hs0, hs1, hs2, hs3] at hrewrite
      exact hrewrite
    rw [hshake] at hsum
    unfold answer
    simp only [if_neg heven]
    omega

private lemma gridSub_adj_of_interior_step_x {n : ℕ} {x y : ℕ}
    (hx : x + 1 < n) (hy1 : 0 < y) (hy2 : y + 1 < n) :
    (gridSub n).Adj (⟨x, by omega⟩, ⟨y, by omega⟩) (⟨x + 1, hx⟩, ⟨y, by omega⟩) := by
  refine ⟨Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
  unfold Removed RemovedEven RemovedOdd
  split_ifs <;> simp <;> omega

private lemma gridSub_adj_of_interior_step_y {n : ℕ} {x y : ℕ}
    (hx1 : 0 < x) (hx2 : x + 1 < n) (hy : y + 1 < n) :
    (gridSub n).Adj (⟨x, by omega⟩, ⟨y, by omega⟩) (⟨x, by omega⟩, ⟨y + 1, hy⟩) := by
  refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
  unfold Removed RemovedEven RemovedOdd
  split_ifs <;> simp <;> omega

private lemma reachable_horiz_interior {n : ℕ} (hn : 2 < n) {y : ℕ}
    (hy1 : 0 < y) (hy2 : y + 1 < n) :
    ∀ x : ℕ, (hx1 : 0 < x) → (hx2 : x + 1 < n) →
      (gridSub n).Reachable (⟨1, by omega⟩, ⟨y, by omega⟩) (⟨x, by omega⟩, ⟨y, by omega⟩) := by
  intro x
  induction x with
  | zero => intro h; omega
  | succ m ih =>
    intro hx1 hx2
    by_cases hm : m = 0
    · subst hm; exact Reachable.refl _
    · have hprev := ih (by omega) (by omega)
      have hstep := gridSub_adj_of_interior_step_x (n := n) (x := m) (y := y)
        (by omega) hy1 hy2
      exact hprev.trans hstep.reachable

private lemma reachable_vert_interior {n : ℕ} (hn : 2 < n) {x : ℕ}
    (hx1 : 0 < x) (hx2 : x + 1 < n) :
    ∀ y : ℕ, (hy1 : 0 < y) → (hy2 : y + 1 < n) →
      (gridSub n).Reachable (⟨x, by omega⟩, ⟨1, by omega⟩) (⟨x, by omega⟩, ⟨y, by omega⟩) := by
  intro y
  induction y with
  | zero => intro h; omega
  | succ m ih =>
    intro hy1 hy2
    by_cases hm : m = 0
    · subst hm; exact Reachable.refl _
    · have hprev := ih (by omega) (by omega)
      have hstep := gridSub_adj_of_interior_step_y (n := n) (x := x) (y := m)
        hx1 hx2 (by omega)
      exact hprev.trans hstep.reachable

private lemma reachable_from_center {n : ℕ} (hn : 2 < n) (p : Point n)
    (hdeg : 0 < (gridSub n).degree p) :
    (gridSub n).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) p := by
  have hint : ∀ x y : ℕ, (hx1 : 0 < x) → (hx2 : x + 1 < n) → (hy1 : 0 < y) → (hy2 : y + 1 < n) →
      (gridSub n).Reachable (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨x, by omega⟩, ⟨y, by omega⟩) := by
    intro x y hx1 hx2 hy1 hy2
    exact (reachable_horiz_interior hn (y := 1) (by omega) (by omega) x hx1 hx2).trans
      (reachable_vert_interior hn hx1 hx2 y hy1 hy2)
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0
      have heven : Even n := by
        by_contra hodd
        have hd := gridSub_degree_odd hn hodd (⟨0, hx⟩, ⟨0, hy⟩)
        have h1 : ¬ isInterior n (⟨0, hx⟩, ⟨0, hy⟩) := by simp [isInterior]
        have h2 : ¬ (((⟨0, hx⟩, ⟨0, hy⟩) : Point n) = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
            ((⟨0, hx⟩, ⟨0, hy⟩) : Point n) = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)) := by
          simp only [Prod.ext_iff, Fin.ext_iff]; omega
        simp only [if_true, if_neg h1, if_neg h2] at hd
        omega
      have hadj1 : (gridSub n).Adj (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) := by
        refine ⟨Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
        unfold Removed RemovedEven
        simp [if_pos heven]
      have hadj2 := gridSub_adj_of_interior_step_y (n := n) (x := 1) (y := 0)
        (by omega) (by omega) (by omega)
      exact hadj2.symm.reachable.trans hadj1.symm.reachable
    · by_cases hyn : y = n - 1
      · subst hyn
        have hadj1 : (gridSub n).Adj (⟨0, by omega⟩, ⟨n - 2, by omega⟩)
            (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
          refine ⟨Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
          unfold Removed RemovedEven RemovedOdd
          split_ifs <;> simp <;> omega
        have hadj2 := gridSub_adj_of_interior_step_x (n := n) (x := 0) (y := n - 2)
          (by omega) (by omega) (by omega)
        exact (hint 1 (n - 2) (by omega) (by omega) (by omega) (by omega)).trans
          (hadj2.symm.reachable.trans hadj1.reachable)
      · have hadj := gridSub_adj_of_interior_step_x (n := n) (x := 0) (y := y)
          (by omega) (by omega) (by omega)
        exact (hint 1 y (by omega) (by omega) (by omega) (by omega)).trans hadj.symm.reachable
  · by_cases hxn : x = n - 1
    · subst hxn
      by_cases hy0 : y = 0
      · subst hy0
        have hadj1 : (gridSub n).Adj (⟨n - 2, by omega⟩, ⟨0, by omega⟩)
            (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := by
          refine ⟨Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
          unfold Removed RemovedEven RemovedOdd
          split_ifs <;> simp <;> omega
        have hadj2 := gridSub_adj_of_interior_step_y (n := n) (x := n - 2) (y := 0)
          (by omega) (by omega) (by omega)
        exact (hint (n - 2) 1 (by omega) (by omega) (by omega) (by omega)).trans
          (hadj2.symm.reachable.trans hadj1.reachable)
      · by_cases hyn : y = n - 1
        · subst hyn
          have hadj1 : (gridSub n).Adj (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
              (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
            refine ⟨Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, ?_⟩
            unfold Removed RemovedEven RemovedOdd
            split_ifs <;> simp <;> omega
          have hadj2 := gridSub_adj_of_interior_step_y (n := n) (x := n - 2) (y := n - 2)
            (by omega) (by omega) (by omega)
          have hcast : ((⟨n - 2, by omega⟩, ⟨n - 2 + 1, by omega⟩) : Point n) =
              (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
            ext <;> simp; omega
          rw [hcast] at hadj2
          exact (hint (n - 2) (n - 2) (by omega) (by omega) (by omega) (by omega)).trans
            (hadj2.reachable.trans hadj1.reachable)
        · have hadj := gridSub_adj_of_interior_step_x (n := n) (x := n - 2) (y := y)
            (by omega) (by omega) (by omega)
          have hcast : ((⟨n - 2 + 1, by omega⟩, ⟨y, by omega⟩) : Point n) =
              (⟨n - 1, by omega⟩, ⟨y, by omega⟩) := by
            ext <;> simp; omega
          rw [hcast] at hadj
          exact (hint (n - 2) y (by omega) (by omega) (by omega) (by omega)).trans hadj.reachable
    · by_cases hy0 : y = 0
      · subst hy0
        have hadj := gridSub_adj_of_interior_step_y (n := n) (x := x) (y := 0)
          (by omega) (by omega) (by omega)
        exact (hint x 1 (by omega) (by omega) (by omega) (by omega)).trans hadj.symm.reachable
      · by_cases hyn : y = n - 1
        · subst hyn
          have hadj := gridSub_adj_of_interior_step_y (n := n) (x := x) (y := n - 2)
            (by omega) (by omega) (by omega)
          have hcast : ((⟨x, by omega⟩, ⟨n - 2 + 1, by omega⟩) : Point n) =
              (⟨x, by omega⟩, ⟨n - 1, by omega⟩) := by
            ext <;> simp; omega
          rw [hcast] at hadj
          exact (hint x (n - 2) (by omega) (by omega) (by omega) (by omega)).trans hadj.reachable
        · exact hint x y (by omega) (by omega) (by omega) (by omega)

end GridSubgraph

section WalkToGridTrail

private lemma edgeList_support_eq_edges {n : ℕ} {u v : Point n}
    (p : (gridSub n).Walk u v) :
    edgeList p.support = p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    cases q with
    | nil => rfl
    | cons hbc q' =>
      change s(a, b) :: edgeList (Walk.cons hbc q').support = s(a, b) :: (Walk.cons hbc q').edges
      rw [ih]

private lemma edgewise_support {n : ℕ} {u v : Point n}
    (p : (gridSub n).Walk u v) :
    Edgewise p.support := by
  induction p with
  | nil => trivial
  | @cons a b c hab q ih =>
    cases q with
    | nil => exact ⟨hab.1, trivial⟩
    | cons hbc q' => exact ⟨hab.1, ih⟩

end WalkToGridTrail

end OMA_oeis_a049486_R1_H1

theorem OMA.solution : OMA.R_oeis_a049486_R1.H1 := by
  intro n hn
  open OMA.S_oeis_a049486 OMA_oeis_a049486_R1_H1 SimpleGraph in
  have hconn : ∀ x y : Point n, 0 < (gridSub n).degree x → 0 < (gridSub n).degree y →
      (gridSub n).Reachable x y := fun x y hx hy =>
    (reachable_from_center hn x hx).symm.trans (reachable_from_center hn y hy)
  have hex : ∃ u v : Point n, ∃ p : (gridSub n).Walk u v, p.IsEulerian := by
    by_cases heven : Even n
    · let u : Point n := (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩)
      let v : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
      have huv : u ≠ v := by
        intro h; simp [u, v, Prod.ext_iff, Fin.ext_iff] at h; omega
      have hdeg : ∀ x : Point n, Even ((gridSub n).degree x) ↔ x ≠ u ∧ x ≠ v := by
        intro x
        rw [gridSub_degree_even hn heven x]
        by_cases hx : x = u ∨ x = v
        · have hx' : x = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
              x = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) := hx
          simp only [if_pos hx']
          constructor
          · intro h
            split_ifs at h <;> exact absurd h (by decide)
          · intro h
            rcases hx with rfl | rfl
            · exact absurd rfl h.1
            · exact absurd rfl h.2
        · have hx' : ¬ (x = (⟨n - 1, by omega⟩, ⟨n - 3, by omega⟩) ∨
              x = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)) := hx
          simp only [if_neg hx', add_zero]
          constructor
          · intro _
            exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
          · intro _
            split_ifs <;> decide
      obtain ⟨p, hp⟩ := exists_eulerian_trail huv hdeg hconn
      exact ⟨u, v, p, hp⟩
    · let u : Point n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
      let v : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
      have huv : u ≠ v := by
        intro h; simp [u, v, Prod.ext_iff, Fin.ext_iff] at h; omega
      have hdeg : ∀ x : Point n, Even ((gridSub n).degree x) ↔ x ≠ u ∧ x ≠ v := by
        intro x
        have hd := gridSub_degree_odd hn heven x
        by_cases hx : x = u ∨ x = v
        · have hx' : x = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
              x = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) := hx
          have hx0 : x ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
            rcases hx with rfl | rfl <;>
              (intro h; simp [u, v, Prod.ext_iff, Fin.ext_iff] at h; omega)
          simp only [if_pos hx', if_neg hx0, add_zero] at hd
          rw [hd]
          constructor
          · intro h
            split_ifs at h <;> exact absurd h (by decide)
          · intro h
            rcases hx with rfl | rfl
            · exact absurd rfl h.1
            · exact absurd rfl h.2
        · have hx' : ¬ (x = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨
              x = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)) := hx
          simp only [if_neg hx', add_zero] at hd
          constructor
          · intro _
            exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
          · intro _
            split_ifs at hd <;>
              (have hval : (gridSub n).degree x = 0 ∨ (gridSub n).degree x = 2 ∨
                  (gridSub n).degree x = 4 := by omega;
               rcases hval with h | h | h <;> rw [h] <;> decide)
      obtain ⟨p, hp⟩ := exists_eulerian_trail huv hdeg hconn
      exact ⟨u, v, p, hp⟩
  obtain ⟨u, v, p, hp⟩ := hex
  refine ⟨p.support, ⟨edgewise_support p, ?_⟩, ?_⟩
  · rw [edgeList_support_eq_edges p]
    exact hp.isTrail.edges_nodup
  · rw [Walk.length_support, Nat.add_sub_cancel]
    have hcard : p.length = (gridSub n).edgeFinset.card := by
      rw [← edgesFinset_card_eq_length hp.isTrail, hp.edgesFinset_eq]
    rw [hcard, gridSub_card_edges hn]
