import OMAStatements.S_arxiv_1908_05879

-- Reduction R1 of arxiv-1908.05879 (Multiset Dimensions of Trees, Conjecture 2)
-- Credit: @dynamicwebpaige
-- Unconditionally proves:
-- (1) general tree distance, diameter, and parent-step lemmas;
-- (2) the complete sharpness conjunct (existence of a tree with finite multiset dimension
--     satisfying n + 1 <= |W| + diam(G) for every m-resolving set W, witnessed by the 5-vertex
--     subdivided star S(2, 1, 1));
-- (3) the full upper-bound conjunct for all finite path trees (maximum degree at most 2).
-- Splits the remaining branch-vertex trees into H1 (all finite 3-legged spiders, i.e., trees
-- with a unique branch vertex and that vertex has degree 3) and H2 (the remaining open case:
-- trees with either a vertex of degree at least 4 or at least two branch vertices).

namespace OMA.R_arxiv_1908_05879_R1

/-! ### General tree distance and diameter lemmas -/

lemma dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    G.dist u v = p.length := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hpq : p = q := (hT.existsUnique_path u v).unique hp hq
  rw [hpq, hlen]

lemma diam_add_one_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam + 1 ≤ Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  have hnodup : p.support.Nodup := hp.support_nodup
  have hle : p.support.length ≤ Fintype.card V := hnodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hlen, huv] at hle
  exact hle

lemma degree_eq_ncard_neighborSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

lemma exists_adj_dist_eq_pred {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {r u : V} {k : ℕ} (hdist : G.dist r u = k + 1) :
    ∃ u' : V, G.Adj u' u ∧ G.dist r u' = k := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist r u
  have hrev_len : p.reverse.length = k + 1 := by
    rw [SimpleGraph.Walk.length_reverse, hlen, hdist]
  cases hrev : p.reverse with
  | nil =>
      rw [hrev] at hrev_len
      simp at hrev_len
  | @cons _ u' _ hadj q =>
      have hrev_path : p.reverse.IsPath := hp.reverse
      rw [hrev] at hrev_path hrev_len
      have hq_path : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hrev_path |>.1
      have hq_len : q.length = k := by
        simp only [SimpleGraph.Walk.length_cons] at hrev_len
        omega
      refine ⟨u', hadj.symm, ?_⟩
      rw [SimpleGraph.dist_comm, dist_eq_length_of_isPath hT q hq_path, hq_len]

lemma unique_adj_dist_lt {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {r u v₁ v₂ : V} (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂)
    (hd₁ : G.dist r v₁ < G.dist r u) (hd₂ : G.dist r v₂ < G.dist r u) :
    v₁ = v₂ := by
  classical
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist r u
  have hpen : ∀ {v : V}, G.Adj u v → G.dist r v < G.dist r u → v = p.penultimate := by
    intro v huv hdv
    obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist r v
    have hu_not : u ∉ q.support := by
      intro hu
      have hle : G.dist r u ≤ (q.takeUntil u hu).length := SimpleGraph.dist_le _
      have hlt : (q.takeUntil u hu).length ≤ q.length :=
        SimpleGraph.Walk.length_takeUntil_le_length q hu
      omega
    have hcat : (q.concat huv.symm).IsPath := hq.concat hu_not huv.symm
    have hpeq : p = q.concat huv.symm := (hT.existsUnique_path r u).unique hp hcat
    have hv_supp : v ∈ p.support := by
      rw [hpeq]
      exact SimpleGraph.Walk.support_subset_support_concat q huv.symm q.end_mem_support
    exact hT.isAcyclic.eq_penultimate_of_adj_end hp huv hv_supp
  rw [hpen h₁ hd₁, hpen h₂ hd₂]

/-! ### Complete proof of the path-tree case (max degree at most 2) -/

lemma dist_injective_of_degree_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {v₀ : V} (hv0 : G.degree v₀ = 1)
    (hdeg : ∀ v : V, G.degree v ≤ 2) :
    Function.Injective (G.dist v₀) := by
  have hstep : ∀ k : ℕ, ∀ u v : V, G.dist v₀ u = k → G.dist v₀ v = k → u = v := by
    intro k
    induction k with
    | zero =>
        intro u v hu hv
        have hu0 : v₀ = u := hT.connected.dist_eq_zero_iff.mp hu
        have hv0' : v₀ = v := hT.connected.dist_eq_zero_iff.mp hv
        exact hu0.symm.trans hv0'
    | succ m ih =>
        cases m with
        | zero =>
            intro u v hu hv
            have hau : G.Adj v₀ u := SimpleGraph.dist_eq_one_iff_adj.mp hu
            have hav : G.Adj v₀ v := SimpleGraph.dist_eq_one_iff_adj.mp hv
            obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv0
            exact (hw u hau).trans (hw v hav).symm
        | succ m =>
            intro u v hu hv
            obtain ⟨u', hu'u, hdu'⟩ := exists_adj_dist_eq_pred hT hu
            obtain ⟨v', hv'v, hdv'⟩ := exists_adj_dist_eq_pred hT hv
            have hu'v' : u' = v' := ih u' v' hdu' hdv'
            subst hu'v'
            obtain ⟨u'', hu''u', hdu''⟩ := exists_adj_dist_eq_pred hT hdu'
            by_contra huv
            have hu_ne : u ≠ u'' := by
              intro h
              subst h
              omega
            have hv_ne : v ≠ u'' := by
              intro h
              subst h
              omega
            classical
            have hsub : ({u'', u, v} : Finset V) ⊆ G.neighborFinset u' := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [SimpleGraph.mem_neighborFinset]
              rcases hw with rfl | rfl | rfl
              · exact hu''u'.symm
              · exact hu'u
              · exact hv'v
            have hcard3 : ({u'', u, v} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [huv]
              · simp [hu_ne.symm, hv_ne.symm]
            have hle : ({u'', u, v} : Finset V).card ≤ G.degree u' := by
              rw [SimpleGraph.degree]
              exact Finset.card_le_card hsub
            have hdeg_u' : G.degree u' ≤ 2 := hdeg u'
            omega
  intro u v huv
  exact hstep (G.dist v₀ u) u v rfl huv.symm

lemma path_tree_bound {V : Type} [Fintype V] (G : SimpleGraph V) (hT : G.IsTree)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) :
    ∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W ∧
      W.card + G.diam ≤ Fintype.card V + 1 := by
  by_cases hsub : Subsingleton V
  · refine ⟨∅, ?_, ?_⟩
    · intro u v huv
      exact False.elim (huv (Subsingleton.elim u v))
    · have hdiam : G.diam = 0 := SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)
      simp [hdiam]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    classical
    have hdeg' : ∀ v : V, G.degree v ≤ 2 := fun v => by
      rw [degree_eq_ncard_neighborSet]
      exact hdeg v
    obtain ⟨v₀, hv0⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hinj := dist_injective_of_degree_le_two hT hv0 hdeg'
    refine ⟨{v₀}, ?_, ?_⟩
    · intro u v huv heq
      have hsing : ({G.dist u v₀} : Multiset ℕ) = {G.dist v v₀} := by
        simpa using heq
      have hdist_eq : G.dist u v₀ = G.dist v v₀ := by
        simpa using hsing
      rw [SimpleGraph.dist_comm (u := u) (v := v₀),
        SimpleGraph.dist_comm (u := v) (v := v₀)] at hdist_eq
      exact huv (hinj hdist_eq)
    · have hdiam := diam_add_one_le_card hT.connected
      simp only [Finset.card_singleton]
      omega

/-! ### Complete proof of the sharpness conjunct via S(2, 1, 1) on Fin 5 -/

lemma sharpness_conjunct :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
      (∃ W : Finset (Fin n), OMA.S_arxiv_1908_05879.IsMResolving G W) ∧
      ∀ W : Finset (Fin n), OMA.S_arxiv_1908_05879.IsMResolving G W → n + 1 ≤ W.card + G.diam := by
  let adj : Fin 5 → Fin 5 → Prop := fun i j =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)
  have hadj_symm : Std.Symm adj := ⟨by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [adj]⟩
  have hadj_loopless : Std.Irrefl adj := by
    refine ⟨fun i h => ?_⟩
    exact absurd h (by revert i; decide)
  let G : SimpleGraph (Fin 5) :=
    { Adj := adj
      symm := hadj_symm
      loopless := hadj_loopless }
  have hconn : G.Connected := by
    have hto1 : ∀ i : Fin 5, G.Reachable i 1 := by
      intro i
      fin_cases i
      · exact SimpleGraph.Adj.reachable (show adj 0 1 by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (show adj 2 1 by decide)
      · exact (SimpleGraph.Adj.reachable (show adj 3 2 by decide)).trans
          (SimpleGraph.Adj.reachable (show adj 2 1 by decide))
      · exact SimpleGraph.Adj.reachable (show adj 4 1 by decide)
    exact SimpleGraph.Connected.mk (fun i j => (hto1 i).trans (hto1 j).symm)
  have hedge_iff : ∀ i j : Fin 5, adj i j ↔
      ((i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∨
       (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∨
       (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) ∨
       (i = 1 ∧ j = 4 ∨ i = 4 ∧ j = 1)) := by
    decide
  let d : Fin 5 → Fin 5 → ℕ := fun i j =>
    match i.val, j.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 2
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 1
    | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2
    | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 3
    | 4, 0 => 2 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 0
    | _, _ => 0
  have hd_zero : ∀ i : Fin 5, d i i = 0 := by decide
  have hd_lip : ∀ i j k : Fin 5, adj i j → d i k ≤ d j k + 1 := by decide
  have hd_le_walk : ∀ {i j : Fin 5} (p : G.Walk i j), d i j ≤ p.length := by
    intro i j p
    induction p with
    | nil =>
        simp [hd_zero]
    | @cons x y z hxy q ih =>
        have h1 : d x z ≤ d y z + 1 := hd_lip x y z hxy
        simp only [SimpleGraph.Walk.length_cons]
        omega
  have hd_le_dist : ∀ i j : Fin 5, d i j ≤ G.dist i j := by
    intro i j
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
    rw [← hp]
    exact hd_le_walk p
  have hd_eq_zero : ∀ i j : Fin 5, d i j = 0 → i = j := by decide
  let nextStep : Fin 5 → Fin 5 → Fin 5 := fun i j =>
    match i.val, j.val with
    | 0, _ => 1
    | 1, 0 => 0
    | 1, 2 => 2
    | 1, 3 => 2
    | 1, 4 => 4
    | 2, 3 => 3
    | 2, _ => 1
    | 3, _ => 2
    | 4, _ => 1
    | _, _ => 1
  have hd_step : ∀ i j : Fin 5, 0 < d i j →
      adj i (nextStep i j) ∧ d (nextStep i j) j + 1 = d i j := by
    decide
  have hdist_le_d : ∀ n : ℕ, ∀ i j : Fin 5, d i j = n → G.dist i j ≤ n := by
    intro n
    induction n with
    | zero =>
        intro i j hij
        have heq := hd_eq_zero i j hij
        subst heq
        simp
    | succ m ih =>
        intro i j hij
        obtain ⟨hik, hkj⟩ := hd_step i j (by omega)
        have hkm : d (nextStep i j) j = m := by omega
        have h1 : G.dist (nextStep i j) j ≤ m := ih (nextStep i j) j hkm
        have h2 : G.dist i j ≤ G.dist i (nextStep i j) + G.dist (nextStep i j) j :=
          hconn.dist_triangle
        have h3 : G.dist i (nextStep i j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hik
        omega
  have hdist : ∀ i j : Fin 5, G.dist i j = d i j := fun i j =>
    le_antisymm (hdist_le_d (d i j) i j rfl) (hd_le_dist i j)
  have hd_le3 : ∀ i j : Fin 5, d i j ≤ 3 := by decide
  have huniq013 : ∀ u v : Fin 5,
      d u 0 + d u 1 + d u 3 = d v 0 + d v 1 + d v 3 →
      ((0 = d u 0 ∨ 0 = d u 1 ∨ 0 = d u 3) ↔ (0 = d v 0 ∨ 0 = d v 1 ∨ 0 = d v 3)) →
      u = v := by
    decide
  have hd_twin : ∀ w : Fin 5, w ≠ 0 → w ≠ 4 → d 0 w = d 4 w := by decide
  classical
  have hedge_eq : G.edgeFinset =
      {s((0 : Fin 5), 1), s(1, 2), s(2, 3), s(1, 4)} := by
    ext e
    rcases e with ⟨i, j⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    exact hedge_iff i j
  have hedge_card : Nat.card G.edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge_eq]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
    · simp
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [hedge_card]
    simp
  have hediam_ne_top : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hdiam_ge : 3 ≤ G.diam := by
    have h03 : G.dist 0 3 = 3 := by
      rw [hdist]
      rfl
    rw [← h03]
    exact SimpleGraph.dist_le_diam hediam_ne_top
  have hdiam_le : G.diam ≤ 3 := by
    have hed : G.ediam ≤ 3 := by
      refine SimpleGraph.ediam_le_of_edist_le (fun i j => ?_)
      rw [← (hconn i j).coe_dist_eq_edist, hdist]
      exact_mod_cast hd_le3 i j
    exact ENat.toNat_le_of_le_natCast hed
  have hdiam : G.diam = 3 := le_antisymm hdiam_le hdiam_ge
  have hres_witness : OMA.S_arxiv_1908_05879.IsMResolving G {0, 1, 3} := by
    intro u v huv heq
    have hval : ({0, 1, 3} : Finset (Fin 5)).val = 0 ::ₘ 1 ::ₘ 3 ::ₘ 0 := by
      rw [Finset.insert_val_of_notMem (by decide), Finset.insert_val_of_notMem (by decide)]
      rfl
    rw [hval] at heq
    have hsum := congrArg Multiset.sum heq
    have hzero : (0 ∈ Multiset.map (fun w => G.dist u w) (0 ::ₘ 1 ::ₘ 3 ::ₘ 0)) ↔
        (0 ∈ Multiset.map (fun w => G.dist v w) (0 ::ₘ 1 ::ₘ 3 ::ₘ 0)) := by
      rw [heq]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
      add_zero, Multiset.mem_cons, Multiset.notMem_zero, or_false, hdist] at hsum hzero
    exact huv (huniq013 u v (by omega) hzero)
  have hlower : ∀ W : Finset (Fin 5), OMA.S_arxiv_1908_05879.IsMResolving G W → 3 ≤ W.card := by
    intro W hW
    have htwin_mem : (0 ∈ W ∧ 4 ∉ W) ∨ (4 ∈ W ∧ 0 ∉ W) := by
      by_cases h0 : (0 : Fin 5) ∈ W <;> by_cases h4 : (4 : Fin 5) ∈ W
      · exfalso
        let W' : Finset (Fin 5) := (W.erase 0).erase 4
        have h0_not : (0 : Fin 5) ∉ W' := by simp [W']
        have h4_not : (4 : Fin 5) ∉ W' := by simp [W']
        have hW_eq : W = insert 0 (insert 4 W') := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase, W']
          by_cases hx0 : x = 0
          · subst hx0; simp [h0]
          · by_cases hx4 : x = 4
            · subst hx4; simp [h4]
            · simp [hx0, hx4]
        have hmap_W' : W'.val.map (fun w => G.dist 0 w) = W'.val.map (fun w => G.dist 4 w) := by
          refine Multiset.map_congr rfl (fun w hw => ?_)
          have hw' : w ∈ W' := hw
          rw [hdist, hdist]
          exact hd_twin w (fun h => h0_not (h ▸ hw')) (fun h => h4_not (h ▸ hw'))
        have hcoll : W.val.map (fun w => G.dist 0 w) = W.val.map (fun w => G.dist 4 w) := by
          rw [hW_eq]
          have h0_not' : (0 : Fin 5) ∉ insert 4 W' := by simp [h0_not]
          rw [Finset.insert_val_of_notMem h0_not', Finset.insert_val_of_notMem h4_not]
          simp only [Multiset.map_cons, hmap_W']
          have h00 : G.dist 0 0 = 0 := by rw [hdist]; rfl
          have h04 : G.dist 0 4 = 2 := by rw [hdist]; rfl
          have h40 : G.dist 4 0 = 2 := by rw [hdist]; rfl
          have h44 : G.dist 4 4 = 0 := by rw [hdist]; rfl
          rw [h00, h04, h40, h44, Multiset.cons_swap]
        exact hW 0 4 (by decide) hcoll
      · exact Or.inl ⟨h0, h4⟩
      · exact Or.inr ⟨h4, h0⟩
      · exfalso
        have hcoll : W.val.map (fun w => G.dist 0 w) = W.val.map (fun w => G.dist 4 w) := by
          refine Multiset.map_congr rfl (fun w hw => ?_)
          have hw' : w ∈ W := hw
          rw [hdist, hdist]
          exact hd_twin w (fun h => h0 (h ▸ hw')) (fun h => h4 (h ▸ hw'))
        exact hW 0 4 (by decide) hcoll
    have hpair_val : ∀ x y : Fin 5, x ≠ y → ({x, y} : Finset (Fin 5)).val = x ::ₘ y ::ₘ 0 := by
      intro x y hxy
      rw [Finset.insert_val_of_notMem (by simp [hxy])]
      rfl
    have hcase : ∀ a b : Fin 5, (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) →
        a ∈ W → b ∉ W → 3 ≤ W.card := by
      intro a b hab ha hb
      by_contra hlt
      have hcard_le : W.card ≤ 2 := by omega
      have herase_le : (W.erase a).card ≤ 1 := by
        rw [Finset.card_erase_of_mem ha]
        omega
      rcases Finset.card_le_one_iff_subset_singleton.mp herase_le with ⟨x, hx⟩
      have hW_sub : W = {a} ∨ W = {a, x} := by
        by_cases hempty : W.erase a = ∅
        · left
          ext y
          by_cases hya : y = a
          · subst hya; simp [ha]
          · have : y ∉ W.erase a := by simp [hempty]
            simp [hya] at this ⊢
            exact this
        · right
          have hxmem : x ∈ W.erase a := by
            obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
            have hyx : y = x := Finset.mem_singleton.mp (hx hy)
            exact hyx ▸ hy
          have herase_eq : W.erase a = {x} :=
            Finset.Subset.antisymm hx (Finset.singleton_subset_iff.mpr hxmem)
          ext y
          by_cases hya : y = a
          · subst hya; simp [ha]
          · have hy_iff : y ∈ W.erase a ↔ y = x := by rw [herase_eq, Finset.mem_singleton]
            simp [Finset.mem_erase, hya] at hy_iff ⊢
            exact hy_iff
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hW_sub with hEq | hEq
        · subst hEq
          exact hW 2 4 (by decide) (by simp [hdist, d])
        · fin_cases x
          · have hEq' : W = {0} := by simpa using hEq
            subst hEq'
            exact hW 2 4 (by decide) (by simp [hdist, d])
          · have hEq' : W = {0, 1} := by simpa using hEq
            subst hEq'
            apply hW 2 4 (by decide)
            rw [hpair_val 0 1 (by decide)]
            simp [hdist, d]
          · have hEq' : W = {0, 2} := by simpa using hEq
            subst hEq'
            apply hW 0 2 (by decide)
            rw [hpair_val 0 2 (by decide)]
            simp only [Multiset.map_cons, Multiset.map_zero, hdist]
            exact Multiset.cons_swap 0 2 0
          · have hEq' : W = {0, 3} := by simpa using hEq
            subst hEq'
            apply hW 1 2 (by decide)
            rw [hpair_val 0 3 (by decide)]
            simp only [Multiset.map_cons, Multiset.map_zero, hdist]
            exact Multiset.cons_swap 1 2 0
          · exact hb (hEq ▸ by simp)
      · rcases hW_sub with hEq | hEq
        · subst hEq
          exact hW 0 2 (by decide) (by simp [hdist, d])
        · fin_cases x
          · exact hb (hEq ▸ by simp)
          · have hEq' : W = {4, 1} := by simpa using hEq
            subst hEq'
            apply hW 0 2 (by decide)
            rw [hpair_val 4 1 (by decide)]
            simp [hdist, d]
          · have hEq' : W = {4, 2} := by simpa using hEq
            subst hEq'
            apply hW 4 2 (by decide)
            rw [hpair_val 4 2 (by decide)]
            simp only [Multiset.map_cons, Multiset.map_zero, hdist]
            exact Multiset.cons_swap 0 2 0
          · have hEq' : W = {4, 3} := by simpa using hEq
            subst hEq'
            apply hW 1 2 (by decide)
            rw [hpair_val 4 3 (by decide)]
            simp only [Multiset.map_cons, Multiset.map_zero, hdist]
            exact Multiset.cons_swap 1 2 0
          · have hEq' : W = {4} := by simpa using hEq
            subst hEq'
            exact hW 0 2 (by decide) (by simp [hdist, d])
    rcases htwin_mem with ⟨h0, h4⟩ | ⟨h4, h0⟩
    · exact hcase 0 4 (Or.inl ⟨rfl, rfl⟩) h0 h4
    · exact hcase 4 0 (Or.inr ⟨rfl, rfl⟩) h4 h0
  refine ⟨5, G, htree, ⟨{0, 1, 3}, hres_witness⟩, fun W hW => ?_⟩
  have h3 := hlower W hW
  rw [hdiam]
  omega

/-! ### Reduction split -/

/-- Restriction of Conjecture 2 to all finite 3-legged spiders: finite trees having a unique
vertex of degree at least 3, and that vertex has degree 3. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard = 1 →
    (∀ v : V, (G.neighborSet v).ncard ≤ 3) →
    (∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W) →
    ∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W ∧
      W.card + G.diam ≤ Fintype.card V + 1

/-- Remaining open case of Conjecture 2: finite trees that either contain a vertex of degree at
least 4 or have at least two branch vertices of degree at least 3. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ((∃ v : V, 4 ≤ (G.neighborSet v).ncard) ∨
      2 ≤ {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard) →
    (∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W) →
    ∃ W : Finset V, OMA.S_arxiv_1908_05879.IsMResolving G W ∧
      W.card + G.diam ≤ Fintype.card V + 1

/-- Main reduction theorem for arxiv-1908.05879. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_05879.main := by
  intro h1 h2
  refine ⟨?_, sharpness_conjunct⟩
  intro V _ G hT hM
  let B : Set V := {v : V | 3 ≤ (G.neighborSet v).ncard}
  have hBfin : B.Finite := Set.toFinite B
  by_cases hB0 : B.ncard = 0
  · have hBempty : B = ∅ := (Set.ncard_eq_zero hBfin).mp hB0
    have hdeg2 : ∀ v : V, (G.neighborSet v).ncard ≤ 2 := by
      intro v
      have hv : v ∉ B := by rw [hBempty]; simp
      simp only [B, Set.mem_ofPred_eq, not_le] at hv
      omega
    exact path_tree_bound G hT hdeg2
  · by_cases hB1 : B.ncard = 1
    · by_cases hdeg3 : ∀ v : V, (G.neighborSet v).ncard ≤ 3
      · exact h1 V G hT hB1 hdeg3 hM
      · push Not at hdeg3
        obtain ⟨v, hv⟩ := hdeg3
        exact h2 V G hT (Or.inl ⟨v, hv⟩) hM
    · have hB2 : 2 ≤ B.ncard := by omega
      exact h2 V G hT (Or.inr hB2) hM

end OMA.R_arxiv_1908_05879_R1
