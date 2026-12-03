import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1

/-!
# Peeling a linear forest from graphs of maximum degree at most 5 (Guldan peeling lemma)

Every finite simple graph `G` with maximum degree at most `5` contains a linear forest `F ≤ G`
such that `G \ F` has maximum degree at most `4` and every vertex of degree `4` in `G \ F` has
at most one neighbour of degree `4` in `G \ F`.

## Proof outline

1. **Covering all degree-5 vertices (`la_exists_linearForest_cover`):** Choose a maximum-size
   matching `M ≤ G`. By maximality, every neighbour of an `M`-unmatched vertex is `M`-matched.
   Any `M`-matched vertex has at most `4` neighbours among `M`-unmatched degree-`5` vertices `I₅`,
   whereas each vertex in `I₅` has `5` neighbours. By Hall's marriage theorem, there is an
   injective map `f : I₅ → V` with `G.Adj v (f v)`. Adding these edges `M'` to `M` yields a linear
   forest `F₀ = M ⊔ M' ≤ G` covering every vertex of degree `5` in `G`, so `G \ F₀` has maximum
   degree at most `4`.
2. **Maximizing `|E(F)|` (`OMA.solution`):** Among all such linear forests `F ≤ G` with
   `Δ(G \ F) ≤ 4`, take `F` with the maximum number of edges. Any vertex `v` of degree `4` in
   `G \ F` has `(F.neighborSet v).ncard ≤ 1`. If `(G \ F).Adj v w` with `deg_{G \ F}(w) = 4`,
   maximality of `F` forces `v` and `w` to lie in the same connected component of `F` (otherwise
   adding edge `s(v, w)` produces a larger valid linear forest). Any two such neighbours `w₁, w₂`
   of `v` are therefore the opposite degree-`≤ 1` endpoints of the same path component of `F`
   starting at `v`, which forces `w₁ = w₂` (`la_eq_of_isPath_deg_le_two`).
-/

open LinearArboricityConjecture SimpleGraph

lemma la_ncard_neighborSet_eq_card {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) :
    (H.neighborSet v).ncard = (Finset.univ.filter (H.Adj v)).card := by
  classical
  rw [Set.ncard_eq_toFinset_card (H.neighborSet v) (Set.toFinite _)]
  congr 1
  ext w
  simp [mem_neighborSet]

lemma la_ncard_sdiff_add {V : Type} [Fintype V] {F G : SimpleGraph V} (hFG : F ≤ G) (v : V) :
    ((G \ F).neighborSet v).ncard + (F.neighborSet v).ncard = (G.neighborSet v).ncard := by
  classical
  rw [la_ncard_neighborSet_eq_card (G \ F), la_ncard_neighborSet_eq_card F,
    la_ncard_neighborSet_eq_card G]
  have hdisj : Disjoint (Finset.univ.filter ((G \ F).Adj v)) (Finset.univ.filter (F.Adj v)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hw1.2.2 hw2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sdiff_adj]
  constructor
  · rintro (⟨hg, _⟩ | hf)
    · exact hg
    · exact hFG hf
  · intro hg
    by_cases hf : F.Adj v w
    · exact Or.inr hf
    · exact Or.inl ⟨hg, hf⟩

lemma la_eq_of_ncard_le_one {V : Type} [Fintype V] {F : SimpleGraph V} {x y z : V}
    (hx : (F.neighborSet x).ncard ≤ 1) (hy : F.Adj x y) (hz : F.Adj x z) : y = z := by
  classical
  by_contra hne
  have hy' := (la_ncard_neighborSet_eq_card F x)
  have hmemy : y ∈ Finset.univ.filter (F.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  have hmemz : z ∈ Finset.univ.filter (F.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hsub : ({y, z} : Finset V) ⊆ Finset.univ.filter (F.Adj x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard : ({y, z} : Finset V).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

lemma la_eq_of_ncard_le_two {V : Type} [Fintype V] {F : SimpleGraph V} {x a b c : V}
    (hx : (F.neighborSet x).ncard ≤ 2)
    (ha : F.Adj x a) (hb : F.Adj x b) (hc : F.Adj x c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  classical
  by_contra hbc
  have hx' := la_ncard_neighborSet_eq_card F x
  have hmema : a ∈ Finset.univ.filter (F.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hmemb : b ∈ Finset.univ.filter (F.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have hmemc : c ∈ Finset.univ.filter (F.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter (F.Adj x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hba.symm, hca.symm]
  have hle := Finset.card_le_card hsub
  omega

lemma la_not_isCycle_of_ncard_le_one {V : Type} [Fintype V] {F : SimpleGraph V} {v : V}
    (c : F.Walk v v) (hc : c.IsCycle) (hv : (F.neighborSet v).ncard ≤ 1) : False :=
  hc.snd_ne_penultimate
    (la_eq_of_ncard_le_one hv (c.adj_snd hc.not_nil) (c.adj_penultimate hc.not_nil).symm)

lemma la_mem_support_of_mem_edges {V : Type} {F : SimpleGraph V} {a b x y : V}
    (w : F.Walk a b) (he : s(x, y) ∈ w.edges) : x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => simp at he
  | @cons a c b _ w ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ w.start_mem_support⟩
      · exact ⟨List.mem_cons_of_mem _ w.start_mem_support, List.mem_cons_self⟩
    · obtain ⟨hx, hy⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

lemma la_ncard_sup_edge_le_add_one {V : Type} [Fintype V] (F : SimpleGraph V) (u v w : V) :
    ((F ⊔ SimpleGraph.edge u v).neighborSet w).ncard ≤ (F.neighborSet w).ncard + 1 := by
  classical
  by_cases hwu : w = u
  · subst hwu
    have hsub : (F ⊔ SimpleGraph.edge w v).neighborSet w ⊆ insert v (F.neighborSet w) := by
      intro z hz
      rw [mem_neighborSet, sup_adj, edge_adj] at hz
      rcases hz with hF | ⟨(⟨_, rfl⟩ | ⟨hwv, rfl⟩), hne⟩
      · exact Set.mem_insert_of_mem _ hF
      · exact Set.mem_insert _ _
      · exact (hne rfl).elim
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le v (F.neighborSet w))
  · by_cases hwv : w = v
    · subst hwv
      have hsub : (F ⊔ SimpleGraph.edge u w).neighborSet w ⊆ insert u (F.neighborSet w) := by
        intro z hz
        rw [mem_neighborSet, sup_adj, edge_adj] at hz
        rcases hz with hF | ⟨(⟨hwu', _⟩ | ⟨_, rfl⟩), _⟩
        · exact Set.mem_insert_of_mem _ hF
        · exact (hwu hwu').elim
        · exact Set.mem_insert _ _
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_insert_le u (F.neighborSet w))
    · have hsub : (F ⊔ SimpleGraph.edge u v).neighborSet w ⊆ F.neighborSet w := by
        intro z hz
        rw [mem_neighborSet, sup_adj, edge_adj] at hz
        rcases hz with hF | ⟨(⟨hwu', _⟩ | ⟨hwv', _⟩), _⟩
        · exact hF
        · exact (hwu hwu').elim
        · exact (hwv hwv').elim
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Nat.le_succ _)

lemma la_ncard_sup_edge_le_of_ne {V : Type} [Fintype V] (F : SimpleGraph V) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    ((F ⊔ SimpleGraph.edge u v).neighborSet w).ncard ≤ (F.neighborSet w).ncard := by
  classical
  have hsub : (F ⊔ SimpleGraph.edge u v).neighborSet w ⊆ F.neighborSet w := by
    intro z hz
    rw [mem_neighborSet, sup_adj, edge_adj] at hz
    rcases hz with hF | ⟨(⟨hwu', _⟩ | ⟨hwv', _⟩), _⟩
    · exact hF
    · exact (hwu hwu').elim
    · exact (hwv hwv').elim
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

noncomputable def la_edgeCount {V : Type} [Fintype V] (H : SimpleGraph V) : ℕ :=
  letI := Classical.decRel H.Adj
  (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card

lemma la_edgeCount_lt_of_le_of_adj {V : Type} [Fintype V] {H₁ H₂ : SimpleGraph V}
    (hle : H₁ ≤ H₂) {u v : V} (hnot : ¬ H₁.Adj u v) (hadj : H₂.Adj u v) :
    la_edgeCount H₁ < la_edgeCount H₂ := by
  classical
  dsimp only [la_edgeCount]
  let s₁ := Finset.univ.filter (fun p : V × V => H₁.Adj p.1 p.2)
  let s₂ := Finset.univ.filter (fun p : V × V => H₂.Adj p.1 p.2)
  change s₁.card < s₂.card
  have hsub : s₁ ⊆ s₂ := by
    intro p hp
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hle hp
  have hu₁ : (u, v) ∉ s₁ := by
    simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnot
  have hu₂ : (u, v) ∈ s₂ := by
    simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hadj
  exact Finset.card_lt_card (Finset.ssubset_iff.mpr ⟨(u, v), hu₁, Finset.insert_subset_iff.mpr ⟨hu₂, hsub⟩⟩)

lemma la_exists_linearForest_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : ∀ v, (G.neighborSet v).ncard ≤ 5) :
    ∃ F₀ : SimpleGraph V, F₀ ≤ G ∧ IsLinearForest F₀ ∧ ∀ v, ((G \ F₀).neighborSet v).ncard ≤ 4 := by
  classical
  have hfin : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V => H.Adj) (fun _ _ h => SimpleGraph.ext h)
  let : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let valid := Finset.univ.filter (fun H : SimpleGraph V => H ≤ G ∧ ∀ v, (H.neighborSet v).ncard ≤ 1)
  have hbot : (⊥ : SimpleGraph V) ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨bot_le, fun v => ?_⟩
    have h0 : ((⊥ : SimpleGraph V).neighborSet v).ncard = 0 := by
      have : (⊥ : SimpleGraph V).neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => h)
      simp
    omega
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image valid la_edgeCount ⟨⊥, hbot⟩
  rw [Finset.mem_filter] at hM_mem
  obtain ⟨hMG, hMdeg⟩ := hM_mem.2
  have hM_maximality : ∀ x y : V, G.Adj x y → (M.neighborSet x).ncard = 0 →
      1 ≤ (M.neighborSet y).ncard := by
    intro x y hxy hx0
    by_contra! hy0
    have hy0' : (M.neighborSet y).ncard = 0 := by omega
    have hMxy : ¬ M.Adj x y := by
      intro hadj
      have hpos : 0 < (M.neighborSet x).ncard := by
        rw [la_ncard_neighborSet_eq_card M x]
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
      omega
    let M' := M ⊔ SimpleGraph.edge x y
    have hM'G : M' ≤ G := by
      intro a b hab
      rw [sup_adj, edge_adj] at hab
      rcases hab with hMab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact hMG hMab
      · exact hxy
      · exact hxy.symm
    have hM'deg : ∀ v, (M'.neighborSet v).ncard ≤ 1 := by
      intro v
      by_cases hvx : v = x
      · subst hvx
        refine (la_ncard_sup_edge_le_add_one M v y v).trans ?_
        omega
      · by_cases hvy : v = y
        · subst hvy
          refine (la_ncard_sup_edge_le_add_one M x v v).trans ?_
          omega
        · exact (la_ncard_sup_edge_le_of_ne M hvx hvy).trans (hMdeg v)
    have hM'mem : M' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'G, hM'deg⟩
    have hlt : la_edgeCount M < la_edgeCount M' := by
      refine la_edgeCount_lt_of_le_of_adj le_sup_left hMxy ?_
      rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, G.ne_of_adj hxy⟩
    have hle := hM_max M' hM'mem
    omega
  let I₅ : Finset V := Finset.univ.filter (fun v => (M.neighborSet v).ncard = 0 ∧ (G.neighborSet v).ncard = 5)
  let t : {v // v ∈ I₅} → Finset V := fun v => Finset.univ.filter (G.Adj v.1)
  have hHall : ∀ s : Finset {v // v ∈ I₅}, s.card ≤ (s.biUnion t).card := by
    intro s
    have ht_card : ∀ v ∈ s, (t v).card = 5 := by
      intro v _
      have hv5 : (G.neighborSet v.1).ncard = 5 := (Finset.mem_filter.mp v.2).2.2
      rw [← la_ncard_neighborSet_eq_card G v.1, hv5]
    have hdeg_in : ∀ u ∈ s.biUnion t, (s.filter (fun v => u ∈ t v)).card ≤ 4 := by
      intro u hu
      obtain ⟨v, hvs, huv⟩ := Finset.mem_biUnion.mp hu
      have hGvu : G.Adj v.1 u := (Finset.mem_filter.mp huv).2
      have hv0 : (M.neighborSet v.1).ncard = 0 := (Finset.mem_filter.mp v.2).2.1
      have hu_pos : 1 ≤ (M.neighborSet u).ncard := hM_maximality v.1 u hGvu hv0
      have hu_ne : (M.neighborSet u).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨u₀, hu₀⟩ := hu_ne
      have hMu₀ : M.Adj u u₀ := hu₀
      have hGu₀ : G.Adj u u₀ := hMG hMu₀
      have hu₀_pos : 1 ≤ (M.neighborSet u₀).ncard := by
        rw [la_ncard_neighborSet_eq_card M u₀]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMu₀.symm⟩⟩
      have hu₀_not : u₀ ∉ I₅ := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2.1
        omega
      let N_u := Finset.univ.filter (G.Adj u)
      have hinj : ∀ a ∈ s.filter (fun v => u ∈ t v), a.1 ∈ N_u.erase u₀ := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have hGau : G.Adj u a.1 := (Finset.mem_filter.mp ha.2).2.symm
        have hne : a.1 ≠ u₀ := fun heq => hu₀_not (heq ▸ a.2)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGau⟩⟩
      have hle1 : (s.filter (fun v => u ∈ t v)).card ≤ (N_u.erase u₀).card :=
        Finset.card_le_card_of_injOn Subtype.val hinj (fun a _ b _ h => Subtype.ext h)
      have hu₀_in : u₀ ∈ N_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGu₀⟩
      have hNu_card : N_u.card ≤ 5 := by
        rw [← la_ncard_neighborSet_eq_card G u]
        exact hG u
      have herase : (N_u.erase u₀).card + 1 = N_u.card := Finset.card_erase_add_one hu₀_in
      omega
    have hsum1 : 5 * s.card = ∑ v ∈ s, (t v).card := by
      calc 5 * s.card = ∑ _ ∈ s, 5 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ = ∑ v ∈ s, (t v).card := Finset.sum_congr rfl (fun v hv => (ht_card v hv).symm)
    have hsum2 : (∑ v ∈ s, (t v).card) =
        ∑ v ∈ s, ∑ u ∈ s.biUnion t, if u ∈ t v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hut
        exact ⟨⟨v, hv, hut⟩, hut⟩
      · rintro ⟨_, hut⟩
        exact hut
    have hsum3 : (∑ v ∈ s, ∑ u ∈ s.biUnion t, if u ∈ t v then 1 else 0) =
        ∑ u ∈ s.biUnion t, (s.filter (fun v => u ∈ t v)).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_boole, Nat.cast_id]
    have hsum4 : (∑ u ∈ s.biUnion t, (s.filter (fun v => u ∈ t v)).card) ≤
        4 * (s.biUnion t).card := by
      calc (∑ u ∈ s.biUnion t, (s.filter (fun v => u ∈ t v)).card)
          ≤ ∑ _ ∈ s.biUnion t, 4 := Finset.sum_le_sum hdeg_in
        _ = 4 * (s.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hf_adj : ∀ v : {x // x ∈ I₅}, G.Adj v.1 (f v) := fun v => (Finset.mem_filter.mp (hf_mem v)).2
  have hf_not : ∀ v : {x // x ∈ I₅}, f v ∉ I₅ := by
    intro v hmem
    have h1 : 1 ≤ (M.neighborSet (f v)).ncard :=
      hM_maximality v.1 (f v) (hf_adj v) (Finset.mem_filter.mp v.2).2.1
    have h0 : (M.neighborSet (f v)).ncard = 0 := (Finset.mem_filter.mp hmem).2.1
    omega
  let M' : SimpleGraph V :=
    { Adj := fun x y => (∃ hx : x ∈ I₅, f ⟨x, hx⟩ = y) ∨ (∃ hy : y ∈ I₅, f ⟨y, hy⟩ = x)
      symm := ⟨fun x y h => by
        rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl ⟨hy, rfl⟩⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hx, heq⟩ | ⟨hx, heq⟩
        · have hadj : G.Adj x (f ⟨x, hx⟩) := hf_adj ⟨x, hx⟩
          rw [heq] at hadj
          exact G.loopless.irrefl x hadj
        · have hadj : G.Adj x (f ⟨x, hx⟩) := hf_adj ⟨x, hx⟩
          rw [heq] at hadj
          exact G.loopless.irrefl x hadj⟩ }
  let F₀ := M ⊔ M'
  have hF₀G : F₀ ≤ G := by
    intro x y h
    rw [sup_adj] at h
    rcases h with hM | (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact hMG hM
    · exact hf_adj ⟨x, hx⟩
    · exact (hf_adj ⟨y, hy⟩).symm
  have hF₀_I₅ : ∀ x, x ∈ I₅ → (F₀.neighborSet x).ncard ≤ 1 := by
    intro x hx
    have hsub : F₀.neighborSet x ⊆ {f ⟨x, hx⟩} := by
      intro y hy
      rw [mem_neighborSet, sup_adj] at hy
      rcases hy with hM | (⟨_, hfeq⟩ | ⟨hyI, hfeq⟩)
      · have h0 : (M.neighborSet x).ncard = 0 := (Finset.mem_filter.mp hx).2.1
        have hpos : 0 < (M.neighborSet x).ncard := by
          rw [la_ncard_neighborSet_eq_card M x]
          exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩
        omega
      · exact hfeq.symm
      · exact ((hf_not ⟨y, hyI⟩) (hfeq ▸ hx)).elim
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  have hM'_deg : ∀ u, (M'.neighborSet u).ncard ≤ 1 := by
    intro u
    rw [la_ncard_neighborSet_eq_card M' u]
    by_cases hu : u ∈ I₅
    · have hsub : Finset.univ.filter (M'.Adj u) ⊆ {f ⟨u, hu⟩} := by
        intro y hy
        rw [Finset.mem_filter] at hy
        rcases hy.2 with ⟨_, hfeq⟩ | ⟨hyI, hfeq⟩
        · exact Finset.mem_singleton.mpr hfeq.symm
        · exact ((hf_not ⟨y, hyI⟩) (hfeq ▸ hu)).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hcard : (Finset.univ.filter (M'.Adj u)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨haI, _⟩ | ⟨haI, haeq⟩
        · exact (hu haI).elim
        rcases hb.2 with ⟨hbI, _⟩ | ⟨hbI, hbeq⟩
        · exact (hu hbI).elim
        have hsub_eq : (⟨a, haI⟩ : {x // x ∈ I₅}) = ⟨b, hbI⟩ := hf_inj (haeq.trans hbeq.symm)
        exact congrArg Subtype.val hsub_eq
      exact hcard
  have hF₀_deg : ∀ v, (F₀.neighborSet v).ncard ≤ 2 := by
    intro v
    have hsub : F₀.neighborSet v ⊆ M.neighborSet v ∪ M'.neighborSet v := by
      intro w hw
      rw [mem_neighborSet, sup_adj] at hw
      exact hw
    calc (F₀.neighborSet v).ncard
        ≤ (M.neighborSet v ∪ M'.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (M.neighborSet v).ncard + (M'.neighborSet v).ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hMdeg v) (hM'_deg v)
      _ = 2 := rfl
  have hF₀_acyc : F₀.IsAcyclic := by
    intro v c hc
    by_cases hM_all : ∀ e ∈ c.edges, e ∈ M.edgeSet
    · exact la_not_isCycle_of_ncard_le_one (c.transfer M hM_all) (hc.transfer hM_all) (hMdeg v)
    · have hex : ∃ e ∈ c.edges, e ∉ M.edgeSet := by
        by_contra! hall
        exact hM_all hall
      obtain ⟨e, he_edges, he_notM⟩ := hex
      rcases e with ⟨x, y⟩
      have he_F₀ : s(x, y) ∈ F₀.edgeSet := c.edges_subset_edgeSet he_edges
      rw [mem_edgeSet, sup_adj] at he_F₀
      have hM'xy : M'.Adj x y := he_F₀.resolve_left he_notM
      have hsup := la_mem_support_of_mem_edges c he_edges
      rcases hM'xy with ⟨hxI, _⟩ | ⟨hyI, _⟩
      · exact la_not_isCycle_of_ncard_le_one (c.rotate x hsup.1) (hc.rotate hsup.1) (hF₀_I₅ x hxI)
      · exact la_not_isCycle_of_ncard_le_one (c.rotate y hsup.2) (hc.rotate hsup.2) (hF₀_I₅ y hyI)
  have hdiff_deg : ∀ v, ((G \ F₀).neighborSet v).ncard ≤ 4 := by
    intro v
    have hsum := la_ncard_sdiff_add hF₀G v
    have hvG := hG v
    by_cases hv5 : (G.neighborSet v).ncard = 5
    · have hv_pos : 1 ≤ (F₀.neighborSet v).ncard := by
        by_cases hm0 : (M.neighborSet v).ncard = 0
        · have hvI : v ∈ I₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0, hv5⟩
          rw [la_ncard_neighborSet_eq_card F₀ v]
          refine Finset.card_pos.mpr ⟨f ⟨v, hvI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact Or.inr (Or.inl ⟨hvI, rfl⟩)
        · have hsub : M.neighborSet v ⊆ F₀.neighborSet v := fun w hw => Or.inl hw
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
      omega
    · omega
  exact ⟨F₀, hF₀G, ⟨hF₀_acyc, hF₀_deg⟩, hdiff_deg⟩

lemma la_eq_of_isPath_deg_le_two {V : Type} [Fintype V] {F : SimpleGraph V}
    (hdeg : ∀ x, (F.neighborSet x).ncard ≤ 2)
    {a b₁ b₂ prev : V}
    (p₁ : F.Walk a b₁) (hp₁ : p₁.IsPath)
    (p₂ : F.Walk a b₂) (hp₂ : p₂.IsPath)
    (hb₁ : (F.neighborSet b₁).ncard ≤ 1) (hb₂ : (F.neighborSet b₂).ncard ≤ 1)
    (hprev : F.Adj a prev)
    (hn₁ : prev ∉ p₁.support) (hn₂ : prev ∉ p₂.support) : b₁ = b₂ := by
  induction p₁ generalizing b₂ prev with
  | nil =>
    cases p₂ with
    | nil => rfl
    | @cons _ y _ h2 q2 =>
      exfalso
      apply hn₂
      have hy : y = prev := la_eq_of_ncard_le_one hb₁ h2 hprev
      subst hy
      exact List.mem_cons_of_mem _ q2.start_mem_support
  | @cons a x b₁ h1 q1 ih =>
    cases p₂ with
    | nil =>
      exfalso
      apply hn₁
      have hx : x = prev := la_eq_of_ncard_le_one hb₂ h1 hprev
      subst hx
      exact List.mem_cons_of_mem _ q1.start_mem_support
    | @cons _ y _ h2 q2 =>
      have hx_ne : x ≠ prev := fun h => hn₁ (h ▸ List.mem_cons_of_mem _ q1.start_mem_support)
      have hy_ne : y ≠ prev := fun h => hn₂ (h ▸ List.mem_cons_of_mem _ q2.start_mem_support)
      have hxy : x = y := la_eq_of_ncard_le_two (hdeg a) hprev h1 h2 hx_ne hy_ne
      subst hxy
      have ha1 : a ∉ q1.support := (List.nodup_cons.mp hp₁.support_nodup).1
      have ha2 : a ∉ q2.support := (List.nodup_cons.mp hp₂.support_nodup).1
      exact ih hp₁.of_cons q2 hp₂.of_cons hb₁ hb₂ h1.symm ha1 ha2

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G hG
  have hfin : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V => H.Adj) (fun _ _ h => SimpleGraph.ext h)
  let : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let valid := Finset.univ.filter
    (fun H : SimpleGraph V => H ≤ G ∧ IsLinearForest H ∧ ∀ v, ((G \ H).neighborSet v).ncard ≤ 4)
  have hne : valid.Nonempty := by
    obtain ⟨F₀, hF₀G, hF₀lin, hF₀diff⟩ := la_exists_linearForest_cover G hG
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀G, hF₀lin, hF₀diff⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image valid la_edgeCount hne
  rw [Finset.mem_filter] at hF_mem
  obtain ⟨hFG, hF_lin, hF_diff⟩ := hF_mem.2
  refine ⟨F, hFG, hF_lin, hF_diff, ?_⟩
  intro v w₁ w₂ hv4 hvw₁ hvw₂ hw₁4 hw₂4
  have hv_le1 : (F.neighborSet v).ncard ≤ 1 := by
    have := la_ncard_sdiff_add hFG v
    have := hG v
    omega
  have hw₁_le1 : (F.neighborSet w₁).ncard ≤ 1 := by
    have := la_ncard_sdiff_add hFG w₁
    have := hG w₁
    omega
  have hw₂_le1 : (F.neighborSet w₂).ncard ≤ 1 := by
    have := la_ncard_sdiff_add hFG w₂
    have := hG w₂
    omega
  have hreach : ∀ w, (G \ F).Adj v w → (F.neighborSet w).ncard ≤ 1 → F.Reachable v w := by
    intro w hvw hw_le1
    by_contra hnreach
    have hGvw : G.Adj v w := hvw.1
    have hnFvw : ¬ F.Adj v w := hvw.2
    let F' := F ⊔ SimpleGraph.edge v w
    have hF'G : F' ≤ G := by
      intro a b hab
      rw [sup_adj, edge_adj] at hab
      rcases hab with hF | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact hFG hF
      · exact hGvw
      · exact hGvw.symm
    have hF'acyc : F'.IsAcyclic := hF_lin.1.sup_edge_of_not_reachable hnreach
    have hF'deg : ∀ u, (F'.neighborSet u).ncard ≤ 2 := by
      intro u
      by_cases huv_eq : u = v
      · subst huv_eq
        refine (la_ncard_sup_edge_le_add_one F u w u).trans ?_
        omega
      · by_cases huw_eq : u = w
        · subst huw_eq
          refine (la_ncard_sup_edge_le_add_one F v u u).trans ?_
          omega
        · exact (la_ncard_sup_edge_le_of_ne F huv_eq huw_eq).trans (hF_lin.2 u)
    have hF'diff : ∀ u, ((G \ F').neighborSet u).ncard ≤ 4 := by
      intro u
      have hsub : (G \ F').neighborSet u ⊆ (G \ F).neighborSet u := by
        intro z hz
        rw [mem_neighborSet, sdiff_adj] at hz ⊢
        exact ⟨hz.1, fun hF => hz.2 (Or.inl hF)⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hF_diff u)
    have hF'mem : F' ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'G, ⟨hF'acyc, hF'deg⟩, hF'diff⟩
    have hlt : la_edgeCount F < la_edgeCount F' := by
      refine la_edgeCount_lt_of_le_of_adj le_sup_left hnFvw ?_
      rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, (G \ F).ne_of_adj hvw⟩
    have hle := hF_max F' hF'mem
    omega
  obtain ⟨r₁⟩ := hreach w₁ hvw₁ hw₁_le1
  obtain ⟨r₂⟩ := hreach w₂ hvw₂ hw₂_le1
  let p₁ := r₁.toPath
  let p₂ := r₂.toPath
  have hvw₁_ne : v ≠ w₁ := (G \ F).ne_of_adj hvw₁
  have hvw₂_ne : v ≠ w₂ := (G \ F).ne_of_adj hvw₂
  cases hp₁_val : p₁.1 with
  | nil => exact absurd rfl hvw₁_ne
  | @cons _ x₁ _ h₁ q₁ =>
    cases hp₂_val : p₂.1 with
    | nil => exact absurd rfl hvw₂_ne
    | @cons _ x₂ _ h₂ q₂ =>
      have hx₁₂ : x₁ = x₂ := la_eq_of_ncard_le_one hv_le1 h₁ h₂
      subst hx₁₂
      have hp₁_is : (Walk.cons h₁ q₁).IsPath := hp₁_val ▸ p₁.2
      have hp₂_is : (Walk.cons h₂ q₂).IsPath := hp₂_val ▸ p₂.2
      have hv_not₁ : v ∉ q₁.support := (List.nodup_cons.mp hp₁_is.support_nodup).1
      have hv_not₂ : v ∉ q₂.support := (List.nodup_cons.mp hp₂_is.support_nodup).1
      exact la_eq_of_isPath_deg_le_two hF_lin.2 q₁ hp₁_is.of_cons q₂ hp₂_is.of_cons
        hw₁_le1 hw₂_le1 h₁.symm hv_not₁ hv_not₂
