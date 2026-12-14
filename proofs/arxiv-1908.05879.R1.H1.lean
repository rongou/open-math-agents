import OMAReductions.R_arxiv_1908_05879_R1

-- Step arxiv-1908.05879.R1.H1: hypothesis H1 of reduction arxiv-1908.05879.R1
-- Credit: @dynamicwebpaige
-- Proves Conjecture 2 for every finite 3-legged spider S(a, b, c) with finite multiset dimension.
-- The unique center c₀ splits the remaining vertices into three path legs of lengths
-- a ≥ b ≥ c ≥ 1. Twin-leaf elimination on K_{1,3} forces a ≥ 2, and the 3-vertex set
-- W = {leaf₀, c₀, u₁} is proved m-resolving via the (contains-zero, max, sum) invariants
-- on 3-element distance multisets, giving |W| + diam(G) ≤ 3 + (a + b) ≤ |V| + 1.

private lemma multiset_triple_invariants {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (h : (x₁ ::ₘ y₁ ::ₘ z₁ ::ₘ 0 : Multiset ℕ) = x₂ ::ₘ y₂ ::ₘ z₂ ::ₘ 0) :
    ((x₁ = 0 ∨ y₁ = 0 ∨ z₁ = 0) ↔ (x₂ = 0 ∨ y₂ = 0 ∨ z₂ = 0)) ∧
    x₁ + y₁ + z₁ = x₂ + y₂ + z₂ ∧
    max x₁ (max y₁ z₁) = max x₂ (max y₂ z₂) := by
  have hmem : ∀ t : ℕ, (t = x₁ ∨ t = y₁ ∨ t = z₁) ↔ (t = x₂ ∨ t = y₂ ∨ t = z₂) := by
    intro t
    have ht : (t ∈ (x₁ ::ₘ y₁ ::ₘ z₁ ::ₘ 0 : Multiset ℕ)) ↔
        (t ∈ (x₂ ::ₘ y₂ ::ₘ z₂ ::ₘ 0 : Multiset ℕ)) := by
      rw [h]
    simpa [Multiset.mem_cons] using ht
  have hsum : x₁ + y₁ + z₁ = x₂ + y₂ + z₂ := by
    have hs := congrArg Multiset.sum h
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hs
    omega
  have hmax_le : ∀ k : ℕ, max x₁ (max y₁ z₁) ≤ k ↔ max x₂ (max y₂ z₂) ≤ k := by
    intro k
    constructor
    · intro hk
      have h1 : ∀ t, t = x₁ ∨ t = y₁ ∨ t = z₁ → t ≤ k := by
        intro t ht
        rcases ht with rfl | rfl | rfl <;> omega
      have hx2 : x₂ ≤ k := h1 x₂ ((hmem x₂).mpr (Or.inl rfl))
      have hy2 : y₂ ≤ k := h1 y₂ ((hmem y₂).mpr (Or.inr (Or.inl rfl)))
      have hz2 : z₂ ≤ k := h1 z₂ ((hmem z₂).mpr (Or.inr (Or.inr rfl)))
      omega
    · intro hk
      have h2 : ∀ t, t = x₂ ∨ t = y₂ ∨ t = z₂ → t ≤ k := by
        intro t ht
        rcases ht with rfl | rfl | rfl <;> omega
      have hx1 : x₁ ≤ k := h2 x₁ ((hmem x₁).mp (Or.inl rfl))
      have hy1 : y₁ ≤ k := h2 y₁ ((hmem y₁).mp (Or.inr (Or.inl rfl)))
      have hz1 : z₁ ≤ k := h2 z₁ ((hmem z₁).mp (Or.inr (Or.inr rfl)))
      omega
  refine ⟨?_, hsum, le_antisymm ((hmax_le _).mpr le_rfl) ((hmax_le _).mp le_rfl)⟩
  simpa [eq_comm] using hmem 0

theorem OMA.solution : OMA.R_arxiv_1908_05879_R1.H1 := by
  intro V _ G hT hB1 hdeg3 hM
  classical
  -- Step 1: Extract the unique center c₀ of degree 3 and all other vertices of degree ≤ 2.
  obtain ⟨c₀, hBc0⟩ := Set.ncard_eq_one.mp hB1
  have hc0_deg : G.degree c₀ = 3 := by
    have hc0_mem : c₀ ∈ {v : V | 3 ≤ (G.neighborSet v).ncard} := by
      rw [hBc0]
      simp
    have hge : 3 ≤ (G.neighborSet c₀).ncard := hc0_mem
    have hle : (G.neighborSet c₀).ncard ≤ 3 := hdeg3 c₀
    rw [OMA.R_arxiv_1908_05879_R1.degree_eq_ncard_neighborSet]
    omega
  have hother_deg : ∀ v : V, v ≠ c₀ → G.degree v ≤ 2 := by
    intro v hv
    have hv_not : v ∉ {w : V | 3 ≤ (G.neighborSet w).ncard} := by
      rw [hBc0]
      simpa using hv
    simp only [Set.mem_ofPred_eq, not_le] at hv_not
    rw [OMA.R_arxiv_1908_05879_R1.degree_eq_ncard_neighborSet]
    omega
  obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, hNw⟩ := Finset.card_eq_three.mp hc0_deg
  -- Step 2: Unique paths from c₀ and leg classification.
  let pathOf : ∀ v : V, G.Walk c₀ v := fun v => Classical.choose (hT.existsUnique_path c₀ v).exists
  have hpathOf : ∀ v : V, (pathOf v).IsPath := fun v =>
    Classical.choose_spec (hT.existsUnique_path c₀ v).exists
  have hpathOf_uniq : ∀ {v : V} {p : G.Walk c₀ v}, p.IsPath → p = pathOf v := fun {v} {p} hp =>
    (hT.existsUnique_path c₀ v).unique hp (hpathOf v)
  have hpathOf_len : ∀ v : V, (pathOf v).length = G.dist c₀ v := fun v =>
    (OMA.R_arxiv_1908_05879_R1.dist_eq_length_of_isPath hT (pathOf v) (hpathOf v)).symm
  let leg : V → V := fun v => (pathOf v).snd
  have hleg_adj : ∀ {v : V}, v ≠ c₀ → G.Adj c₀ (leg v) := fun {v} hv =>
    (pathOf v).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv.symm)
  have hleg_of_adj : ∀ {u : V}, G.Adj c₀ u → leg u = u := by
    intro u hu
    have hp : (SimpleGraph.Walk.cons hu SimpleGraph.Walk.nil).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hu SimpleGraph.Walk.nil).mpr
        ⟨SimpleGraph.Walk.IsPath.nil, by simp [hu.ne]⟩
    have heq : SimpleGraph.Walk.cons hu SimpleGraph.Walk.nil = pathOf u := hpathOf_uniq hp
    change (pathOf u).snd = u
    rw [← heq]
    rfl
  have hleg_eq_of_mem_support : ∀ {v z : V}, z ≠ c₀ → z ∈ (pathOf v).support → leg z = leg v := by
    intro v z hz_ne hz
    have htake_path : ((pathOf v).takeUntil z hz).IsPath := (hpathOf v).takeUntil hz
    have htake_eq : (pathOf v).takeUntil z hz = pathOf z := hpathOf_uniq htake_path
    change (pathOf z).snd = (pathOf v).snd
    rw [← htake_eq]
    have hsnd_take : ∀ {w : V} (p : G.Walk c₀ w) (hzp : z ∈ p.support),
        (p.takeUntil z hzp).snd = p.snd := by
      intro w p hzp
      cases p with
      | nil =>
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hzp
          exact False.elim (hz_ne hzp)
      | @cons _ b _ hadj rest =>
          have hrest : z ∈ rest.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzp
            rcases hzp with rfl | hr
            · exact False.elim (hz_ne rfl)
            · exact hr
          rw [SimpleGraph.Walk.takeUntil_cons hrest hz_ne.symm hadj]
          simp
    exact hsnd_take (pathOf v) hz
  have hleg_parent : ∀ {v u' : V}, G.Adj u' v → G.dist c₀ u' + 1 = G.dist c₀ v →
      u' ≠ c₀ → leg u' = leg v := by
    intro v u' hu'v hdu' hu'ne
    have hv_not : v ∉ (pathOf u').support := by
      intro hv
      have hle : G.dist c₀ v ≤ ((pathOf u').takeUntil v hv).length := SimpleGraph.dist_le _
      have hlt : ((pathOf u').takeUntil v hv).length ≤ (pathOf u').length :=
        SimpleGraph.Walk.length_takeUntil_le_length (pathOf u') hv
      rw [hpathOf_len u'] at hlt
      omega
    have hcat : ((pathOf u').concat hu'v).IsPath := (hpathOf u').concat hv_not hu'v
    have hpeq : (pathOf u').concat hu'v = pathOf v := hpathOf_uniq hcat
    have hu'_mem : u' ∈ (pathOf v).support := by
      rw [← hpeq]
      exact SimpleGraph.Walk.support_subset_support_concat (pathOf u') hu'v
        (pathOf u').end_mem_support
    exact hleg_eq_of_mem_support hu'ne hu'_mem
  -- Step 3: Injectivity of G.dist c₀ on each leg.
  have hsame_leg_inj : ∀ k : ℕ, ∀ x y : V, x ≠ c₀ → y ≠ c₀ → leg x = leg y →
      G.dist c₀ x = k → G.dist c₀ y = k → x = y := by
    intro k
    induction k with
    | zero =>
        intro x _ hx _ _ hdx _
        exact False.elim (hx (hT.connected.dist_eq_zero_iff.mp hdx).symm)
    | succ m ih =>
        cases m with
        | zero =>
            intro x y _ _ hleg hdx hdy
            have hax : G.Adj c₀ x := SimpleGraph.dist_eq_one_iff_adj.mp hdx
            have hay : G.Adj c₀ y := SimpleGraph.dist_eq_one_iff_adj.mp hdy
            rw [← hleg_of_adj hax, ← hleg_of_adj hay, hleg]
        | succ m =>
            intro x y _ _ hleg hdx hdy
            obtain ⟨x', hx'x, hdx'⟩ := OMA.R_arxiv_1908_05879_R1.exists_adj_dist_eq_pred hT hdx
            obtain ⟨y', hy'y, hdy'⟩ := OMA.R_arxiv_1908_05879_R1.exists_adj_dist_eq_pred hT hdy
            have hx'ne : x' ≠ c₀ := by
              intro h
              rw [h] at hdx'
              simp at hdx'
            have hy'ne : y' ≠ c₀ := by
              intro h
              rw [h] at hdy'
              simp at hdy'
            have hleg' : leg x' = leg y' := by
              rw [hleg_parent hx'x (by omega) hx'ne, hleg_parent hy'y (by omega) hy'ne, hleg]
            have hx'y' : x' = y' := ih x' y' hx'ne hy'ne hleg' hdx' hdy'
            subst hx'y'
            obtain ⟨x'', hx''x', hdx''⟩ := OMA.R_arxiv_1908_05879_R1.exists_adj_dist_eq_pred hT hdx'
            by_contra hxy
            have hx_ne : x ≠ x'' := by
              intro h
              rw [h] at hdx
              omega
            have hy_ne : y ≠ x'' := by
              intro h
              rw [h] at hdy
              omega
            have hsub : ({x'', x, y} : Finset V) ⊆ G.neighborFinset x' := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl | rfl
              · exact hx''x'.symm
              · exact hx'x
              · exact hy'y
            have hcard3 : ({x'', x, y} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hxy]
              · simp [hx_ne.symm, hy_ne.symm]
            have hle : ({x'', x, y} : Finset V).card ≤ G.degree x' := by
              rw [SimpleGraph.degree]
              exact Finset.card_le_card hsub
            have hdeg_x' : G.degree x' ≤ 2 := hother_deg x' hx'ne
            omega
  -- Step 4: Leg Finsets, exact distance images, and sorting of the three leg lengths.
  let L : V → Finset V := fun u => Finset.univ.filter (fun v => v ≠ c₀ ∧ leg v = u)
  have hL_image : ∀ u : V, G.Adj c₀ u →
      (L u).image (G.dist c₀) = Finset.Icc 1 (L u).card := by
    intro u hu
    have hu_mem : u ∈ L u := by
      simp [L, hu.ne.symm, hleg_of_adj hu]
    let S : Finset ℕ := (L u).image (G.dist c₀)
    have hS_ne : S.Nonempty := ⟨G.dist c₀ u, Finset.mem_image_of_mem _ hu_mem⟩
    have hS_pos : ∀ t ∈ S, 1 ≤ t := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨v, hv, rfl⟩
      have hv_ne : v ≠ c₀ := (Finset.mem_filter.mp hv).2.1
      have hpos : 0 < G.dist c₀ v := hT.connected.pos_dist_of_ne hv_ne.symm
      omega
    have hS_down : ∀ k : ℕ, 1 ≤ k → k + 1 ∈ S → k ∈ S := by
      intro k hk hk1
      rcases Finset.mem_image.mp hk1 with ⟨v, hv, hdv⟩
      have hv_leg : leg v = u := (Finset.mem_filter.mp hv).2.2
      obtain ⟨v', hv'v, hdv'⟩ := OMA.R_arxiv_1908_05879_R1.exists_adj_dist_eq_pred hT hdv
      have hv'ne : v' ≠ c₀ := by
        intro h
        rw [h] at hdv'
        simp at hdv'
        omega
      have hv'leg : leg v' = u := by
        rw [hleg_parent hv'v (by omega) hv'ne, hv_leg]
      have hv'mem : v' ∈ L u := by
        simp [L, hv'ne, hv'leg]
      exact Finset.mem_image.mpr ⟨v', hv'mem, hdv'⟩
    let M : ℕ := S.max' hS_ne
    have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
    have hdown_all : ∀ d : ℕ, ∀ t : ℕ, 1 ≤ t → t + d = M → t ∈ S := by
      intro d
      induction d with
      | zero =>
          intro t _ ht
          have htM : t = M := by omega
          rw [htM]
          exact hM_mem
      | succ d ih =>
          intro t ht htd
          have ht1 : t + 1 ∈ S := ih (t + 1) (by omega) (by omega)
          exact hS_down t ht ht1
    have hS_eq_Icc : S = Finset.Icc 1 M := by
      ext t
      simp only [Finset.mem_Icc]
      constructor
      · intro ht
        exact ⟨hS_pos t ht, Finset.le_max' S t ht⟩
      · rintro ⟨ht1, htM⟩
        exact hdown_all (M - t) t ht1 (by omega)
    have hS_card : S.card = (L u).card := by
      refine Finset.card_image_of_injOn ?_
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact hsame_leg_inj (G.dist c₀ x) x y hx'.1 hy'.1 (hx'.2.trans hy'.2.symm) rfl hxy.symm
    have hM_eq : M = (L u).card := by
      have hc := congrArg Finset.card hS_eq_Icc
      rw [hS_card, Nat.card_Icc] at hc
      omega
    rw [← hM_eq]
    exact hS_eq_Icc
  have hsort : ∃ u₀ u₁ u₂ : V, u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      G.neighborFinset c₀ = {u₀, u₁, u₂} ∧
      (L u₂).card ≤ (L u₁).card ∧ (L u₁).card ≤ (L u₀).card := by
    by_cases h01 : (L w₀).card ≤ (L w₁).card
    · by_cases h12 : (L w₁).card ≤ (L w₂).card
      · refine ⟨w₂, w₁, w₀, hw12.symm, hw02.symm, hw01.symm, ?_, h01, h12⟩
        rw [hNw]; ext x; simp; tauto
      · by_cases h02 : (L w₀).card ≤ (L w₂).card
        · refine ⟨w₁, w₂, w₀, hw12, hw01.symm, hw02.symm, ?_, h02, by omega⟩
          rw [hNw]; ext x; simp; tauto
        · refine ⟨w₁, w₀, w₂, hw01.symm, hw12, hw02, ?_, by omega, h01⟩
          rw [hNw]; ext x; simp; tauto
    · by_cases h02 : (L w₀).card ≤ (L w₂).card
      · refine ⟨w₂, w₀, w₁, hw02.symm, hw12.symm, hw01, ?_, by omega, h02⟩
        rw [hNw]; ext x; simp; tauto
      · by_cases h12 : (L w₁).card ≤ (L w₂).card
        · refine ⟨w₀, w₂, w₁, hw02, hw01, hw12.symm, ?_, h12, by omega⟩
          rw [hNw]; ext x; simp; tauto
        · refine ⟨w₀, w₁, w₂, hw01, hw02, hw12, hNw, by omega, by omega⟩
  obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hNu, hcard_21, hcard_10⟩ := hsort
  have hu0_adj : G.Adj c₀ u₀ := by
    rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hu1_adj : G.Adj c₀ u₁ := by
    rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hu2_adj : G.Adj c₀ u₂ := by
    rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  let a : ℕ := (L u₀).card
  let b : ℕ := (L u₁).card
  let c : ℕ := (L u₂).card
  have hc_pos : 1 ≤ c := by
    have hu2_mem : u₂ ∈ L u₂ := by simp [L, hu2_adj.ne.symm, hleg_of_adj hu2_adj]
    exact Finset.card_pos.mpr ⟨u₂, hu2_mem⟩
  have hleg_cases : ∀ v : V, v ≠ c₀ → leg v = u₀ ∨ leg v = u₁ ∨ leg v = u₂ := by
    intro v hv
    have hmem : leg v ∈ G.neighborFinset c₀ := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hleg_adj hv
    rw [hNu] at hmem
    simpa using hmem
  have hdist_le_leg : ∀ (u v : V), G.Adj c₀ u → v ∈ L u →
      1 ≤ G.dist c₀ v ∧ G.dist c₀ v ≤ (L u).card := by
    intro u v hu hv
    have hmem : G.dist c₀ v ∈ Finset.Icc 1 (L u).card := by
      rw [← hL_image u hu]
      exact Finset.mem_image_of_mem _ hv
    exact Finset.mem_Icc.mp hmem
  have hcard_V : Fintype.card V = 1 + a + b + c := by
    have huniv : (Finset.univ : Finset V) = insert c₀ (L u₀ ∪ (L u₁ ∪ L u₂)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff, L,
        Finset.mem_filter, true_and]
      by_cases hv : v = c₀
      · exact Or.inl hv
      · right
        rcases hleg_cases v hv with h | h | h
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr (Or.inl ⟨hv, h⟩)
        · exact Or.inr (Or.inr ⟨hv, h⟩)
    have hc0_not : c₀ ∉ L u₀ ∪ (L u₁ ∪ L u₂) := by
      simp [L]
    have hdisj12 : Disjoint (L u₁) (L u₂) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : leg v = u₁ := (Finset.mem_filter.mp hv1).2.2
      have h2 : leg v = u₂ := (Finset.mem_filter.mp hv2).2.2
      exact hu12 (h1.symm.trans h2)
    have hdisj012 : Disjoint (L u₀) (L u₁ ∪ L u₂) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv12
      have h0 : leg v = u₀ := (Finset.mem_filter.mp hv0).2.2
      rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact hu01 (h0.symm.trans (Finset.mem_filter.mp hv1).2.2)
      · exact hu02 (h0.symm.trans (Finset.mem_filter.mp hv2).2.2)
    have hc_eq : (Finset.univ : Finset V).card = 1 + a + b + c := by
      rw [huniv, Finset.card_insert_of_notMem hc0_not, Finset.card_union_of_disjoint hdisj012,
        Finset.card_union_of_disjoint hdisj12]
      dsimp only [a, b, c]
      omega
    simpa [Finset.card_univ] using hc_eq
  -- Step 5: Exact distance formulas on the spider.
  have hdist_diff_leg : ∀ {x y : V}, x ≠ c₀ → y ≠ c₀ → leg x ≠ leg y →
      G.dist x y = G.dist c₀ x + G.dist c₀ y := by
    intro x y hx hy hleg
    let w : G.Walk x y := (pathOf x).reverse.append (pathOf y)
    have hw_path : w.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨(hpathOf x).reverse.support_nodup,
        (hpathOf y).support_nodup.tail, ?_⟩
      intro z hzx z' hzy hzz'
      rw [← hzz'] at hzy
      have hpy_supp : c₀ :: (pathOf y).support.tail = (pathOf y).support :=
        SimpleGraph.Walk.cons_tail_support (pathOf y)
      have hc0_not_tail : c₀ ∉ (pathOf y).support.tail := by
        have hnd := (hpathOf y).support_nodup
        rw [← hpy_supp, List.nodup_cons] at hnd
        exact hnd.1
      have hz_ne : z ≠ c₀ := fun h => hc0_not_tail (h ▸ hzy)
      have hz_y : z ∈ (pathOf y).support := by
        rw [← hpy_supp]
        exact List.mem_cons_of_mem c₀ hzy
      have hz_x : z ∈ (pathOf x).support := by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzx
        exact hzx
      have hlx : leg z = leg x := hleg_eq_of_mem_support hz_ne hz_x
      have hly : leg z = leg y := hleg_eq_of_mem_support hz_ne hz_y
      exact hleg (hlx.symm.trans hly)
    rw [OMA.R_arxiv_1908_05879_R1.dist_eq_length_of_isPath hT w hw_path]
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hpathOf_len]
  have hdist_same_leg_le : ∀ {x y : V}, x ≠ c₀ → y ≠ c₀ → leg x = leg y →
      G.dist c₀ x ≤ G.dist c₀ y → G.dist x y = G.dist c₀ y - G.dist c₀ x := by
    intro x y hx hy hleg hle
    let k : ℕ := G.dist c₀ x
    have hk_le : k ≤ (pathOf y).length := by
      rw [hpathOf_len y]
      exact hle
    let z : V := (pathOf y).getVert k
    have hp_take : ((pathOf y).take k).IsPath := (hpathOf y).take k
    have hdz : G.dist c₀ z = k := by
      rw [OMA.R_arxiv_1908_05879_R1.dist_eq_length_of_isPath hT ((pathOf y).take k) hp_take,
        SimpleGraph.Walk.take_length, Nat.min_eq_left hk_le]
    have hk_pos : 0 < k := hT.connected.pos_dist_of_ne hx.symm
    have hz_ne : z ≠ c₀ := by
      intro h
      rw [h] at hdz
      simp at hdz
      omega
    have hz_supp : z ∈ (pathOf y).support := SimpleGraph.Walk.getVert_mem_support (pathOf y) k
    have hz_leg : leg z = leg y := hleg_eq_of_mem_support hz_ne hz_supp
    have hzx : z = x := hsame_leg_inj k z x hz_ne hx (hz_leg.trans hleg.symm) hdz rfl
    have hp_drop : ((pathOf y).drop k).IsPath := (hpathOf y).drop k
    have hdist_zy : G.dist z y = (pathOf y).length - k := by
      rw [OMA.R_arxiv_1908_05879_R1.dist_eq_length_of_isPath hT ((pathOf y).drop k) hp_drop,
        SimpleGraph.Walk.drop_length]
    rw [hzx, hpathOf_len y] at hdist_zy
    exact hdist_zy
  -- Step 6: Diameter upper bound G.diam ≤ a + b.
  have hdiam_le : G.diam ≤ a + b := by
    have hed : G.ediam ≤ (a + b : ℕ) := by
      refine SimpleGraph.ediam_le_of_edist_le (fun x y => ?_)
      rw [← (hT.connected x y).coe_dist_eq_edist]
      have hxy : G.dist x y ≤ a + b := by
        by_cases hx : x = c₀
        · rw [hx]
          by_cases hy : y = c₀
          · rw [hy]; simp
          · rcases hleg_cases y hy with hly | hly | hly
            · have := (hdist_le_leg u₀ y hu0_adj (by simp [L, hy, hly])).2; dsimp only [a]; omega
            · have := (hdist_le_leg u₁ y hu1_adj (by simp [L, hy, hly])).2; dsimp only [a, b]; omega
            · have := (hdist_le_leg u₂ y hu2_adj (by simp [L, hy, hly])).2
              dsimp only [a, b, c]; omega
        · by_cases hy : y = c₀
          · rw [hy, SimpleGraph.dist_comm]
            rcases hleg_cases x hx with hlx | hlx | hlx
            · have := (hdist_le_leg u₀ x hu0_adj (by simp [L, hx, hlx])).2; dsimp only [a]; omega
            · have := (hdist_le_leg u₁ x hu1_adj (by simp [L, hx, hlx])).2; dsimp only [a, b]; omega
            · have := (hdist_le_leg u₂ x hu2_adj (by simp [L, hx, hlx])).2
              dsimp only [a, b, c]; omega
          · by_cases hleg : leg x = leg y
            · have hbound : G.dist c₀ x ≤ a ∧ G.dist c₀ y ≤ a := by
                constructor
                · rcases hleg_cases x hx with hlx | hlx | hlx
                  · exact (hdist_le_leg u₀ x hu0_adj (by simp [L, hx, hlx])).2
                  · exact le_trans (hdist_le_leg u₁ x hu1_adj (by simp [L, hx, hlx])).2 hcard_10
                  · exact le_trans (hdist_le_leg u₂ x hu2_adj (by simp [L, hx, hlx])).2
                      (le_trans hcard_21 hcard_10)
                · rcases hleg_cases y hy with hly | hly | hly
                  · exact (hdist_le_leg u₀ y hu0_adj (by simp [L, hy, hly])).2
                  · exact le_trans (hdist_le_leg u₁ y hu1_adj (by simp [L, hy, hly])).2 hcard_10
                  · exact le_trans (hdist_le_leg u₂ y hu2_adj (by simp [L, hy, hly])).2
                      (le_trans hcard_21 hcard_10)
              by_cases hle : G.dist c₀ x ≤ G.dist c₀ y
              · rw [hdist_same_leg_le hx hy hleg hle]; omega
              · rw [SimpleGraph.dist_comm, hdist_same_leg_le hy hx hleg.symm (by omega)]; omega
            · rw [hdist_diff_leg hx hy hleg]
              rcases hleg_cases x hx with hlx | hlx | hlx <;>
                rcases hleg_cases y hy with hly | hly | hly
              · exact False.elim (hleg (hlx.trans hly.symm))
              · have := (hdist_le_leg u₀ x hu0_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₁ y hu1_adj (by simp [L, hy, hly])).2
                dsimp only [a, b]; omega
              · have := (hdist_le_leg u₀ x hu0_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₂ y hu2_adj (by simp [L, hy, hly])).2
                dsimp only [a, b, c]; omega
              · have := (hdist_le_leg u₁ x hu1_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₀ y hu0_adj (by simp [L, hy, hly])).2
                dsimp only [a, b]; omega
              · exact False.elim (hleg (hlx.trans hly.symm))
              · have := (hdist_le_leg u₁ x hu1_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₂ y hu2_adj (by simp [L, hy, hly])).2
                dsimp only [a, b, c]; omega
              · have := (hdist_le_leg u₂ x hu2_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₀ y hu0_adj (by simp [L, hy, hly])).2
                dsimp only [a, b, c]; omega
              · have := (hdist_le_leg u₂ x hu2_adj (by simp [L, hx, hlx])).2
                have := (hdist_le_leg u₁ y hu1_adj (by simp [L, hy, hly])).2
                dsimp only [a, b, c]; omega
              · exact False.elim (hleg (hlx.trans hly.symm))
      exact_mod_cast hxy
    exact ENat.toNat_le_of_le_natCast hed
  -- Step 7: Twin-leaf elimination on K_{1,3}: prove 2 ≤ a.
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by dsimp only [a, b, c] at *; omega
    have hb1 : b = 1 := by dsimp only [a, b, c] at *; omega
    have hc1 : c = 1 := by dsimp only [a, b, c] at *; omega
    have hall_verts : ∀ v : V, v = c₀ ∨ v = u₀ ∨ v = u₁ ∨ v = u₂ := by
      intro v
      by_cases hv : v = c₀
      · exact Or.inl hv
      · right
        rcases hleg_cases v hv with h | h | h
        · left
          have hdv : G.dist c₀ v = 1 := by
            have h12 := hdist_le_leg u₀ v hu0_adj (by simp [L, hv, h])
            dsimp only [a] at ha1; omega
          exact hsame_leg_inj 1 v u₀ hv hu0_adj.ne.symm (h.trans (hleg_of_adj hu0_adj).symm) hdv
            (SimpleGraph.dist_eq_one_iff_adj.mpr hu0_adj)
        · right; left
          have hdv : G.dist c₀ v = 1 := by
            have h12 := hdist_le_leg u₁ v hu1_adj (by simp [L, hv, h])
            dsimp only [b] at hb1; omega
          exact hsame_leg_inj 1 v u₁ hv hu1_adj.ne.symm (h.trans (hleg_of_adj hu1_adj).symm) hdv
            (SimpleGraph.dist_eq_one_iff_adj.mpr hu1_adj)
        · right; right
          have hdv : G.dist c₀ v = 1 := by
            have h12 := hdist_le_leg u₂ v hu2_adj (by simp [L, hv, h])
            dsimp only [c] at hc1; omega
          exact hsame_leg_inj 1 v u₂ hv hu2_adj.ne.symm (h.trans (hleg_of_adj hu2_adj).symm) hdv
            (SimpleGraph.dist_eq_one_iff_adj.mpr hu2_adj)
    have htwin_dist : ∀ x y : V, G.Adj c₀ x → G.Adj c₀ y → x ≠ y →
        G.dist x y = 2 := by
      intro x y hx hy hxy
      rw [hdist_diff_leg hx.ne.symm hy.ne.symm]
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hx, SimpleGraph.dist_eq_one_iff_adj.mpr hy]
      · rw [hleg_of_adj hx, hleg_of_adj hy]
        exact hxy
    obtain ⟨W, hW⟩ := hM
    have hpair : ∃ x y : V, G.Adj c₀ x ∧ G.Adj c₀ y ∧ x ≠ y ∧ (x ∈ W ↔ y ∈ W) := by
      by_cases h0 : u₀ ∈ W
      · by_cases h1 : u₁ ∈ W
        · exact ⟨u₀, u₁, hu0_adj, hu1_adj, hu01, by simp [h0, h1]⟩
        · by_cases h2 : u₂ ∈ W
          · exact ⟨u₀, u₂, hu0_adj, hu2_adj, hu02, by simp [h0, h2]⟩
          · exact ⟨u₁, u₂, hu1_adj, hu2_adj, hu12, by simp [h1, h2]⟩
      · by_cases h1 : u₁ ∈ W
        · by_cases h2 : u₂ ∈ W
          · exact ⟨u₁, u₂, hu1_adj, hu2_adj, hu12, by simp [h1, h2]⟩
          · exact ⟨u₀, u₂, hu0_adj, hu2_adj, hu02, by simp [h0, h2]⟩
        · exact ⟨u₀, u₁, hu0_adj, hu1_adj, hu01, by simp [h0, h1]⟩
    obtain ⟨x, y, hx, hy, hxy, hmem_iff⟩ := hpair
    have hdist_other : ∀ w : V, w ≠ x → w ≠ y → G.dist x w = G.dist y w := by
      intro w hwx hwy
      rcases hall_verts w with hw | hw | hw | hw
      · rw [hw, SimpleGraph.dist_comm (u := x) (v := c₀), SimpleGraph.dist_comm (u := y) (v := c₀),
          SimpleGraph.dist_eq_one_iff_adj.mpr hx, SimpleGraph.dist_eq_one_iff_adj.mpr hy]
      · rw [hw, htwin_dist x u₀ hx hu0_adj (hw ▸ hwx).symm,
          htwin_dist y u₀ hy hu0_adj (hw ▸ hwy).symm]
      · rw [hw, htwin_dist x u₁ hx hu1_adj (hw ▸ hwx).symm,
          htwin_dist y u₁ hy hu1_adj (hw ▸ hwy).symm]
      · rw [hw, htwin_dist x u₂ hx hu2_adj (hw ▸ hwx).symm,
          htwin_dist y u₂ hy hu2_adj (hw ▸ hwy).symm]
    by_cases hxW : x ∈ W
    · have hyW : y ∈ W := hmem_iff.mp hxW
      let W' : Finset V := (W.erase x).erase y
      have hx_not : x ∉ W' := by simp [W']
      have hy_not : y ∉ W' := by simp [W']
      have hW_eq : W = insert x (insert y W') := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase, W']
        by_cases hzx : z = x
        · subst hzx; simp [hxW]
        · by_cases hzy : z = y
          · subst hzy; simp [hyW]
          · simp [hzx, hzy]
      have hmap_W' : W'.val.map (fun w => G.dist x w) = W'.val.map (fun w => G.dist y w) := by
        refine Multiset.map_congr rfl (fun w hw => ?_)
        have hw' : w ∈ W' := hw
        exact hdist_other w (fun h => hx_not (h ▸ hw')) (fun h => hy_not (h ▸ hw'))
      have hcoll : W.val.map (fun w => G.dist x w) = W.val.map (fun w => G.dist y w) := by
        rw [hW_eq]
        have hx_not' : x ∉ insert y W' := by simp [hxy, hx_not]
        rw [Finset.insert_val_of_notMem hx_not', Finset.insert_val_of_notMem hy_not]
        simp only [Multiset.map_cons, hmap_W', SimpleGraph.dist_self]
        rw [htwin_dist x y hx hy hxy, htwin_dist y x hy hx hxy.symm, Multiset.cons_swap]
      exact hW x y hxy hcoll
    · have hyW : y ∉ W := mt hmem_iff.mpr hxW
      have hcoll : W.val.map (fun w => G.dist x w) = W.val.map (fun w => G.dist y w) := by
        refine Multiset.map_congr rfl (fun w hw => ?_)
        have hw' : w ∈ W := hw
        exact hdist_other w (fun h => hxW (h ▸ hw')) (fun h => hyW (h ▸ hw'))
      exact hW x y hxy hcoll
  -- Step 8: Construct the universal 3-vertex m-resolving set W = {leaf₀, c₀, u₁}.
  have ha_mem : a ∈ (L u₀).image (G.dist c₀) := by
    rw [hL_image u₀ hu0_adj]
    simp only [Finset.mem_Icc]
    dsimp only [a]
    omega
  obtain ⟨leaf₀, hleaf₀_L, hleaf₀_dist⟩ := Finset.mem_image.mp ha_mem
  have hleaf₀_ne : leaf₀ ≠ c₀ := (Finset.mem_filter.mp hleaf₀_L).2.1
  have hleaf₀_leg : leg leaf₀ = u₀ := (Finset.mem_filter.mp hleaf₀_L).2.2
  have hu1_ne : u₁ ≠ c₀ := hu1_adj.ne.symm
  have hu1_leg : leg u₁ = u₁ := hleg_of_adj hu1_adj
  have hu1_dist : G.dist c₀ u₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu1_adj
  have hleaf₀_ne_u1 : leaf₀ ≠ u₁ := by
    intro h
    rw [h] at hleaf₀_leg
    exact hu01 (hleaf₀_leg.symm.trans hu1_leg)
  let W : Finset V := {leaf₀, c₀, u₁}
  have hW_val : W.val = leaf₀ ::ₘ c₀ ::ₘ u₁ ::ₘ 0 := by
    dsimp only [W]
    rw [Finset.insert_val_of_notMem (by simp [hleaf₀_ne, hleaf₀_ne_u1]),
      Finset.insert_val_of_notMem (by simp [hu1_ne.symm])]
    rfl
  have hW_card : W.card = 3 := by
    dsimp only [W]
    rw [Finset.card_insert_of_notMem (by simp [hleaf₀_ne, hleaf₀_ne_u1]),
      Finset.card_insert_of_notMem (by simp [hu1_ne.symm]), Finset.card_singleton]
  have hW_map : ∀ v : V,
      W.val.map (fun w => G.dist v w) = G.dist v leaf₀ ::ₘ G.dist v c₀ ::ₘ G.dist v u₁ ::ₘ 0 := by
    intro v
    rw [hW_val]
    rfl
  -- Compute exact distance triples (dist v leaf₀, dist v c₀, dist v u₁) on all 6 classes.
  have htriple_c0 : G.dist c₀ leaf₀ = a ∧ G.dist c₀ c₀ = 0 ∧ G.dist c₀ u₁ = 1 :=
    ⟨hleaf₀_dist, SimpleGraph.dist_self, hu1_dist⟩
  have htriple_u1 : G.dist u₁ leaf₀ = a + 1 ∧ G.dist u₁ c₀ = 1 ∧ G.dist u₁ u₁ = 0 := by
    have h1 : G.dist u₁ leaf₀ = a + 1 := by
      rw [hdist_diff_leg hu1_ne hleaf₀_ne (by rw [hu1_leg, hleaf₀_leg]; exact hu01.symm),
        hu1_dist, hleaf₀_dist]
      omega
    have h2 : G.dist u₁ c₀ = 1 := by rw [SimpleGraph.dist_comm, hu1_dist]
    exact ⟨h1, h2, SimpleGraph.dist_self⟩
  have htriple_leaf0 : G.dist leaf₀ leaf₀ = 0 ∧ G.dist leaf₀ c₀ = a ∧ G.dist leaf₀ u₁ = a + 1 := by
    have h1 : G.dist leaf₀ c₀ = a := by rw [SimpleGraph.dist_comm, hleaf₀_dist]
    have h2 : G.dist leaf₀ u₁ = a + 1 := by
      rw [hdist_diff_leg hleaf₀_ne hu1_ne (by rw [hleaf₀_leg, hu1_leg]; exact hu01),
        hleaf₀_dist, hu1_dist]
    exact ⟨SimpleGraph.dist_self, h1, h2⟩
  have htriple_L0 : ∀ v : V, v ∈ L u₀ → v ≠ leaf₀ →
      1 ≤ G.dist c₀ v ∧ G.dist c₀ v ≤ a - 1 ∧
      G.dist v leaf₀ = a - G.dist c₀ v ∧ G.dist v c₀ = G.dist c₀ v ∧
      G.dist v u₁ = G.dist c₀ v + 1 := by
    intro v hv hv_ne
    have hv_ne_c0 : v ≠ c₀ := (Finset.mem_filter.mp hv).2.1
    have hv_leg : leg v = u₀ := (Finset.mem_filter.mp hv).2.2
    have h12 := hdist_le_leg u₀ v hu0_adj hv
    have hlt : G.dist c₀ v ≠ a := by
      intro heq
      exact hv_ne (hsame_leg_inj a v leaf₀ hv_ne_c0 hleaf₀_ne
        (hv_leg.trans hleaf₀_leg.symm) heq hleaf₀_dist)
    have hd_leaf : G.dist v leaf₀ = a - G.dist c₀ v := by
      rw [hdist_same_leg_le hv_ne_c0 hleaf₀_ne (hv_leg.trans hleaf₀_leg.symm)
        (by rw [hleaf₀_dist]; exact h12.2), hleaf₀_dist]
    have hd_u1 : G.dist v u₁ = G.dist c₀ v + 1 := by
      rw [hdist_diff_leg hv_ne_c0 hu1_ne (by rw [hv_leg, hu1_leg]; exact hu01), hu1_dist]
    refine ⟨h12.1, ?_, hd_leaf, SimpleGraph.dist_comm (u := v) (v := c₀), hd_u1⟩
    dsimp only [a] at hlt h12 ⊢
    omega
  have htriple_L1 : ∀ v : V, v ∈ L u₁ → v ≠ u₁ →
      2 ≤ G.dist c₀ v ∧
      G.dist v leaf₀ = a + G.dist c₀ v ∧ G.dist v c₀ = G.dist c₀ v ∧
      G.dist v u₁ = G.dist c₀ v - 1 := by
    intro v hv hv_ne
    have hv_ne_c0 : v ≠ c₀ := (Finset.mem_filter.mp hv).2.1
    have hv_leg : leg v = u₁ := (Finset.mem_filter.mp hv).2.2
    have h12 := hdist_le_leg u₁ v hu1_adj hv
    have hne1 : G.dist c₀ v ≠ 1 := by
      intro heq
      exact hv_ne (hsame_leg_inj 1 v u₁ hv_ne_c0 hu1_ne
        (hv_leg.trans hu1_leg.symm) heq hu1_dist)
    have hd_leaf : G.dist v leaf₀ = a + G.dist c₀ v := by
      rw [hdist_diff_leg hv_ne_c0 hleaf₀_ne (by rw [hv_leg, hleaf₀_leg]; exact hu01.symm),
        hleaf₀_dist]
      omega
    have hd_u1 : G.dist v u₁ = G.dist c₀ v - 1 := by
      rw [SimpleGraph.dist_comm, hdist_same_leg_le hu1_ne hv_ne_c0 (hu1_leg.trans hv_leg.symm)
        (by rw [hu1_dist]; exact h12.1), hu1_dist]
    exact ⟨by omega, hd_leaf, SimpleGraph.dist_comm (u := v) (v := c₀), hd_u1⟩
  have htriple_L2 : ∀ v : V, v ∈ L u₂ →
      1 ≤ G.dist c₀ v ∧
      G.dist v leaf₀ = a + G.dist c₀ v ∧ G.dist v c₀ = G.dist c₀ v ∧
      G.dist v u₁ = G.dist c₀ v + 1 := by
    intro v hv
    have hv_ne_c0 : v ≠ c₀ := (Finset.mem_filter.mp hv).2.1
    have hv_leg : leg v = u₂ := (Finset.mem_filter.mp hv).2.2
    have h12 := hdist_le_leg u₂ v hu2_adj hv
    have hd_leaf : G.dist v leaf₀ = a + G.dist c₀ v := by
      rw [hdist_diff_leg hv_ne_c0 hleaf₀_ne (by rw [hv_leg, hleaf₀_leg]; exact hu02.symm),
        hleaf₀_dist]
      omega
    have hd_u1 : G.dist v u₁ = G.dist c₀ v + 1 := by
      rw [hdist_diff_leg hv_ne_c0 hu1_ne (by rw [hv_leg, hu1_leg]; exact hu12.symm), hu1_dist]
    exact ⟨h12.1, hd_leaf, SimpleGraph.dist_comm (u := v) (v := c₀), hd_u1⟩
  -- Prove W is m-resolving.
  have hW_res : OMA.S_arxiv_1908_05879.IsMResolving G W := by
    intro x y hxy hmap
    rw [hW_map x, hW_map y] at hmap
    obtain ⟨hzero, hsum, hmax⟩ := multiset_triple_invariants hmap
    have hclass : ∀ v : V,
        v = c₀ ∨ v = u₁ ∨ v = leaf₀ ∨
        (v ∈ L u₀ ∧ v ≠ leaf₀) ∨ (v ∈ L u₁ ∧ v ≠ u₁) ∨ v ∈ L u₂ := by
      intro v
      by_cases hvc : v = c₀
      · exact Or.inl hvc
      · rcases hleg_cases v hvc with hl | hl | hl
        · by_cases hvl : v = leaf₀
          · exact Or.inr (Or.inr (Or.inl hvl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [L, hvc, hl], hvl⟩)))
        · by_cases hvu : v = u₁
          · exact Or.inr (Or.inl hvu)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [L, hvc, hl], hvu⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [L, hvc, hl])))))
    have hno_zero_out : ∀ v : V,
        ((v ∈ L u₀ ∧ v ≠ leaf₀) ∨ (v ∈ L u₁ ∧ v ≠ u₁) ∨ v ∈ L u₂) →
        ¬ (G.dist v leaf₀ = 0 ∨ G.dist v c₀ = 0 ∨ G.dist v u₁ = 0) := by
      intro v hv
      rcases hv with ⟨hL0, hne⟩ | ⟨hL1, hne⟩ | hL2
      · obtain ⟨h1, h2, hf, hc, hu⟩ := htriple_L0 v hL0 hne
        rw [hf, hc, hu]; omega
      · obtain ⟨h1, hf, hc, hu⟩ := htriple_L1 v hL1 hne
        rw [hf, hc, hu]; omega
      · obtain ⟨h1, hf, hc, hu⟩ := htriple_L2 v hL2
        rw [hf, hc, hu]; omega
    have hzero_in : ∀ v : V, (v = c₀ ∨ v = u₁ ∨ v = leaf₀) →
        (G.dist v leaf₀ = 0 ∨ G.dist v c₀ = 0 ∨ G.dist v u₁ = 0) := by
      intro v hv
      rcases hv with h | h | h
      · rw [h]; exact Or.inr (Or.inl SimpleGraph.dist_self)
      · rw [h]; exact Or.inr (Or.inr SimpleGraph.dist_self)
      · rw [h]; exact Or.inl SimpleGraph.dist_self
    rcases hclass x with hx | hx | hx | ⟨hx0, hxne⟩ | ⟨hx1, hxne⟩ | hx2 <;>
      rcases hclass y with hy | hy | hy | ⟨hy0, hyne⟩ | ⟨hy1, hyne⟩ | hy2
    · exact hxy (hx.trans hy.symm)
    · rw [hx, hy] at hsum
      omega
    · rw [hx, hy] at hsum
      omega
    · exact hno_zero_out y (Or.inl ⟨hy0, hyne⟩) (hzero.mp (hzero_in x (Or.inl hx)))
    · exact hno_zero_out y (Or.inr (Or.inl ⟨hy1, hyne⟩)) (hzero.mp (hzero_in x (Or.inl hx)))
    · exact hno_zero_out y (Or.inr (Or.inr hy2)) (hzero.mp (hzero_in x (Or.inl hx)))
    · rw [hx, hy] at hsum
      omega
    · exact hxy (hx.trans hy.symm)
    · rw [hx, hy] at hsum
      omega
    · exact hno_zero_out y (Or.inl ⟨hy0, hyne⟩) (hzero.mp (hzero_in x (Or.inr (Or.inl hx))))
    · exact hno_zero_out y (Or.inr (Or.inl ⟨hy1, hyne⟩))
        (hzero.mp (hzero_in x (Or.inr (Or.inl hx))))
    · exact hno_zero_out y (Or.inr (Or.inr hy2)) (hzero.mp (hzero_in x (Or.inr (Or.inl hx))))
    · rw [hx, hy] at hsum
      omega
    · rw [hx, hy] at hsum
      omega
    · exact hxy (hx.trans hy.symm)
    · exact hno_zero_out y (Or.inl ⟨hy0, hyne⟩) (hzero.mp (hzero_in x (Or.inr (Or.inr hx))))
    · exact hno_zero_out y (Or.inr (Or.inl ⟨hy1, hyne⟩))
        (hzero.mp (hzero_in x (Or.inr (Or.inr hx))))
    · exact hno_zero_out y (Or.inr (Or.inr hy2)) (hzero.mp (hzero_in x (Or.inr (Or.inr hx))))
    · exact hno_zero_out x (Or.inl ⟨hx0, hxne⟩) (hzero.mpr (hzero_in y (Or.inl hy)))
    · exact hno_zero_out x (Or.inl ⟨hx0, hxne⟩) (hzero.mpr (hzero_in y (Or.inr (Or.inl hy))))
    · exact hno_zero_out x (Or.inl ⟨hx0, hxne⟩) (hzero.mpr (hzero_in y (Or.inr (Or.inr hy))))
    · obtain ⟨h1x, h2x, hfx, hcx, hux⟩ := htriple_L0 x hx0 hxne
      obtain ⟨h1y, h2y, hfy, hcy, huy⟩ := htriple_L0 y hy0 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hsum
      have hdeq : G.dist c₀ x = G.dist c₀ y := by omega
      have hx' := (Finset.mem_filter.mp hx0).2
      have hy' := (Finset.mem_filter.mp hy0).2
      exact hxy (hsame_leg_inj (G.dist c₀ x) x y hx'.1 hy'.1 (hx'.2.trans hy'.2.symm) rfl hdeq.symm)
    · obtain ⟨h1x, h2x, hfx, hcx, hux⟩ := htriple_L0 x hx0 hxne
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L1 y hy1 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      omega
    · obtain ⟨h1x, h2x, hfx, hcx, hux⟩ := htriple_L0 x hx0 hxne
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L2 y hy2
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      omega
    · exact hno_zero_out x (Or.inr (Or.inl ⟨hx1, hxne⟩)) (hzero.mpr (hzero_in y (Or.inl hy)))
    · exact hno_zero_out x (Or.inr (Or.inl ⟨hx1, hxne⟩))
        (hzero.mpr (hzero_in y (Or.inr (Or.inl hy))))
    · exact hno_zero_out x (Or.inr (Or.inl ⟨hx1, hxne⟩))
        (hzero.mpr (hzero_in y (Or.inr (Or.inr hy))))
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L1 x hx1 hxne
      obtain ⟨h1y, h2y, hfy, hcy, huy⟩ := htriple_L0 y hy0 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      omega
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L1 x hx1 hxne
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L1 y hy1 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      have hdeq : G.dist c₀ x = G.dist c₀ y := by omega
      have hx' := (Finset.mem_filter.mp hx1).2
      have hy' := (Finset.mem_filter.mp hy1).2
      exact hxy (hsame_leg_inj (G.dist c₀ x) x y hx'.1 hy'.1 (hx'.2.trans hy'.2.symm) rfl hdeq.symm)
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L1 x hx1 hxne
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L2 y hy2
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax hsum
      omega
    · exact hno_zero_out x (Or.inr (Or.inr hx2)) (hzero.mpr (hzero_in y (Or.inl hy)))
    · exact hno_zero_out x (Or.inr (Or.inr hx2)) (hzero.mpr (hzero_in y (Or.inr (Or.inl hy))))
    · exact hno_zero_out x (Or.inr (Or.inr hx2)) (hzero.mpr (hzero_in y (Or.inr (Or.inr hy))))
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L2 x hx2
      obtain ⟨h1y, h2y, hfy, hcy, huy⟩ := htriple_L0 y hy0 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      omega
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L2 x hx2
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L1 y hy1 hyne
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax hsum
      omega
    · obtain ⟨h1x, hfx, hcx, hux⟩ := htriple_L2 x hx2
      obtain ⟨h1y, hfy, hcy, huy⟩ := htriple_L2 y hy2
      rw [hfx, hcx, hux, hfy, hcy, huy] at hmax
      have hdeq : G.dist c₀ x = G.dist c₀ y := by omega
      have hx' := (Finset.mem_filter.mp hx2).2
      have hy' := (Finset.mem_filter.mp hy2).2
      exact hxy (hsame_leg_inj (G.dist c₀ x) x y hx'.1 hy'.1 (hx'.2.trans hy'.2.symm) rfl hdeq.symm)
  refine ⟨W, hW_res, ?_⟩
  rw [hW_card, hcard_V]
  omega
