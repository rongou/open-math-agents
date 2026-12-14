import OMAReductions.R_Erdos743_erdos_743_R1

-- Reduction Erdos743.erdos_743.R1.H2.R1 of step Erdos743.erdos_743.R1.H2
-- Credit: @danwahl

/-!
# Small-Order (`n ≤ 5`) and Top-Star Peeling Reduction for Gyárfás's Tree Packing Conjecture (`R1.H2`)

Reduces `Erdos743.erdos_743.R1.H2` (the non-star/non-path case of Gyárfás's tree packing
conjecture) by strong induction on `n`, eliminating:
1. **Small orders `n ≤ 4`** (`tree_le_four_star_or_path`): every tree on `2, 3, 4` vertices is
   either a `starGraph` or isomorphic to `pathGraph k`, so the witness hypothesis is vacuous for
   `n ≤ 4` (forcing `5 ≤ n`).
2. **Trailing top stars** (`peel_top_star`): whenever `T n = starGraph c`, mapping `c` to `n - 1`
   and the remaining vertices into `{0, …, n - 2}` uses only edges incident to `n - 1`, leaving
   `K_{n - 1}` for the inductive packing of `T 2, …, T (n - 1)`.
3. **Order `n = 5`** (`tree_five_fork_iso`, `pack_five`): the unique 5-vertex tree that is neither
   a star nor a path is the fork `S_{2,1}`; we explicitly pack `(K_2, P_3, K_{1,3} / P_4, S_{2,1})`
   into `K_5`, forcing `6 ≤ n` and `¬ ∃ c, T n = starGraph c`.

Splits the remaining `6 ≤ n`, non-star-top families into:
- `H1`: `T n` is a path (`Nonempty (T n ≃g pathGraph n)`);
- `H2`: `T n` is neither a star nor a path (`IsEmpty (T n ≃g pathGraph n)`).
-/

namespace OMA.R_Erdos743_erdos_743_R1_H2_R1

open SimpleGraph Erdos743 Finset
open scoped Classical

private lemma eq_starGraph_of_deg_pred {k : ℕ} (G : SimpleGraph (Fin k)) (hT : G.IsTree)
    (c : Fin k) (hdeg : G.degree c = k - 1) : G = starGraph c := by
  have hsub : G.neighborFinset c ⊆ Finset.univ.erase c := by
    intro v hv; exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset c v).mp hv)).symm, Finset.mem_univ _⟩
  have hN_eq : G.neighborFinset c = Finset.univ.erase c := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin]
  have hstar_sub : (starGraph c).edgeFinset ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he ⊢
      rw [starGraph_adj] at he
      rcases he.2 with hu | hv
      · subst u
        exact (G.mem_neighborFinset c v).mp (hN_eq.symm ▸ Finset.mem_erase.mpr ⟨he.1.symm, Finset.mem_univ _⟩)
      · subst v
        exact ((G.mem_neighborFinset c u).mp (hN_eq.symm ▸ Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ _⟩)).symm
  have hstar_card : (starGraph c).edgeFinset.card = k - 1 := by
    have hbij : (starGraph c).edgeFinset.card = (Finset.univ.erase c).card := by
      symm
      refine Finset.card_bij (fun v _ => s(c, v)) ?_ ?_ ?_
      · intro v hv
        rw [mem_edgeFinset, mem_edgeSet, starGraph_adj]
        exact ⟨(Finset.mem_erase.mp hv).1.symm, Or.inl rfl⟩
      · intro v1 hv1 v2 hv2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact ((Finset.mem_erase.mp hv2).1 h.symm).elim
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet, starGraph_adj] at he
          rcases he.2 with rfl | rfl
          · exact ⟨v, Finset.mem_erase.mpr ⟨he.1.symm, Finset.mem_univ _⟩, rfl⟩
          · exact ⟨u, Finset.mem_erase.mpr ⟨he.1, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hG_card : G.edgeFinset.card = k - 1 := by
    have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  have hE_eq : (starGraph c).edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hstar_sub (by omega)
  ext u v
  rw [← mem_edgeSet, ← mem_edgeFinset, ← hE_eq, mem_edgeFinset, mem_edgeSet]

private lemma tree_deg_pos {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k)) (hT : G.IsTree)
    (v : Fin k) : 1 ≤ G.degree v := by
  have hex : ∃ w : Fin k, w ≠ v := by
    by_cases h0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have : 1 = v.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have : 0 = v.val := congrArg Fin.val h; omega⟩
  obtain ⟨w, hwv⟩ := hex
  obtain ⟨p⟩ := hT.connected v w
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ u _ hvu _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩

private lemma tree_two_is_star (G : SimpleGraph (Fin 2)) (hT : G.IsTree) :
    ∃ c : Fin 2, G = starGraph c := by
  refine ⟨0, eq_starGraph_of_deg_pred G hT 0 ?_⟩
  have h1 := tree_deg_pos (by omega) G hT 0
  have h2 := G.degree_lt_card_verts 0
  rw [Fintype.card_fin] at h2
  omega

private lemma tree_three_is_star (G : SimpleGraph (Fin 3)) (hT : G.IsTree) :
    ∃ c : Fin 3, G = starGraph c := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hE : G.edgeFinset.card = 2 := by have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  rw [hE] at hsum
  have hlt : ∀ v : Fin 3, G.degree v ≤ 2 := fun v => by
    have := G.degree_lt_card_verts v; rw [Fintype.card_fin] at this; omega
  by_contra hno
  push Not at hno
  have hle1 : ∀ v : Fin 3, G.degree v ≤ 1 := fun v => by
    have h := hlt v
    have hne : G.degree v ≠ 2 := fun h2 => hno v (eq_starGraph_of_deg_pred G hT v h2)
    omega
  have hs : ∑ v : Fin 3, G.degree v ≤ 3 := by
    calc ∑ v : Fin 3, G.degree v ≤ ∑ _v : Fin 3, 1 := Finset.sum_le_sum fun v _ => hle1 v
      _ = 3 := by simp
  omega

private lemma path_iso_of_deg_le_two {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) (hmax : ∀ v : Fin k, G.degree v ≤ 2) :
    Nonempty (G ≃g pathGraph k) := by
  -- A tree with max degree ≤ 2 has a vertex of degree 1; walking from it visits all k vertices
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hE : G.edgeFinset.card = k - 1 := by
    have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  have hex1 : ∃ v₀ : Fin k, G.degree v₀ = 1 := by
    by_contra hno; push Not at hno
    have hge2 : ∀ v : Fin k, 2 ≤ G.degree v := fun v => by
      have := tree_deg_pos hk G hT v; have := hno v; omega
    have hs : 2 * k ≤ ∑ v : Fin k, G.degree v := by
      calc 2 * k = ∑ _v : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ v : Fin k, G.degree v := Finset.sum_le_sum fun v _ => hge2 v
    omega
  obtain ⟨v₀, hv₀⟩ := hex1
  -- Find a vertex w at maximum distance from v₀; its simple path p from v₀ to w has length k - 1
  obtain ⟨w, _, hw_max'⟩ := Finset.exists_max_image Finset.univ (fun u => G.dist v₀ u) ⟨v₀, Finset.mem_univ _⟩
  have hw_max : ∀ u : Fin k, G.dist v₀ u ≤ G.dist v₀ w := fun u => hw_max' u (Finset.mem_univ u)
  obtain ⟨p0, hp0_len⟩ := (hT.connected v₀ w).exists_walk_length_eq_dist
  let p : G.Walk v₀ w := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = G.dist v₀ w := by
    have h1 : p.length ≤ p0.length := Walk.length_bypass_le_length p0
    have h2 : G.dist v₀ w ≤ p.length := G.dist_le p
    omega
  -- Every vertex of G must lie in p.support; otherwise pick the first vertex off p.support
  have hsupp_all : ∀ u : Fin k, u ∈ p.support := by
    intro u
    by_contra hu
    obtain ⟨q⟩ := hT.connected v₀ u
    have hex_j : ∃ j : ℕ, j ≤ q.length ∧ q.getVert j ∉ p.support :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact hu⟩
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      have h1 := hj_spec.2; change q.getVert j ∉ p.support at h1
      rw [hj0, Walk.getVert_zero] at h1
      exact h1 p.start_mem_support
    have hprev_in : q.getVert (j - 1) ∈ p.support := by
      by_contra hnot
      exact Nat.find_min hex_j (by omega : j - 1 < j) ⟨by omega, hnot⟩
    have hadj : G.Adj (q.getVert (j - 1)) (q.getVert j) := by
      have := q.adj_getVert_succ (show j - 1 < q.length by omega)
      rw [show j - 1 + 1 = j by omega] at this; exact this
    let x := q.getVert (j - 1)
    let y := q.getVert j
    have hy_not : y ∉ p.support := hj_spec.2
    -- x ∈ p.support, y ∉ p.support, G.Adj x y
    -- Locate x as p.getVert i for some i ≤ p.length
    obtain ⟨i, hx_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hprev_in
    by_cases hi0 : i = 0
    · -- x = v₀, so v₀ has neighbor y ∉ p.support AND neighbor p.getVert 1 ∈ p.support (since p.length ≥ 1)
      have hp_pos : 1 ≤ p.length := by
        have h1 : 1 ≤ G.dist v₀ w := by
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hv₀]; omega : 0 < (G.neighborFinset v₀).card)
          have hvu : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp hu₁
          have hd1 : G.dist v₀ u₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvu
          have := hw_max u₁; omega
        omega
      have hx0 : x = v₀ := by dsimp only [x]; rw [← hx_eq, hi0, Walk.getVert_zero]
      have h1_adj : G.Adj v₀ (p.getVert 1) := by
        have := p.adj_getVert_succ (show 0 < p.length by omega)
        simpa using this
      have hy_ne : y ≠ p.getVert 1 := fun h => hy_not (h ▸ Walk.getVert_mem_support p 1)
      have hsub : ({y, p.getVert 1} : Finset (Fin k)) ⊆ G.neighborFinset v₀ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [G.mem_neighborFinset]; rcases hz with rfl | rfl; exact hx0 ▸ hadj; exact h1_adj
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hy_ne, G.card_neighborFinset_eq_degree, hv₀] at h2
      omega
    · by_cases hil : i = p.length
      · -- x = w, so extending p by y gives a simple path of length p.length + 1, contradicting hw_max!
        have hxw : x = w := by dsimp only [x]; rw [← hx_eq, hil, Walk.getVert_length]
        let p' : G.Walk v₀ y := p.concat (hxw ▸ hadj)
        have hp'_path : p'.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨hp_path.support_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          intro h; exact hy_not (h ▸ ha)
        have hdist_y : p'.length ≤ G.dist v₀ y := by
          obtain ⟨r, hr⟩ := (hT.connected v₀ y).exists_walk_length_eq_dist
          have hsub : Subsingleton (G.Path v₀ y) := hT.isAcyclic.subsingleton_path v₀ y
          have heq : (⟨p', hp'_path⟩ : G.Path v₀ y) = ⟨r.bypass, r.bypass_isPath⟩ := hsub.elim _ _
          have h1 : p'.length = r.bypass.length := congrArg (fun q : G.Path v₀ y => q.1.length) heq
          have h2 : r.bypass.length ≤ r.length := Walk.length_bypass_le_length r
          omega
        have hlen' : p'.length = p.length + 1 := Walk.length_concat p _
        have hmax_y := hw_max y
        omega
      · -- 0 < i < p.length: x has 3 distinct neighbors: p.getVert (i-1), p.getVert (i+1), and y!
        have hprev_adj : G.Adj x (p.getVert (i - 1)) := by
          have := p.adj_getVert_succ (show i - 1 < p.length by omega)
          rw [show i - 1 + 1 = i by omega, hx_eq] at this; exact this.symm
        have hnext_adj : G.Adj x (p.getVert (i + 1)) := by
          have := p.adj_getVert_succ (show i < p.length by omega)
          rw [hx_eq] at this; exact this
        have hne1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
          intro h
          have hnodup := hp_path.support_nodup
          have hlen_s : p.support.length = p.length + 1 := p.length_support
          have h1 : p.support[i - 1]'(by omega) = p.getVert (i - 1) := Walk.getVert_eq_support_getElem p (by omega) |>.symm
          have h2 : p.support[i + 1]'(by omega) = p.getVert (i + 1) := Walk.getVert_eq_support_getElem p (by omega) |>.symm
          have h12 : p.support[(⟨i - 1, by omega⟩ : Fin p.support.length).val] =
              p.support[(⟨i + 1, by omega⟩ : Fin p.support.length).val] := by simpa [h1, h2] using h
          have hinj := List.nodup_iff_injective_getElem.mp hnodup h12
          have : i - 1 = i + 1 := congrArg Fin.val hinj
          omega
        have hne2 : y ≠ p.getVert (i - 1) := fun h => hy_not (h ▸ Walk.getVert_mem_support p (i - 1))
        have hne3 : y ≠ p.getVert (i + 1) := fun h => hy_not (h ▸ Walk.getVert_mem_support p (i + 1))
        have hsub : ({y, p.getVert (i - 1), p.getVert (i + 1)} : Finset (Fin k)) ⊆ G.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [G.mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hadj; exact hprev_adj; exact hnext_adj
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne1]), Finset.card_singleton,
          G.card_neighborFinset_eq_degree] at h3
        have := hmax x
        omega
  -- Now p.support has all k vertices and is Nodup, so p.length = k - 1!
  have hplen : p.length = k - 1 := by
    have hnodup := hp_path.support_nodup
    have htoF : p.support.toFinset = Finset.univ := by
      ext u; simp [hsupp_all u]
    have hcard := congrArg Finset.card htoF
    rw [List.toFinset_card_of_nodup hnodup, p.length_support, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  -- Build the isomorphism pathGraph k ≃g G via i ↦ p.getVert i.val!
  have hget_inj : Function.Injective (fun i : Fin k => p.getVert i.val) := by
    intro i j hij
    have hnodup := hp_path.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    have h1 : p.support[i.val]'(by omega) = p.getVert i.val := (Walk.getVert_eq_support_getElem p (by omega)).symm
    have h2 : p.support[j.val]'(by omega) = p.getVert j.val := (Walk.getVert_eq_support_getElem p (by omega)).symm
    have h12 : p.support[(⟨i.val, by omega⟩ : Fin p.support.length).val] =
        p.support[(⟨j.val, by omega⟩ : Fin p.support.length).val] := by simpa [h1, h2] using hij
    have hinj := List.nodup_iff_injective_getElem.mp hnodup h12
    exact Fin.ext (congrArg (Fin.val : Fin p.support.length → ℕ) hinj)
  let e : Fin k ≃ Fin k := Equiv.ofBijective (fun i : Fin k => p.getVert i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hget_inj, rfl⟩)
  -- Every edge of pathGraph k maps to an edge of G, and both have k - 1 edges!
  have hmap_sub : (pathGraph k).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ ⊆ G.edgeFinset := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    induction t using Sym2.ind with
    | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at ht
      change s(e i, e j) ∈ G.edgeFinset
      rw [mem_edgeFinset, mem_edgeSet]
      rcases ht with h | h
      · have := p.adj_getVert_succ (show i.val < p.length by omega)
        simpa [e, h] using this
      · have := p.adj_getVert_succ (show j.val < p.length by omega)
        simpa [e, h] using this.symm
  have hpath_E : (pathGraph k).edgeFinset.card = k - 1 := by
    have hbij : (pathGraph k).edgeFinset.card = (Finset.range (k - 1)).card := by
      symm
      refine Finset.card_bij (fun i hi => s(⟨i, by have := Finset.mem_range.mp hi; omega⟩,
          ⟨i + 1, by have := Finset.mem_range.mp hi; omega⟩)) ?_ ?_ ?_
      · intro i hi; rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; exact Or.inl rfl
      · intro i1 _ i2 _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact congrArg Fin.val h1
        · have h1v : i1 = i2 + 1 := congrArg Fin.val h1
          have h2v : i1 + 1 = i2 := congrArg Fin.val h2
          omega
      · intro s hs
        induction s using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at hs
          rcases hs with h | h
          · refine ⟨a.val, Finset.mem_range.mpr (by omega), ?_⟩
            rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext rfl, Fin.ext h⟩
          · refine ⟨b.val, Finset.mem_range.mpr (by omega), ?_⟩
            rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext rfl, Fin.ext h⟩
    rw [hbij, Finset.card_range]
  have hE_eq : (pathGraph k).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hmap_sub (by rw [Finset.card_map, hpath_E, hE])
  refine ⟨SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        constructor
        · intro hij
          have hmem : s(e i, e j) ∈ (pathGraph k).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ :=
            hE_eq.symm ▸ mem_edgeFinset.mpr hij
          obtain ⟨t, ht, hteq⟩ := Finset.mem_map.mp hmem
          have ht' : t = s(i, j) := Sym2.map.injective e.injective hteq
          rw [ht', mem_edgeFinset] at ht
          exact ht
        · intro hij
          have hmem : s(e i, e j) ∈ G.edgeFinset :=
            hE_eq ▸ Finset.mem_map.mpr ⟨s(i, j), mem_edgeFinset.mpr hij, rfl⟩
          exact mem_edgeFinset.mp hmem }⟩

private lemma tree_le_four_star_or_path {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (G : SimpleGraph (Fin k)) (hT : G.IsTree) :
    (∃ c : Fin k, G = starGraph c) ∨ Nonempty (G ≃g pathGraph k) := by
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact Or.inl (tree_two_is_star G hT)
  · exact Or.inl (tree_three_is_star G hT)
  · by_cases h3 : ∃ c : Fin 4, G.degree c = 3
    · obtain ⟨c, hc⟩ := h3
      exact Or.inl ⟨c, eq_starGraph_of_deg_pred G hT c hc⟩
    · right
      refine path_iso_of_deg_le_two (by omega) G hT fun v => ?_
      have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt
      have hne3 : G.degree v ≠ 3 := fun h => h3 ⟨v, h⟩
      omega

private lemma tree_five_fork_iso (G : SimpleGraph (Fin 5)) (hT : G.IsTree)
    (hnstar : ¬ ∃ c : Fin 5, G = starGraph c) (hnpath : IsEmpty (G ≃g pathGraph 5)) :
    ∃ e : Fin 5 ≃ Fin 5, ∀ u v : Fin 5, G.Adj u v ↔
      ((e u = 0 ∧ (e v = 1 ∨ e v = 2 ∨ e v = 3)) ∨
       (e v = 0 ∧ (e u = 1 ∨ e u = 2 ∨ e u = 3)) ∨
       (e u = 3 ∧ e v = 4) ∨ (e v = 3 ∧ e u = 4)) := by
  have hex3 : ∃ v₀ : Fin 5, G.degree v₀ = 3 := by
    by_contra hno; push Not at hno
    have hle2 : ∀ v : Fin 5, G.degree v ≤ 2 := fun v => by
      have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt
      have hne4 : G.degree v ≠ 4 := fun h4 => hnstar ⟨v, eq_starGraph_of_deg_pred G hT v h4⟩
      have hne3 : G.degree v ≠ 3 := hno v
      omega
    exact hnpath.false (Classical.choice (path_iso_of_deg_le_two (by omega) G hT hle2))
  obtain ⟨v₀, hv₀⟩ := hex3
  have hN_card : (G.neighborFinset v₀).card = 3 := by rw [G.card_neighborFinset_eq_degree, hv₀]
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp hN_card
  have ha : G.Adj v₀ a := (G.mem_neighborFinset v₀ a).mp (hN.symm ▸ by simp)
  have hb : G.Adj v₀ b := (G.mem_neighborFinset v₀ b).mp (hN.symm ▸ by simp)
  have hc : G.Adj v₀ c := (G.mem_neighborFinset v₀ c).mp (hN.symm ▸ by simp)
  have hv0a : v₀ ≠ a := G.ne_of_adj ha
  have hv0b : v₀ ≠ b := G.ne_of_adj hb
  have hv0c : v₀ ≠ c := G.ne_of_adj hc
  have h4_card : ({v₀, a, b, c} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv0a, hv0b, hv0c]),
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hrem_card : (Finset.univ \ ({v₀, a, b, c} : Finset (Fin 5))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4_card]
  obtain ⟨v₄, hv₄_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv₄_mem : v₄ ∈ Finset.univ \ ({v₀, a, b, c} : Finset (Fin 5)) := hv₄_eq.symm ▸ Finset.mem_singleton_self v₄
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hv₄_mem
  have hV5 : ({v₀, a, b, c, v₄} : Finset (Fin 5)) = Finset.univ := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hu : u ∈ ({v₀, a, b, c} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
    · have : u ∈ ({v₄} : Finset (Fin 5)) := hv₄_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      simp only [Finset.mem_singleton] at this; tauto
  -- v₄ has a neighbor in {a, b, c}
  have hv₄_deg := tree_deg_pos (by omega) G hT v₄
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v₄).card)
  have hvw : G.Adj v₄ w := (G.mem_neighborFinset v₄ w).mp hw
  have hw_mem : w ∈ ({v₀, a, b, c, v₄} : Finset (Fin 5)) := hV5.symm ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
  have hw_abc : w = a ∨ w = b ∨ w = c := by
    rcases hw_mem with hw_eq | hw_eq | hw_eq | hw_eq | hw_eq <;> subst w
    · have := (G.mem_neighborFinset v₀ v₄).mpr hvw.symm; rw [hN] at this; simp [hv₄_mem] at this
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (G.loopless.irrefl v₄ hvw).elim
  -- Order {v₁, v₂, v₃} = {a, b, c} so that G.Adj v₃ v₄
  have hex_ord : ∃ v₁ v₂ v₃ : Fin 5,
      v₁ ≠ v₀ ∧ v₂ ≠ v₀ ∧ v₃ ≠ v₀ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₄ ≠ v₀ ∧ v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧
      G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₃ v₄ := by
    rcases hw_abc with hw_eq | hw_eq | hw_eq <;> subst w
    · exact ⟨b, c, a, hv0b.symm, hv0c.symm, hv0a.symm, hbc, hab.symm, hac.symm,
        hv₄_mem.1, hv₄_mem.2.2.1, hv₄_mem.2.2.2, hv₄_mem.2.1, hb, hc, ha, hvw.symm⟩
    · exact ⟨a, c, b, hv0a.symm, hv0c.symm, hv0b.symm, hac, hab, hbc.symm,
        hv₄_mem.1, hv₄_mem.2.1, hv₄_mem.2.2.2, hv₄_mem.2.2.1, ha, hc, hb, hvw.symm⟩
    · exact ⟨a, b, c, hv0a.symm, hv0b.symm, hv0c.symm, hab, hac, hbc,
        hv₄_mem.1, hv₄_mem.2.1, hv₄_mem.2.2.1, hv₄_mem.2.2.2, ha, hb, hc, hvw.symm⟩
  obtain ⟨v₁, v₂, v₃, h10, h20, h30, h12, h13, h23, h40, h41, h42, h43, h01, h02, h03, h34⟩ := hex_ord
  let E4 : Finset (Sym2 (Fin 5)) := {s(v₀, v₁), s(v₀, v₂), s(v₀, v₃), s(v₃, v₄)}
  have hE4_sub : E4 ⊆ G.edgeFinset := by
    intro s hs; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rw [mem_edgeFinset]
    · exact h01
    · exact h02
    · exact h03
    · exact h34
  have hE4_card : E4.card = 4 := by
    dsimp only [E4]
    rw [Finset.card_insert_of_notMem (by simp [h10, h12, h13, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h20, h23, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h30.symm, h40.symm]),
      Finset.card_singleton]
  have hE4_eq : E4 = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le hE4_sub ?_
    have := hT.card_edgeFinset; rw [Fintype.card_fin] at this; omega
  let fn : Fin 5 → Fin 5 := fun i =>
    match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fn] at hij <;>
      (first
        | rfl | exact (h10 hij.symm).elim | exact (h20 hij.symm).elim | exact (h30 hij.symm).elim
        | exact (h40 hij.symm).elim | exact (h10 hij).elim | exact (h20 hij).elim | exact (h30 hij).elim
        | exact (h40 hij).elim | exact (h12 hij).elim | exact (h12 hij.symm).elim | exact (h13 hij).elim
        | exact (h13 hij.symm).elim | exact (h23 hij).elim | exact (h23 hij.symm).elim
        | exact (h41 hij).elim | exact (h41 hij.symm).elim | exact (h42 hij).elim | exact (h42 hij.symm).elim
        | exact (h43 hij).elim | exact (h43 hij.symm).elim)
  let eInv : Fin 5 ≃ Fin 5 := Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
  let e : Fin 5 ≃ Fin 5 := eInv.symm
  have he0 : e v₀ = 0 := eInv.symm_apply_eq.mpr rfl
  have he1 : e v₁ = 1 := eInv.symm_apply_eq.mpr rfl
  have he2 : e v₂ = 2 := eInv.symm_apply_eq.mpr rfl
  have he3 : e v₃ = 3 := eInv.symm_apply_eq.mpr rfl
  have he4 : e v₄ = 4 := eInv.symm_apply_eq.mpr rfl
  refine ⟨e, fun u v => ?_⟩
  rw [← mem_edgeSet, ← mem_edgeFinset, ← hE4_eq]
  simp only [E4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact Or.inl ⟨he0, Or.inl he1⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inl he1⟩)
    · exact Or.inl ⟨he0, Or.inr (Or.inl he2)⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inr (Or.inl he2)⟩)
    · exact Or.inl ⟨he0, Or.inr (Or.inr he3)⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inr (Or.inr he3)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨he3, he4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨he3, he4⟩))
  · rintro (⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he1.symm)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he2.symm)⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he3.symm)⟩)))
    · exact Or.inl (Or.inr ⟨e.injective (hu.trans he1.symm), e.injective (hv.trans he0.symm)⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨e.injective (hu.trans he2.symm), e.injective (hv.trans he0.symm)⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨e.injective (hu.trans he3.symm), e.injective (hv.trans he0.symm)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.injective (hu.trans he3.symm), e.injective (hv.trans he4.symm)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.injective (hu.trans he4.symm), e.injective (hv.trans he3.symm)⟩)))

private lemma pack_five (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 5, (T k).IsTree)
    (hnstar : ¬ ∃ c : Fin 5, T 5 = starGraph c) (hnpath : IsEmpty (T 5 ≃g pathGraph 5)) :
    IsPacking 5 (Set.Icc 2 5) T := by
  obtain ⟨e5, he5⟩ := tree_five_fork_iso (T 5) (hT 5 ⟨by omega, by omega⟩) hnstar hnpath
  obtain ⟨c3, hc3⟩ := tree_three_is_star (T 3) (hT 3 ⟨by omega, by omega⟩)
  obtain ⟨c2, hc2⟩ := tree_two_is_star (T 2) (hT 2 ⟨by omega, by omega⟩)
  have h5_edges : ∀ s ∈ ((T 5).map e5.toEmbedding).edgeSet,
      s ∈ ({s((0 : Fin 5), 1), s(0, 2), s(0, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
    intro s hs
    induction s using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, map_adj'] at hs
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
      have h := (he5 u v).mp huv
      simp only [Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      rcases h with ⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨hu, hv⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hu, hv⟩)))
      · exact Or.inl (Or.inr ⟨hu, hv⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨hu, hv⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hu, hv⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv⟩)))
  rcases tree_le_four_star_or_path (by omega) (by omega) (T 4) (hT 4 ⟨by omega, by omega⟩) with ⟨c4, hc4⟩ | ⟨iso4⟩
  · -- T 4 is K_{1,3}: T 5 -> {01,02,03,34}, T 4 -> {04,14,24}, T 3 -> {12,23}, T 2 -> {13}
    let f4 : Fin 4 → Fin 5 := fun x =>
      let y := Equiv.swap c4 3 x
      match y with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
    let f3 : Fin 3 → Fin 5 := fun x =>
      let y := Equiv.swap c3 0 x
      match y with | 0 => 2 | 1 => 1 | 2 => 3
    let f2 : Fin 2 → Fin 5 := fun x =>
      match x with | 0 => 1 | 1 => 3
    have hf4_inj : Function.Injective f4 := by
      intro x1 x2 heq
      have haux : ∀ y1 y2 : Fin 4,
          (match y1 with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4) =
          (match y2 with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4) → y1 = y2 := by decide
      exact (Equiv.swap c4 3).injective (haux _ _ heq)
    have hf3_inj : Function.Injective f3 := by
      intro x1 x2 heq
      have haux : ∀ y1 y2 : Fin 3,
          (match y1 with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3) =
          (match y2 with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3) → y1 = y2 := by decide
      exact (Equiv.swap c3 0).injective (haux _ _ heq)
    have hf2_inj : Function.Injective f2 := by decide
    have h4_edges : ∀ s ∈ ((T 4).map f4).edgeSet,
        s ∈ ({s((0 : Fin 5), 4), s(1, 4), s(2, 4)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        rw [hc4, starGraph_adj] at huv
        dsimp only [f4]
        have hswap : ∀ p q : Fin 4, p ≠ q → (p = 3 ∨ q = 3) →
            s(match p with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4,
              match q with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4) ∈
              ({s((0 : Fin 5), 4), s(1, 4), s(2, 4)} : Finset (Sym2 (Fin 5))) := by decide
        refine hswap (Equiv.swap c4 3 u) (Equiv.swap c4 3 v) (fun h => huv.1 ((Equiv.swap c4 3).injective h)) ?_
        rcases huv.2 with hu | hv
        · rw [hu]; exact Or.inl (Equiv.swap_apply_left c4 3)
        · rw [hv]; exact Or.inr (Equiv.swap_apply_left c4 3)
    have h3_edges : ∀ s ∈ ((T 3).map f3).edgeSet,
        s ∈ ({s((1 : Fin 5), 2), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        rw [hc3, starGraph_adj] at huv
        dsimp only [f3]
        have hswap : ∀ p q : Fin 3, p ≠ q → (p = 0 ∨ q = 0) →
            s(match p with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3,
              match q with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3) ∈
              ({s((1 : Fin 5), 2), s(2, 3)} : Finset (Sym2 (Fin 5))) := by decide
        refine hswap (Equiv.swap c3 0 u) (Equiv.swap c3 0 v) (fun h => huv.1 ((Equiv.swap c3 0).injective h)) ?_
        rcases huv.2 with hu | hv
        · rw [hu]; exact Or.inl (Equiv.swap_apply_left c3 0)
        · rw [hv]; exact Or.inr (Equiv.swap_apply_left c3 0)
    have h2_edges : ∀ s ∈ ((T 2).map f2).edgeSet,
        s ∈ ({s((1 : Fin 5), 3)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        have hne : u ≠ v := (T 2).ne_of_adj huv
        have haux : ∀ p q : Fin 2, p ≠ q → s(f2 p, f2 q) ∈ ({s((1 : Fin 5), 3)} : Finset (Sym2 (Fin 5))) := by decide
        exact haux u v hne
    let f : (k : Set.Icc 2 5) → Fin k → Fin 5 := fun ⟨k, hk⟩ =>
      if h2 : k = 2 then fun x => f2 (h2 ▸ x)
      else if h3 : k = 3 then fun x => f3 (h3 ▸ x)
      else if h4 : k = 4 then fun x => f4 (h4 ▸ x)
      else if h5 : k = 5 then fun x => e5 (h5 ▸ x)
      else fun x => (by rcases hk with ⟨hlo, hhi⟩; omega : False).elim
    refine ⟨f, ?_, ?_⟩
    · rintro ⟨k, hlo, hhi⟩
      have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · simpa [f] using hf2_inj
      · simpa [f] using hf3_inj
      · simpa [f] using hf4_inj
      · simpa [f] using e5.injective
    · rintro ⟨k, hlo1, hhi1⟩ ⟨l, hlo2, hhi2⟩ hkl
      have hkl_val : k < l := hkl
      rw [Set.disjoint_left]
      intro s hs1 hs2
      have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      have hl : l = 3 ∨ l = 4 ∨ l = 5 := by omega
      rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h3_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h4_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · omega
      · have m1 := h3_edges s (by simpa [f] using hs1)
        have m2 := h4_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h3_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · omega
      · omega
      · have m1 := h4_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
  · -- T 4 is P_4: T 5 -> {01,02,03,34}, T 4 -> {04,14,12}, T 3 -> {13,23}, T 2 -> {24}
    obtain ⟨iso4⟩ := iso4
    let f4 : Fin 4 → Fin 5 := fun x =>
      match iso4 x with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2
    let f3 : Fin 3 → Fin 5 := fun x =>
      let y := Equiv.swap c3 0 x
      match y with | 0 => 3 | 1 => 1 | 2 => 2
    let f2 : Fin 2 → Fin 5 := fun x =>
      match x with | 0 => 2 | 1 => 4
    have hf4_inj : Function.Injective f4 := by
      intro x1 x2 heq
      have haux : ∀ y1 y2 : Fin 4,
          (match y1 with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 2) =
          (match y2 with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 2) → y1 = y2 := by decide
      exact iso4.injective (haux _ _ heq)
    have hf3_inj : Function.Injective f3 := by
      intro x1 x2 heq
      have haux : ∀ y1 y2 : Fin 3,
          (match y1 with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2) =
          (match y2 with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2) → y1 = y2 := by decide
      exact (Equiv.swap c3 0).injective (haux _ _ heq)
    have hf2_inj : Function.Injective f2 := by decide
    have h4_edges : ∀ s ∈ ((T 4).map f4).edgeSet,
        s ∈ ({s((0 : Fin 5), 4), s(1, 4), s(1, 2)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        have hp : (pathGraph 4).Adj (iso4 u) (iso4 v) := iso4.map_rel_iff.mpr huv
        rw [pathGraph_adj] at hp
        dsimp only [f4]
        have haux : ∀ p q : Fin 4, (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
            s(match p with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 2,
              match q with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 2) ∈
              ({s((0 : Fin 5), 4), s(1, 4), s(1, 2)} : Finset (Sym2 (Fin 5))) := by decide
        exact haux (iso4 u) (iso4 v) hp
    have h3_edges : ∀ s ∈ ((T 3).map f3).edgeSet,
        s ∈ ({s((1 : Fin 5), 3), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        rw [hc3, starGraph_adj] at huv
        dsimp only [f3]
        have hswap : ∀ p q : Fin 3, p ≠ q → (p = 0 ∨ q = 0) →
            s(match p with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2,
              match q with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2) ∈
              ({s((1 : Fin 5), 3), s(2, 3)} : Finset (Sym2 (Fin 5))) := by decide
        refine hswap (Equiv.swap c3 0 u) (Equiv.swap c3 0 v) (fun h => huv.1 ((Equiv.swap c3 0).injective h)) ?_
        rcases huv.2 with hu | hv
        · rw [hu]; exact Or.inl (Equiv.swap_apply_left c3 0)
        · rw [hv]; exact Or.inr (Equiv.swap_apply_left c3 0)
    have h2_edges : ∀ s ∈ ((T 2).map f2).edgeSet,
        s ∈ ({s((2 : Fin 5), 4)} : Finset (Sym2 (Fin 5))) := by
      intro s hs
      induction s using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet, map_adj'] at hs
        obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs
        have hne : u ≠ v := (T 2).ne_of_adj huv
        have haux : ∀ p q : Fin 2, p ≠ q → s(f2 p, f2 q) ∈ ({s((2 : Fin 5), 4)} : Finset (Sym2 (Fin 5))) := by decide
        exact haux u v hne
    let f : (k : Set.Icc 2 5) → Fin k → Fin 5 := fun ⟨k, hk⟩ =>
      if h2 : k = 2 then fun x => f2 (h2 ▸ x)
      else if h3 : k = 3 then fun x => f3 (h3 ▸ x)
      else if h4 : k = 4 then fun x => f4 (h4 ▸ x)
      else if h5 : k = 5 then fun x => e5 (h5 ▸ x)
      else fun x => (by rcases hk with ⟨hlo, hhi⟩; omega : False).elim
    refine ⟨f, ?_, ?_⟩
    · rintro ⟨k, hlo, hhi⟩
      have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · simpa [f] using hf2_inj
      · simpa [f] using hf3_inj
      · simpa [f] using hf4_inj
      · simpa [f] using e5.injective
    · rintro ⟨k, hlo1, hhi1⟩ ⟨l, hlo2, hhi2⟩ hkl
      have hkl_val : k < l := hkl
      rw [Set.disjoint_left]
      intro s hs1 hs2
      have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      have hl : l = 3 ∨ l = 4 ∨ l = 5 := by omega
      rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h3_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h4_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h2_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · omega
      · have m1 := h3_edges s (by simpa [f] using hs1)
        have m2 := h4_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · have m1 := h3_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide
      · omega
      · omega
      · have m1 := h4_edges s (by simpa [f] using hs1)
        have m2 := h5_edges s (by simpa [f] using hs2)
        clear hs1 hs2; revert s m1 m2; decide

private lemma peel_top_star {n : ℕ} (hn : 3 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin n) (hstar : T n = starGraph c)
    (hpack : IsPacking (n - 1) (Set.Icc 2 (n - 1)) T) :
    IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨f, hf_inj, hf_disj⟩ := hpack
  let g : (k : Set.Icc 2 n) → Fin k → Fin n := fun ⟨k, hk⟩ =>
    if hkn : k = n then
      fun x => Equiv.swap c ⟨n - 1, by omega⟩ (hkn ▸ x)
    else
      fun x => Fin.castLE (by omega) (f ⟨k, ⟨hk.1, by have := hk.2; omega⟩⟩ x)
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    by_cases hkn : k = n
    · subst hkn
      simpa [g] using (Equiv.swap c ⟨k - 1, by omega⟩).injective
    · simp only [g, hkn, ↓reduceDIte]
      exact (Fin.castLE_injective (by omega)).comp (hf_inj ⟨k, ⟨hk.1, by have := hk.2; omega⟩⟩)
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
    have hkl_val : k < l := hkl
    have hk2 := hk.2
    have hl2 := hl.2
    have hkn : k ≠ n := by omega
    by_cases hln : l = n
    · subst hln
      rw [Set.disjoint_left]
      intro s hs1 hs2
      have h1_lt : ∀ v ∈ s, v.val < l - 1 := by
        induction s using Sym2.ind with
        | _ a b =>
          simp only [g, hkn, ↓reduceDIte] at hs1
          rw [mem_edgeSet, map_adj'] at hs1
          obtain ⟨_, u, v, _, rfl, rfl⟩ := hs1
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact (f ⟨k, ⟨hk.1, by omega⟩⟩ u).isLt
          · exact (f ⟨k, ⟨hk.1, by omega⟩⟩ v).isLt
      have h2_hit : ∃ v ∈ s, v.val = l - 1 := by
        induction s using Sym2.ind with
        | _ a b =>
          simp only [g, ↓reduceDIte] at hs2
          rw [mem_edgeSet, map_adj'] at hs2
          obtain ⟨_, u, v, huv, rfl, rfl⟩ := hs2
          rw [hstar, starGraph_adj] at huv
          rcases huv.2 with rfl | rfl
          · exact ⟨_, Sym2.mem_mk_left _ _, by simp⟩
          · exact ⟨_, Sym2.mem_mk_right _ _, by simp⟩
      obtain ⟨v, hv, hveq⟩ := h2_hit
      have := h1_lt v hv
      omega
    · rw [Set.disjoint_left]
      intro s hs1 hs2
      induction s using Sym2.ind with
      | _ a b =>
        simp only [g, hkn, hln, ↓reduceDIte] at hs1 hs2
        rw [mem_edgeSet, map_adj'] at hs1 hs2
        obtain ⟨_, u1, v1, h1, ha1, hb1⟩ := hs1
        obtain ⟨_, u2, v2, h2, ha2, hb2⟩ := hs2
        have ha : f ⟨k, ⟨hk.1, by omega⟩⟩ u1 = f ⟨l, ⟨hl.1, by omega⟩⟩ u2 :=
          Fin.castLE_injective (by omega) (ha1.trans ha2.symm)
        have hb : f ⟨k, ⟨hk.1, by omega⟩⟩ v1 = f ⟨l, ⟨hl.1, by omega⟩⟩ v2 :=
          Fin.castLE_injective (by omega) (hb1.trans hb2.symm)
        have hd := Set.disjoint_left.mp (hf_disj ⟨k, ⟨hk.1, by omega⟩⟩ ⟨l, ⟨hl.1, by omega⟩⟩ hkl)
        refine hd (a := s(f ⟨k, ⟨hk.1, by omega⟩⟩ u1, f ⟨k, ⟨hk.1, by omega⟩⟩ v1)) ?_ ?_
        · rw [mem_edgeSet, map_adj']
          exact ⟨fun h => (T k).ne_of_adj h1 (hf_inj _ h), u1, v1, h1, rfl, rfl⟩
        · rw [mem_edgeSet, map_adj', ha, hb]
          exact ⟨fun h => (T l).ne_of_adj h2 (hf_inj _ h), u2, v2, h2, rfl, rfl⟩

/-- `6 ≤ n`, `T n` is a path, and some `T k` (`5 ≤ k < n`) is neither a star nor a path. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    Nonempty (T n ≃g pathGraph n) →
    (∃ k ∈ Set.Icc 5 (n - 1), (¬ ∃ c : Fin k, T k = starGraph c) ∧ IsEmpty (T k ≃g pathGraph k)) →
    IsPacking n (Set.Icc 2 n) T

/-- `6 ≤ n` and the largest tree `T n` is itself neither a star nor a path. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (¬ ∃ c : Fin n, T n = starGraph c) →
    IsEmpty (T n ≃g pathGraph n) →
    IsPacking n (Set.Icc 2 n) T

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hT hwit
    obtain ⟨k0, ⟨hk0_lo, hk0_hi⟩, hk0_ns, hk0_np⟩ := hwit
    have hk0_ge5 : 5 ≤ k0 := by
      by_contra hlt
      rcases tree_le_four_star_or_path hk0_lo (by omega) (T k0) (hT k0 ⟨hk0_lo, hk0_hi⟩) with hs | hp
      · exact hk0_ns hs
      · exact hk0_np.false (Classical.choice hp)
    have hn5 : 5 ≤ n := by omega
    by_cases htop_star : ∃ c : Fin n, T n = starGraph c
    · obtain ⟨c, hc⟩ := htop_star
      have hk0_lt : k0 < n := by
        by_contra hge
        have hkeq : k0 = n := by omega
        subst hkeq
        exact hk0_ns ⟨c, hc⟩
      have hpack_prev : IsPacking (n - 1) (Set.Icc 2 (n - 1)) T :=
        ih (n - 1) (by omega) T (fun k ⟨hk1, hk2⟩ => hT k ⟨hk1, by omega⟩)
          ⟨k0, ⟨hk0_lo, by omega⟩, hk0_ns, hk0_np⟩
      exact peel_top_star (by omega) T c hc hpack_prev
    · by_cases hn_eq5 : n = 5
      · subst hn_eq5
        have hk0_eq5 : k0 = 5 := by omega
        subst hk0_eq5
        exact pack_five T hT hk0_ns hk0_np
      · have hn6 : 6 ≤ n := by omega
        by_cases htop_path : Nonempty (T n ≃g pathGraph n)
        · have hk0_lt : k0 < n := by
            by_contra hge
            have hkeq : k0 = n := by omega
            subst hkeq
            exact hk0_np.false (Classical.choice htop_path)
          exact h1 n hn6 T hT htop_star htop_path ⟨k0, ⟨hk0_ge5, by omega⟩, hk0_ns, hk0_np⟩
        · have hne_path : IsEmpty (T n ≃g pathGraph n) := ⟨fun e => htop_path ⟨e⟩⟩
          exact h2 n hn6 T hT htop_star hne_path

end OMA.R_Erdos743_erdos_743_R1_H2_R1
