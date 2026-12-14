import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1

namespace LKS5

open SimpleGraph Finset

section GraphHelpers

variable {n : ℕ}

private def degIn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborFinset v ∩ X).card

private lemma degIn_eq_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v = ∑ u ∈ X, if G.Adj v u then 1 else 0 := by
  unfold degIn
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private lemma sum_degIn_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    ∑ u ∈ X, degIn G Y u = ∑ v ∈ Y, degIn G X v := by
  simp_rw [degIn_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp [G.adj_comm]

private lemma degIn_mono (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) (v : Fin n) :
    degIn G X v ≤ degIn G Y v :=
  Finset.card_le_card (Finset.inter_subset_inter_left hXY)

private lemma degIn_univ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  simp [degIn, G.card_neighborFinset_eq_degree]

private lemma degIn_le_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Finset (Fin n)) (v : Fin n) :
    degIn G X v ≤ G.degree v := by
  rw [← degIn_univ]
  exact degIn_mono G (Finset.subset_univ X) v

private lemma degIn_union_disjoint (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) (v : Fin n) :
    degIn G (X ∪ Y) v = degIn G X v + degIn G Y v := by
  unfold degIn
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)

private lemma degIn_sdiff_add (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X Y : Finset (Fin n)} (hYX : Y ⊆ X) (v : Fin n) :
    degIn G (X \ Y) v + degIn G Y v = degIn G X v := by
  rw [← degIn_union_disjoint G Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hYX]

private lemma degIn_eq_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X : Finset (Fin n)} {v : Fin n} (h : ∀ u ∈ X, ¬ G.Adj v u) :
    degIn G X v = 0 := by
  unfold degIn
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
  exact h u hu.2 hu.1

private def deleteSS (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ L ∨ v ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private lemma deleteSS_le (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) :
    deleteSS G L ≤ G := fun _ _ h => h.1

private lemma deleteSS_indep (G : SimpleGraph (Fin n)) (L : Finset (Fin n))
    {u v : Fin n} (hu : u ∉ L) (hv : v ∉ L) :
    ¬ (deleteSS G L).Adj u v := fun h => h.2.elim hu hv

private lemma deleteSS_degree_of_mem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj]
    {v : Fin n} (hv : v ∈ L) :
    (deleteSS G L).degree v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← (deleteSS G L).card_neighborFinset_eq_degree]
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hv⟩⟩

private lemma deleteSS_degree_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) [DecidableRel (deleteSS G L).Adj] (v : Fin n) :
    (deleteSS G L).degree v ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← (deleteSS G L).card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  rw [SimpleGraph.mem_neighborFinset] at hu ⊢
  exact hu.1

end GraphHelpers

section TreeDecomp

private lemma tree_path_length_eq_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqp : q.bypass.IsPath := q.bypass_isPath
  have hqle : q.bypass.length ≤ q.length := q.length_bypass_le_length
  have hge : T.dist u v ≤ q.bypass.length := SimpleGraph.dist_le q.bypass
  have heq : p = q.bypass := by
    obtain ⟨w, _, huniq⟩ := hT.existsUnique_path u v
    exact (huniq p hp).trans (huniq q.bypass hqp).symm
  rw [heq]; omega

private lemma tree_dist_adj_diff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₁ r₂ : V} (hr : T.Adj r₁ r₂) (v : V) :
    T.dist v r₂ = T.dist v r₁ + 1 ∨ T.dist v r₁ = T.dist v r₂ + 1 := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path v r₁
  have hplen : p.length = T.dist v r₁ := tree_path_length_eq_dist hT p hp
  by_cases h1 : r₂ ∈ p.support
  · have hp' : (p.takeUntil r₂ h1).IsPath := hp.takeUntil h1
    have hlt : (p.takeUntil r₂ h1).length < p.length := by
      have hlen := congrArg Walk.length (Walk.take_spec p h1)
      rw [Walk.length_append] at hlen
      have hpos : 0 < (p.dropUntil r₂ h1).length :=
        Nat.pos_of_ne_zero fun h0 => hr.ne.symm (Walk.eq_of_length_eq_zero h0)
      omega
    have heq : T.dist v r₂ = (p.takeUntil r₂ h1).length :=
      (tree_path_length_eq_dist hT _ hp').symm
    have htri : T.dist v r₁ ≤ T.dist v r₂ + T.dist r₂ r₁ := hT.connected.dist_triangle
    have h12 : T.dist r₂ r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr.symm
    right; omega
  · have hstep : (p.append (Walk.cons hr Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      have hsup : (p.append (Walk.cons hr Walk.nil)).support = p.support ++ [r₂] := by
        simp [Walk.support_append]
      rw [hsup, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton r₂, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy
      subst hxy
      exact h1 hx
    have hlen : (p.append (Walk.cons hr Walk.nil)).length = T.dist v r₂ :=
      tree_path_length_eq_dist hT _ hstep
    rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hplen] at hlen
    left; omega

private lemma tree_no_cross_edge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r₁ r₂ : V} (hr : T.Adj r₁ r₂)
    {u v : V} (huv : T.Adj u v)
    (hu : T.dist u r₂ = T.dist u r₁ + 1)
    (hv : T.dist v r₁ = T.dist v r₂ + 1) :
    u = r₁ ∧ v = r₂ := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u r₁
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path v r₂
  have hplen : p.length = T.dist u r₁ := tree_path_length_eq_dist hT p hp
  have hqlen : q.length = T.dist v r₂ := tree_path_length_eq_dist hT q hq
  have hp_side : ∀ x ∈ p.support, T.dist x r₂ = T.dist x r₁ + 1 := by
    intro x hx
    rcases tree_dist_adj_diff hT hr x with h | h
    · exact h
    · have h1 := tree_path_length_eq_dist hT (p.takeUntil x hx) (hp.takeUntil hx)
      have h2 := tree_path_length_eq_dist hT (p.dropUntil x hx) (hp.dropUntil hx)
      have hsum : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : T.dist u r₂ ≤ T.dist u x + T.dist x r₂ := hT.connected.dist_triangle
      omega
  have hq_side : ∀ x ∈ q.support, T.dist x r₁ = T.dist x r₂ + 1 := by
    intro x hx
    rcases tree_dist_adj_diff hT hr x with h | h
    · have h1 := tree_path_length_eq_dist hT (q.takeUntil x hx) (hq.takeUntil hx)
      have h2 := tree_path_length_eq_dist hT (q.dropUntil x hx) (hq.dropUntil hx)
      have hsum : (q.takeUntil x hx).length + (q.dropUntil x hx).length = q.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have htri : T.dist v r₁ ≤ T.dist v x + T.dist x r₁ := hT.connected.dist_triangle
      omega
    · exact h
  have hdisj : ∀ x, x ∈ p.support → x ∉ q.support := by
    intro x hxp hxq
    have h1 := hp_side x hxp
    have h2 := hq_side x hxq
    omega
  have hw : (p.reverse.append (Walk.cons huv q)).IsPath := by
    rw [Walk.isPath_def]
    have hsup : (p.reverse.append (Walk.cons huv q)).support = p.reverse.support ++ q.support := by
      rw [Walk.support_append]
      simp [Walk.support_cons]
    rw [hsup, List.nodup_append]
    refine ⟨hp.reverse.support_nodup, hq.support_nodup, ?_⟩
    intro x hxp y hyq hxy
    subst hxy
    rw [Walk.support_reverse, List.mem_reverse] at hxp
    exact hdisj x hxp hyq
  have hlen : (p.reverse.append (Walk.cons huv q)).length = T.dist r₁ r₂ :=
    tree_path_length_eq_dist hT _ hw
  have h12 : T.dist r₁ r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr
  rw [Walk.length_append, Walk.length_reverse, Walk.length_cons, hplen, hqlen, h12] at hlen
  have hu0 : T.dist u r₁ = 0 := by omega
  have hv0 : T.dist v r₂ = 0 := by omega
  exact ⟨(SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hu0,
         (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hv0⟩

private lemma tree_diam5_central_edge {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hdiam : T.diam ≤ 5) :
    ∃ r₁ r₂ : Fin (k + 1), T.Adj r₁ r₂ ∧
      ∀ v : Fin (k + 1), T.dist v r₁ ≤ 2 ∨ T.dist v r₂ ≤ 2 := by
  classical
  have hnonempty : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨a, b⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin (k + 1) × Fin (k + 1) => T.dist p.1 p.2) hnonempty
  set d := T.dist a b
  have hediam_ne : T.ediam ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1))
    unfold SimpleGraph.ediam
    refine iSup_le fun u => iSup_le fun v => ?_
    obtain ⟨w, hw, _⟩ := hT.existsUnique_path u v
    have hlen : w.length ≤ k + 1 := by
      have h1 : w.support.length ≤ Fintype.card (Fin (k + 1)) := hw.support_nodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at h1
      omega
    exact (SimpleGraph.edist_le w).trans (by exact_mod_cast hlen)
  have hd_le_diam : d ≤ T.diam := SimpleGraph.dist_le_diam hediam_ne
  have hd_le5 : d ≤ 5 := hd_le_diam.trans hdiam
  have hd_pos : 1 ≤ d := by
    have h01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpos01 : 0 < T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      by_contra h0
      have hz : T.dist ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by omega
      exact h01 ((SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp hz)
    have hle := hmax (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_univ _)
    dsimp only at hle
    omega
  obtain ⟨p0, hp0_len⟩ := hT.connected.exists_walk_length_eq_dist a b
  let p := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = d := by
    have h1 : p.length ≤ p0.length := p0.length_bypass_le_length
    have h2 : d ≤ p.length := SimpleGraph.dist_le p
    omega
  let m := d / 2
  have hm1 : m + 1 ≤ p.length := by omega
  let r₁ := p.getVert m
  let r₂ := p.getVert (m + 1)
  have hr_adj : T.Adj r₁ r₂ := p.adj_getVert_succ (by omega)
  refine ⟨r₁, r₂, hr_adj, fun v => ?_⟩
  have hI_ne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image (Finset.range (d + 1)) (fun j => T.dist v (p.getVert j)) hI_ne
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  obtain ⟨q0, hq0_len⟩ := hT.connected.exists_walk_length_eq_dist v (p.getVert i)
  let q := q0.bypass
  have hq_path : q.IsPath := q0.bypass_isPath
  have hq_len : q.length = T.dist v (p.getVert i) := by
    have h1 : q.length ≤ q0.length := q0.length_bypass_le_length
    have h2 : T.dist v (p.getVert i) ≤ q.length := SimpleGraph.dist_le q
    omega
  have hmeet : ∀ x ∈ q.support, x ∈ p.support → x = p.getVert i := by
    intro x hxq hxp
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
    have hj_d : j ≤ d := by omega
    have hle_min : T.dist v (p.getVert i) ≤ T.dist v (p.getVert j) :=
      hi_min j (Finset.mem_range.mpr (by omega))
    have htake : (q.takeUntil (p.getVert j) hxq).length = T.dist v (p.getVert j) :=
      tree_path_length_eq_dist hT _ (hq_path.takeUntil hxq)
    have hsum : (q.takeUntil (p.getVert j) hxq).length +
        (q.dropUntil (p.getVert j) hxq).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hdrop0 : (q.dropUntil (p.getVert j) hxq).length = 0 := by omega
    exact Walk.eq_of_length_eq_zero hdrop0
  have hpi_mem : p.getVert i ∈ p.support := Walk.getVert_mem_support p (by omega)
  have hp_inj : ∀ j₁ j₂, j₁ ≤ p.length → j₂ ≤ p.length → p.getVert j₁ = p.getVert j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have hnd := hp_path.support_nodup
    have h1 : p.getVert j₁ = p.support[j₁]'(by simp [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p hj₁
    have h2 : p.getVert j₂ = p.support[j₂]'(by simp [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p hj₂
    exact (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans (heq.trans h2))
  have htake_len : (p.takeUntil (p.getVert i) hpi_mem).length = i := by
    have hlen_le : (p.takeUntil (p.getVert i) hpi_mem).length ≤ p.length := by
      have hsum := congrArg Walk.length (Walk.take_spec p hpi_mem)
      rw [Walk.length_append] at hsum; omega
    have hmem : p.getVert (p.takeUntil (p.getVert i) hpi_mem).length = p.getVert i := by
      have h1 := Walk.getVert_append (p := p.takeUntil (p.getVert i) hpi_mem)
        (q := p.dropUntil (p.getVert i) hpi_mem) (i := (p.takeUntil (p.getVert i) hpi_mem).length)
      rw [Walk.take_spec, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero] at h1
      exact h1
    exact hp_inj _ _ hlen_le (by omega) hmem
  have hdrop_len : (p.dropUntil (p.getVert i) hpi_mem).length = d - i := by
    have hsum := congrArg Walk.length (Walk.take_spec p hpi_mem)
    rw [Walk.length_append, htake_len, hp_len] at hsum
    omega
  have hpath_a : (q.append (p.takeUntil (p.getVert i) hpi_mem).reverse).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    rw [List.nodup_append]
    refine ⟨hq_path.support_nodup, (hp_path.takeUntil hpi_mem).reverse.support_nodup.tail, ?_⟩
    intro x hxq y hy hxy
    subst hxy
    have hx_sub : x ∈ (p.takeUntil (p.getVert i) hpi_mem).support := by
      have := List.mem_of_mem_tail hy
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hx_p : x ∈ p.support := Walk.support_takeUntil_subset_support p hpi_mem hx_sub
    have hxeq : x = p.getVert i := hmeet x hxq hx_p
    subst hxeq
    have hnd := (hp_path.takeUntil hpi_mem).reverse.support_nodup
    have hcons : (p.takeUntil (p.getVert i) hpi_mem).reverse.support =
        p.getVert i :: (p.takeUntil (p.getVert i) hpi_mem).reverse.support.tail := by
      cases hsup : (p.takeUntil (p.getVert i) hpi_mem).reverse.support with
      | nil => exact absurd hsup (Walk.support_ne_nil _)
      | cons hd tl =>
        have hhd : hd = p.getVert i := by
          have := Walk.head_support (p.takeUntil (p.getVert i) hpi_mem).reverse
          simp [hsup] at this; exact this
        rw [hhd]; rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1 hy
  have hpath_b : (q.append (p.dropUntil (p.getVert i) hpi_mem)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    rw [List.nodup_append]
    refine ⟨hq_path.support_nodup, (hp_path.dropUntil hpi_mem).support_nodup.tail, ?_⟩
    intro x hxq y hy hxy
    subst hxy
    have hx_p : x ∈ p.support := Walk.support_dropUntil_subset_support p hpi_mem (List.mem_of_mem_tail hy)
    have hxeq : x = p.getVert i := hmeet x hxq hx_p
    subst hxeq
    have hnd := (hp_path.dropUntil hpi_mem).support_nodup
    have hcons : (p.dropUntil (p.getVert i) hpi_mem).support =
        p.getVert i :: (p.dropUntil (p.getVert i) hpi_mem).support.tail := by
      cases hsup : (p.dropUntil (p.getVert i) hpi_mem).support with
      | nil => exact absurd hsup (Walk.support_ne_nil _)
      | cons hd tl =>
        have hhd : hd = p.getVert i := by
          have := Walk.head_support (p.dropUntil (p.getVert i) hpi_mem)
          simp [hsup] at this; exact this
        rw [hhd]; rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1 hy
  have hda : q.length + i ≤ d := by
    have h1 := tree_path_length_eq_dist hT _ hpath_a
    rw [Walk.length_append, Walk.length_reverse, htake_len] at h1
    have h2 := hmax (v, a) (Finset.mem_univ _)
    dsimp only at h2
    omega
  have hdb : q.length + (d - i) ≤ d := by
    have h1 := tree_path_length_eq_dist hT _ hpath_b
    rw [Walk.length_append, hdrop_len] at h1
    have h2 := hmax (v, b) (Finset.mem_univ _)
    dsimp only at h2
    omega
  have hdist_getVert : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ p.length →
      T.dist (p.getVert j₁) (p.getVert j₂) ≤ j₂ - j₁ := by
    intro j₁ j₂ hle hj₂
    induction j₂ with
    | zero =>
      have : j₁ = 0 := by omega
      subst this; simp
    | succ j₂ ih =>
      by_cases hjeq : j₁ = j₂ + 1
      · subst hjeq; simp
      · have hle' : j₁ ≤ j₂ := by omega
        have h1 := ih hle' (by omega)
        have h2 : T.dist (p.getVert j₂) (p.getVert (j₂ + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
        have htri : T.dist (p.getVert j₁) (p.getVert (j₂ + 1)) ≤
            T.dist (p.getVert j₁) (p.getVert j₂) + T.dist (p.getVert j₂) (p.getVert (j₂ + 1)) :=
          hT.connected.dist_triangle
        omega
  by_cases him : i ≤ m
  · left
    have htri : T.dist v r₁ ≤ T.dist v (p.getVert i) + T.dist (p.getVert i) r₁ :=
      hT.connected.dist_triangle
    have hstep : T.dist (p.getVert i) r₁ ≤ m - i := hdist_getVert i m him (by omega)
    omega
  · right
    have htri : T.dist v r₂ ≤ T.dist v (p.getVert i) + T.dist (p.getVert i) r₂ :=
      hT.connected.dist_triangle
    have hstep : T.dist (p.getVert i) r₂ ≤ i - (m + 1) := by
      rw [SimpleGraph.dist_comm]
      exact hdist_getVert (m + 1) i (by omega) (by omega)
    omega

private structure Diam5Decomp {k : ℕ} (T : SimpleGraph (Fin (k + 1))) where
  r₁ : Fin (k + 1)
  r₂ : Fin (k + 1)
  V₁ : Finset (Fin (k + 1))
  V₂ : Finset (Fin (k + 1))
  W₁ : Finset (Fin (k + 1))
  W₂ : Finset (Fin (k + 1))
  par : Fin (k + 1) → Fin (k + 1)
  hr : T.Adj r₁ r₂
  hr_ne : r₁ ≠ r₂
  hV₁_mem : ∀ v, v ∈ V₁ ↔ T.dist v r₁ = 1 ∧ T.dist v r₂ = 2
  hV₂_mem : ∀ v, v ∈ V₂ ↔ T.dist v r₂ = 1 ∧ T.dist v r₁ = 2
  hW₁_mem : ∀ v, v ∈ W₁ ↔ T.dist v r₁ = 2 ∧ T.dist v r₂ = 3
  hW₂_mem : ∀ v, v ∈ W₂ ↔ T.dist v r₂ = 2 ∧ T.dist v r₁ = 3
  hpar₁ : ∀ w ∈ W₁, par w ∈ V₁ ∧ T.Adj w (par w) ∧ ∀ x, T.Adj w x → x = par w
  hpar₂ : ∀ w ∈ W₂, par w ∈ V₂ ∧ T.Adj w (par w) ∧ ∀ x, T.Adj w x → x = par w
  hV₁_adj : ∀ v ∈ V₁, T.Adj r₁ v ∧ ∀ x, T.Adj v x → x = r₁ ∨ (x ∈ W₁ ∧ par x = v)
  hV₂_adj : ∀ v ∈ V₂, T.Adj r₂ v ∧ ∀ x, T.Adj v x → x = r₂ ∨ (x ∈ W₂ ∧ par x = v)
  hr₁_adj : ∀ x, T.Adj r₁ x → x = r₂ ∨ x ∈ V₁
  hr₂_adj : ∀ x, T.Adj r₂ x → x = r₁ ∨ x ∈ V₂
  hcover : ∀ v : Fin (k + 1), v = r₁ ∨ v = r₂ ∨ v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ W₁ ∨ v ∈ W₂
  hcard : V₁.card + V₂.card + W₁.card + W₂.card + 2 = k + 1

private def Diam5Decomp.swap {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) : Diam5Decomp T where
  r₁ := D.r₂
  r₂ := D.r₁
  V₁ := D.V₂
  V₂ := D.V₁
  W₁ := D.W₂
  W₂ := D.W₁
  par := D.par
  hr := D.hr.symm
  hr_ne := D.hr_ne.symm
  hV₁_mem := D.hV₂_mem
  hV₂_mem := D.hV₁_mem
  hW₁_mem := D.hW₂_mem
  hW₂_mem := D.hW₁_mem
  hpar₁ := D.hpar₂
  hpar₂ := D.hpar₁
  hV₁_adj := D.hV₂_adj
  hV₂_adj := D.hV₁_adj
  hr₁_adj := D.hr₂_adj
  hr₂_adj := D.hr₁_adj
  hcover v := by rcases D.hcover v with h | h | h | h | h | h <;> tauto
  hcard := by linarith [D.hcard]

private lemma build_diam5_decomp {k : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hdiam : T.diam ≤ 5) :
    Nonempty (Diam5Decomp T) := by
  classical
  obtain ⟨r₁, r₂, hr, hdist2⟩ := tree_diam5_central_edge hk T hT hdiam
  let V₁ := Finset.univ.filter fun v => T.dist v r₁ = 1 ∧ T.dist v r₂ = 2
  let V₂ := Finset.univ.filter fun v => T.dist v r₂ = 1 ∧ T.dist v r₁ = 2
  let W₁ := Finset.univ.filter fun v => T.dist v r₁ = 2 ∧ T.dist v r₂ = 3
  let W₂ := Finset.univ.filter fun v => T.dist v r₂ = 2 ∧ T.dist v r₁ = 3
  have hcover : ∀ v, v = r₁ ∨ v = r₂ ∨ v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ W₁ ∨ v ∈ W₂ := by
    intro v
    rcases tree_dist_adj_diff hT hr v with h | h <;> rcases hdist2 v with hd | hd
    · by_cases h0 : T.dist v r₁ = 0
      · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp h0
      · by_cases h1 : T.dist v r₁ = 1
        · right; right; left; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · right; right; right; right; left; simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · by_cases h0 : T.dist v r₁ = 0
      · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp h0
      · right; right; left; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · by_cases h0 : T.dist v r₂ = 0
      · right; left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp h0
      · right; right; right; left; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · by_cases h0 : T.dist v r₂ = 0
      · right; left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp h0
      · by_cases h1 : T.dist v r₂ = 1
        · right; right; right; left; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · right; right; right; right; right; simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  -- Helper: adjacent vertices in a tree cannot be at equal distance from r
  have hadj_dist_ne : ∀ r u v, T.Adj u v → T.dist u r ≠ T.dist v r := by
    intro r u v huv heq
    rcases tree_dist_adj_diff hT huv r with h | h
    · rw [SimpleGraph.dist_comm (u := r) (v := v), SimpleGraph.dist_comm (u := r) (v := u)] at h; omega
    · rw [SimpleGraph.dist_comm (u := r) (v := v), SimpleGraph.dist_comm (u := r) (v := u)] at h; omega
  have hadj_dist_step : ∀ r u v, T.Adj u v →
      T.dist u r = T.dist v r + 1 ∨ T.dist v r = T.dist u r + 1 := by
    intro r u v huv
    have h1 : T.dist u r ≤ T.dist u v + T.dist v r := hT.connected.dist_triangle
    have h2 : T.dist v r ≤ T.dist v u + T.dist u r := hT.connected.dist_triangle
    have h3 : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
    have h4 : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm
    have hne := hadj_dist_ne r u v huv
    omega
  -- Unique neighbor of w ∈ W₁ (or W₂)
  have hW₁_ex : ∀ w ∈ W₁, ∃! x, T.Adj w x := by
    intro w hw
    have ⟨hd1, hd2⟩ : T.dist w r₁ = 2 ∧ T.dist w r₂ = 3 := by
      simpa only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w r₁
    rw [hd1] at hp
    cases p with
    | nil => simp at hp
    | cons hwx p1 =>
      cases p1 with
      | nil => simp at hp
      | cons hxr p2 =>
        cases p2 with
        | cons _ _ => simp at hp
        | nil =>
          rename_i x
          refine ⟨x, hwx, fun y hwy => ?_⟩
          have hy1 : T.dist y r₁ = 1 := by
            rcases hadj_dist_step r₁ w y hwy with h | h
            · omega
            · have hside_y : T.dist y r₂ = T.dist y r₁ + 1 := by
                rcases tree_dist_adj_diff hT hr y with hs | hs
                · exact hs
                · have ⟨hwr, _⟩ := tree_no_cross_edge hT hr hwy (by omega) hs
                  subst hwr; simp at hd1
              rcases hcover y with rfl | rfl | hy | hy | hy | hy
              · simp at h
              · have := SimpleGraph.dist_eq_one_iff_adj.mpr hr.symm; simp at hside_y
              · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
          have hyr : T.Adj y r₁ := SimpleGraph.dist_eq_one_iff_adj.mp hy1
          by_contra hne
          have px : (Walk.cons hwx (Walk.cons hxr Walk.nil)).IsPath := by
            rw [Walk.isPath_def]; simp [hwx.ne, hxr.ne, show w ≠ r₁ by intro h; subst h; simp at hd1]
          have py : (Walk.cons hwy (Walk.cons hyr Walk.nil)).IsPath := by
            rw [Walk.isPath_def]; simp [hwy.ne, hyr.ne, show w ≠ r₁ by intro h; subst h; simp at hd1]
          obtain ⟨_, _, huniq⟩ := hT.existsUnique_path w r₁
          have heq := (huniq _ py).trans (huniq _ px).symm
          injection heq with _ htail
          exact hne htail
  have hW₂_ex : ∀ w ∈ W₂, ∃! x, T.Adj w x := by
    intro w hw
    have ⟨hd2, hd1⟩ : T.dist w r₂ = 2 ∧ T.dist w r₁ = 3 := by
      simpa only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w r₂
    rw [hd2] at hp
    cases p with
    | nil => simp at hp
    | cons hwx p1 =>
      cases p1 with
      | nil => simp at hp
      | cons hxr p2 =>
        cases p2 with
        | cons _ _ => simp at hp
        | nil =>
          rename_i x
          refine ⟨x, hwx, fun y hwy => ?_⟩
          have hy2 : T.dist y r₂ = 1 := by
            rcases hadj_dist_step r₂ w y hwy with h | h
            · omega
            · have hside_y : T.dist y r₁ = T.dist y r₂ + 1 := by
                rcases tree_dist_adj_diff hT hr y with hs | hs
                · have ⟨_, hwr⟩ := tree_no_cross_edge hT hr hwy.symm hs (by omega)
                  subst hwr; simp at hd2
                · exact hs
              rcases hcover y with rfl | rfl | hy | hy | hy | hy
              · have := SimpleGraph.dist_eq_one_iff_adj.mpr hr; simp at hside_y
              · simp at h
              · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
              · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy; omega
          have hyr : T.Adj y r₂ := SimpleGraph.dist_eq_one_iff_adj.mp hy2
          by_contra hne
          have px : (Walk.cons hwx (Walk.cons hxr Walk.nil)).IsPath := by
            rw [Walk.isPath_def]; simp [hwx.ne, hxr.ne, show w ≠ r₂ by intro h; subst h; simp at hd2]
          have py : (Walk.cons hwy (Walk.cons hyr Walk.nil)).IsPath := by
            rw [Walk.isPath_def]; simp [hwy.ne, hyr.ne, show w ≠ r₂ by intro h; subst h; simp at hd2]
          obtain ⟨_, _, huniq⟩ := hT.existsUnique_path w r₂
          have heq := (huniq _ py).trans (huniq _ px).symm
          injection heq with _ htail
          exact hne htail
  let par : Fin (k + 1) → Fin (k + 1) := fun w =>
    if h1 : w ∈ W₁ then Classical.choose (hW₁_ex w h1)
    else if h2 : w ∈ W₂ then Classical.choose (hW₂_ex w h2)
    else r₁
  have hW₁_disj_W₂ : Disjoint W₁ W₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2; simp only [W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hpar₁ : ∀ w ∈ W₁, par w ∈ V₁ ∧ T.Adj w (par w) ∧ ∀ x, T.Adj w x → x = par w := by
    intro w hw
    have hspec := Classical.choose_spec (hW₁_ex w hw)
    have hpeq : par w = Classical.choose (hW₁_ex w hw) := dif_pos hw
    rw [hpeq]
    have hadj : T.Adj w (Classical.choose (hW₁_ex w hw)) := hspec.1
    have ⟨hd1, hd2⟩ : T.dist w r₁ = 2 ∧ T.dist w r₂ = 3 := by
      simpa only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    have hside : T.dist (Classical.choose (hW₁_ex w hw)) r₂ =
        T.dist (Classical.choose (hW₁_ex w hw)) r₁ + 1 := by
      rcases tree_dist_adj_diff hT hr (Classical.choose (hW₁_ex w hw)) with hs | hs
      · exact hs
      · have ⟨hwr, _⟩ := tree_no_cross_edge hT hr hadj (by omega) hs
        subst hwr; simp at hd1
    have hmem : Classical.choose (hW₁_ex w hw) ∈ V₁ := by
      rcases hadj_dist_step r₁ w _ hadj with h | h
      · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rcases hcover (Classical.choose (hW₁_ex w hw)) with h' | h' | h' | h' | h' | h'
        · rw [h'] at h; simp at h
        · rw [h'] at hside; simp at hside
        · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
    exact ⟨hmem, hadj, fun x hx => hspec.2 x hx⟩
  have hpar₂ : ∀ w ∈ W₂, par w ∈ V₂ ∧ T.Adj w (par w) ∧ ∀ x, T.Adj w x → x = par w := by
    intro w hw
    have hnot1 : w ∉ W₁ := Finset.disjoint_right.mp hW₁_disj_W₂ hw
    have hspec := Classical.choose_spec (hW₂_ex w hw)
    have hpeq : par w = Classical.choose (hW₂_ex w hw) := by simp [par, hnot1, hw]
    rw [hpeq]
    have hadj : T.Adj w (Classical.choose (hW₂_ex w hw)) := hspec.1
    have ⟨hd2, hd1⟩ : T.dist w r₂ = 2 ∧ T.dist w r₁ = 3 := by
      simpa only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    have hside : T.dist (Classical.choose (hW₂_ex w hw)) r₁ =
        T.dist (Classical.choose (hW₂_ex w hw)) r₂ + 1 := by
      rcases tree_dist_adj_diff hT hr (Classical.choose (hW₂_ex w hw)) with hs | hs
      · have ⟨_, hwr⟩ := tree_no_cross_edge hT hr hadj.symm hs (by omega)
        subst hwr; simp at hd2
      · exact hs
    have hmem : Classical.choose (hW₂_ex w hw) ∈ V₂ := by
      rcases hadj_dist_step r₂ w _ hadj with h | h
      · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rcases hcover (Classical.choose (hW₂_ex w hw)) with h' | h' | h' | h' | h' | h'
        · rw [h'] at hside; simp at hside
        · rw [h'] at h; simp at h
        · simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
        · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at h'; omega
    exact ⟨hmem, hadj, fun x hx => hspec.2 x hx⟩
  have hcard : V₁.card + V₂.card + W₁.card + W₂.card + 2 = k + 1 := by
    have huniv : Finset.univ = ({r₁, r₂} : Finset _) ∪ V₁ ∪ V₂ ∪ W₁ ∪ W₂ := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, true_iff]
      rcases hcover v with h | h | h | h | h | h <;> tauto
    have h12 : T.dist r₁ r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr
    have h21 : T.dist r₂ r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hr.symm
    have hd_r : ({r₁, r₂} : Finset _).card = 2 := Finset.card_pair hr.ne
    have hsum : (({r₁, r₂} : Finset _) ∪ V₁ ∪ V₂ ∪ W₁ ∪ W₂).card =
        ({r₁, r₂} : Finset _).card + V₁.card + V₂.card + W₁.card + W₂.card := by
      repeat rw [Finset.card_union_of_disjoint]
      all_goals
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          V₁, V₂, W₁, W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with (((rfl | rfl) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> simp_all
    have htot : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Finset.card_fin (k + 1)
    rw [huniv, hsum, hd_r] at htot
    omega
  refine ⟨⟨r₁, r₂, V₁, V₂, W₁, W₂, par, hr, hr.ne, ?_, ?_, ?_, ?_, hpar₁, hpar₂, ?_, ?_, ?_, ?_,
    hcover, hcard⟩⟩
  · intro v; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro v; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro v; simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro v; simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro v hv
    have ⟨hd1, hd2⟩ : T.dist v r₁ = 1 ∧ T.dist v r₂ = 2 := by
      simpa only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    refine ⟨(SimpleGraph.dist_eq_one_iff_adj.mp hd1).symm, fun x hvx => ?_⟩
    have hside : T.dist x r₂ = T.dist x r₁ + 1 := by
      rcases tree_dist_adj_diff hT hr x with hs | hs
      · exact hs
      · have ⟨hvr, _⟩ := tree_no_cross_edge hT hr hvx (by omega) hs
        subst hvr; simp at hd1
    rcases hadj_dist_step r₁ v x hvx with h | h
    · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp (by omega)
    · have hxW : x ∈ W₁ := by simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      right; exact ⟨hxW, ((hpar₁ x hxW).2.2 v hvx.symm).symm⟩
  · intro v hv
    have ⟨hd2, hd1⟩ : T.dist v r₂ = 1 ∧ T.dist v r₁ = 2 := by
      simpa only [V₂, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    refine ⟨(SimpleGraph.dist_eq_one_iff_adj.mp hd2).symm, fun x hvx => ?_⟩
    have hside : T.dist x r₁ = T.dist x r₂ + 1 := by
      rcases tree_dist_adj_diff hT hr x with hs | hs
      · have ⟨_, hvr⟩ := tree_no_cross_edge hT hr hvx.symm hs (by omega)
        subst hvr; simp at hd2
      · exact hs
    rcases hadj_dist_step r₂ v x hvx with h | h
    · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp (by omega)
    · have hxW : x ∈ W₂ := by simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      right; exact ⟨hxW, ((hpar₂ x hxW).2.2 v hvx.symm).symm⟩
  · intro x hrx
    have hd1 : T.dist x r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hrx.symm
    rcases tree_dist_adj_diff hT hr x with hs | hs
    · right; simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hd1, by omega⟩
    · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp (by omega)
  · intro x hrx
    have hd2 : T.dist x r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hrx.symm
    rcases tree_dist_adj_diff hT hr x with hs | hs
    · left; exact (SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp (by omega)
    · right; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hd2, by omega⟩

end TreeDecomp

section EmbeddingEngine

variable {n k : ℕ} {T : SimpleGraph (Fin (k + 1))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A partial embedding of `T` on domain `U` into `G`. -/
private structure PartEmb (T : SimpleGraph (Fin (k + 1))) (G : SimpleGraph (Fin n))
    (U : Finset (Fin (k + 1))) where
  f : Fin (k + 1) → Fin n
  hinj : Set.InjOn f U
  hadj : ∀ u ∈ U, ∀ v ∈ U, T.Adj u v → G.Adj (f u) (f v)

omit [DecidableRel G.Adj] in
private lemma PartEmb.toCopy {U : Finset (Fin (k + 1))} (E : PartEmb T G U)
    (hU : U = Finset.univ) : Nonempty (T.Copy G) := by
  refine ⟨⟨⟨E.f, fun {u v} huv => E.hadj u (by simp [hU]) v (by simp [hU]) huv⟩, ?_⟩⟩
  intro u v h
  exact E.hinj (by simp [hU]) (by simp [hU]) h

omit [DecidableRel G.Adj] in
/-- Extend a partial embedding by a single vertex `w ∉ U` whose only neighbor in `U` is `p ∈ U`,
into any free vertex `y ∈ G.neighborFinset (E.f p) \ U.image E.f`. -/
private def PartEmb.extendOne {U : Finset (Fin (k + 1))} (E : PartEmb T G U)
    {w p : Fin (k + 1)} (hw : w ∉ U) (hp : p ∈ U)
    (huniq : ∀ u ∈ U, T.Adj w u → u = p)
    {y : Fin n} (hy_adj : G.Adj (E.f p) y) (hy_new : y ∉ U.image E.f) :
    PartEmb T G (insert w U) where
  f := Function.update E.f w y
  hinj := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have hne : b ≠ a := fun h => hw (h ▸ hb)
      simp only [Function.update_self, Function.update_of_ne hne] at hab
      exact absurd (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩) hy_new
    · have hne : a ≠ b := fun h => hw (h ▸ ha)
      simp only [Function.update_self, Function.update_of_ne hne] at hab
      exact absurd (Finset.mem_image.mpr ⟨a, ha, hab⟩) hy_new
    · have hnea : a ≠ w := fun h => hw (h ▸ ha)
      have hneb : b ≠ w := fun h => hw (h ▸ hb)
      simp only [Function.update_of_ne hnea, Function.update_of_ne hneb] at hab
      exact E.hinj ha hb hab
  hadj := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (T.loopless.irrefl _ hab).elim
    · have hbp : b = p := huniq b hb hab
      subst hbp
      have hne : b ≠ a := fun h => hw (h ▸ hb)
      simp only [Function.update_self, Function.update_of_ne hne]
      exact hy_adj.symm
    · have hap : a = p := huniq a ha hab.symm
      subst hap
      have hne : a ≠ b := fun h => hw (h ▸ ha)
      simp only [Function.update_self, Function.update_of_ne hne]
      exact hy_adj
    · have hnea : a ≠ w := fun h => hw (h ▸ ha)
      have hneb : b ≠ w := fun h => hw (h ▸ hb)
      simp only [Function.update_of_ne hnea, Function.update_of_ne hneb]
      exact E.hadj a ha b hb hab

/-- Greedy leaf completion: if every vertex outside `U` is a leaf of `T` whose unique neighbor lies
in `U` and maps to a vertex of degree at least `k`, then `E` extends to a full copy of `T` in `G`. -/
private lemma PartEmb.extendLeaves {U : Finset (Fin (k + 1))} (E : PartEmb T G U)
    (hleaf : ∀ w ∉ U, ∃ p ∈ U, (∀ x, T.Adj w x → x = p) ∧ k ≤ G.degree (E.f p)) :
    Nonempty (T.Copy G) := by
  suffices ∀ m, ∀ (U : Finset (Fin (k + 1))) (E : PartEmb T G U),
      Uᶜ.card = m →
      (∀ w ∉ U, ∃ p ∈ U, (∀ x, T.Adj w x → x = p) ∧ k ≤ G.degree (E.f p)) →
      Nonempty (T.Copy G) by
    exact this Uᶜ.card U E rfl hleaf
  intro m
  induction m with
  | zero =>
    intro U E hm _
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hm
    exact E.toCopy hm
  | succ m ih =>
    intro U E hm hl
    have hne : Uᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw_c⟩ := hne
    have hw : w ∉ U := Finset.mem_compl.mp hw_c
    obtain ⟨p, hp, huniq, hdeg⟩ := hl w hw
    -- Find a neighbor of E.f p outside U.image E.f
    have hUcard : U.card + (m + 1) = k + 1 := by
      have := Finset.card_compl_add_card U
      rw [Fintype.card_fin] at this
      omega
    have hsub : (U.erase p).image E.f = (U.image E.f).erase (E.f p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨a, ⟨hap, haU⟩, rfl⟩
        exact ⟨fun h => hap (E.hinj haU hp h), ⟨a, haU, rfl⟩⟩
      · rintro ⟨hyp, ⟨a, haU, rfl⟩⟩
        exact ⟨a, ⟨fun h => hyp (by rw [h]), haU⟩, rfl⟩
    have hcard_avoid : (G.neighborFinset (E.f p) ∩ U.image E.f).card < k := by
      have hsub2 : G.neighborFinset (E.f p) ∩ U.image E.f ⊆ (U.erase p).image E.f := by
        intro y hy
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        rw [hsub, Finset.mem_erase]
        exact ⟨hy.1.ne.symm, hy.2⟩
      have h1 := Finset.card_le_card hsub2
      have h2 := Finset.card_image_le (s := U.erase p) (f := E.f)
      have h3 : (U.erase p).card = U.card - 1 := Finset.card_erase_of_mem hp
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    have hfree : (G.neighborFinset (E.f p) \ U.image E.f).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (G.neighborFinset (E.f p) \ U.image E.f).card +
          (G.neighborFinset (E.f p) ∩ U.image E.f).card = (G.neighborFinset (E.f p)).card :=
        Finset.card_sdiff_add_card_inter _ _
      rw [G.card_neighborFinset_eq_degree] at h1
      omega
    obtain ⟨y, hy⟩ := hfree
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    let E' := E.extendOne hw hp (fun u _ hu => huniq u hu) hy.1 hy.2
    refine ih (insert w U) E' ?_ ?_
    · have h1 : (insert w U)ᶜ.card = Uᶜ.card - 1 := by
        rw [Finset.compl_insert, Finset.card_erase_of_mem hw_c]
      omega
    · intro z hz
      have hzw : z ≠ w := fun h => hz (h ▸ Finset.mem_insert_self w U)
      have hzU : z ∉ U := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨pz, hpz, huniqz, hdegz⟩ := hl z hzU
      refine ⟨pz, Finset.mem_insert_of_mem hpz, huniqz, ?_⟩
      have hne_pw : pz ≠ w := fun h => hw (h ▸ hpz)
      change k ≤ G.degree (Function.update E.f w y pz)
      rw [Function.update_of_ne hne_pw]
      exact hdegz

/-- Extend a partial embedding on `U` by an independent set `S` (disjoint from `U`), mapping `S`
into target set `Y`, provided each `x ∈ S` has a unique neighbor `par x ∈ U` in `U ∪ S` and
`degIn G Y (E.f (par x))` exceeds the number of vertices of `U.image E.f ∩ G.neighborFinset (E.f (par x)) ∩ Y`
plus `|S| - 1`. -/
private lemma PartEmb.extendIndep {U S : Finset (Fin (k + 1))} (E : PartEmb T G U)
    (hdisj : Disjoint U S) (par : Fin (k + 1) → Fin (k + 1))
    (hpar_mem : ∀ x ∈ S, par x ∈ U)
    (huniq : ∀ x ∈ S, ∀ u ∈ U ∪ S, T.Adj x u → u = par x)
    (Y : Finset (Fin n))
    (hroom : ∀ x ∈ S, ((U.image E.f ∩ Y) ∩ G.neighborFinset (E.f (par x))).card + S.card ≤
      degIn G Y (E.f (par x))) :
    ∃ E' : PartEmb T G (U ∪ S),
      (∀ u ∈ U, E'.f u = E.f u) ∧ (∀ x ∈ S, E'.f x ∈ Y) := by
  suffices ∀ m, ∀ (S : Finset (Fin (k + 1))), S.card = m →
      Disjoint U S →
      (∀ x ∈ S, par x ∈ U) →
      (∀ x ∈ S, ∀ u ∈ U ∪ S, T.Adj x u → u = par x) →
      (∀ x ∈ S, ((U.image E.f ∩ Y) ∩ G.neighborFinset (E.f (par x))).card + S.card ≤
        degIn G Y (E.f (par x))) →
      ∃ E' : PartEmb T G (U ∪ S),
        (∀ u ∈ U, E'.f u = E.f u) ∧ (∀ x ∈ S, E'.f x ∈ Y) by
    exact this S.card S rfl hdisj hpar_mem huniq hroom
  intro m
  induction m with
  | zero =>
    intro S hm _ _ _ _
    rw [Finset.card_eq_zero] at hm; subst hm
    exact ⟨⟨E.f, by simpa using E.hinj, by simpa using E.hadj⟩,
      fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ m ih =>
    intro S hm hdisj' hpar' huniq' hroom'
    obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase w
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hwS]; omega
    have hS'sub : S' ⊆ S := Finset.erase_subset w S
    have hdisj_S' : Disjoint U S' := hdisj'.mono_right hS'sub
    obtain ⟨E₁, hE₁U, hE₁S'⟩ := ih S' hS'card hdisj_S'
      (fun x hx => hpar' x (hS'sub hx))
      (fun x hx u hu hxu => huniq' x (hS'sub hx) u
        (Finset.union_subset_union_right hS'sub hu) hxu)
      (fun x hx => by have := hroom' x (hS'sub hx); omega)
    have hw_not : w ∉ U ∪ S' := by
      rw [Finset.mem_union]; push Not
      exact ⟨Finset.disjoint_right.mp hdisj' hwS, Finset.notMem_erase w S⟩
    have hp_mem : par w ∈ U ∪ S' := Finset.mem_union_left _ (hpar' w hwS)
    have hfp : E₁.f (par w) = E.f (par w) := hE₁U (par w) (hpar' w hwS)
    -- Count used neighbors of E.f (par w) inside Y: at most from U + at most |S'| from S'
    have hused_sub : (G.neighborFinset (E₁.f (par w)) ∩ Y) ∩ (U ∪ S').image E₁.f ⊆
        ((U.image E.f ∩ Y) ∩ G.neighborFinset (E.f (par w))) ∪ S'.image E₁.f := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_image] at hy
      obtain ⟨⟨hyN, hyY⟩, ⟨a, ha, rfl⟩⟩ := hy
      rw [Finset.mem_union] at ha
      rcases ha with haU | haS'
      · have hEq : E₁.f a = E.f a := hE₁U a haU
        rw [hEq] at hyN hyY ⊢
        rw [hfp] at hyN
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, haU, rfl⟩, hyY⟩, hyN⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haS', rfl⟩)
    have hused_lt : ((G.neighborFinset (E₁.f (par w)) ∩ Y) ∩ (U ∪ S').image E₁.f).card <
        degIn G Y (E₁.f (par w)) := by
      have h1 := Finset.card_le_card hused_sub
      have h2 := Finset.card_union_le ((U.image E.f ∩ Y) ∩ G.neighborFinset (E.f (par w)))
        (S'.image E₁.f)
      have h3 := Finset.card_image_le (s := S') (f := E₁.f)
      have h4 := hroom' w hwS
      rw [hm] at h4
      rw [hfp] at h1 ⊢
      omega
    have hfree : ((G.neighborFinset (E₁.f (par w)) ∩ Y) \ (U ∪ S').image E₁.f).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset (E₁.f (par w)) ∩ Y)
        ((U ∪ S').image E₁.f)
      change _ + _ = degIn G Y (E₁.f (par w)) at h1
      omega
    obtain ⟨y, hy⟩ := hfree
    rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    let E₂ := E₁.extendOne hw_not hp_mem
      (fun u hu hwu => huniq' w hwS u (Finset.union_subset_union_right hS'sub hu) hwu)
      hy.1.1 hy.2
    have hdom : insert w (U ∪ S') = U ∪ S := by
      ext z; simp only [Finset.mem_insert, Finset.mem_union, S', Finset.mem_erase]
      by_cases hzw : z = w
      · subst hzw; simp [hwS]
      · simp [hzw]
    let E₂' : PartEmb T G (U ∪ S) := ⟨E₂.f, hdom ▸ E₂.hinj, hdom ▸ E₂.hadj⟩
    refine ⟨E₂', ?_, ?_⟩
    · intro u hu
      have hne : u ≠ w := fun h => hw_not (Finset.mem_union_left _ (h ▸ hu))
      change Function.update E₁.f w y u = E.f u
      rw [Function.update_of_ne hne, hE₁U u hu]
    · intro x hx
      change Function.update E₁.f w y x ∈ Y
      by_cases hxw : x = w
      · subst hxw; rw [Function.update_self]; exact hy.1.2
      · rw [Function.update_of_ne hxw]; exact hE₁S' x (Finset.mem_erase.mpr ⟨hxw, hx⟩)

omit [DecidableRel G.Adj] in
private def embedEdge {r₁ r₂ : Fin (k + 1)} (hr : T.Adj r₁ r₂)
    {u v : Fin n} (huv : G.Adj u v) :
    PartEmb T G ({r₁, r₂} : Finset (Fin (k + 1))) where
  f x := if x = r₁ then u else v
  hinj := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp [hr.ne.symm] at hab; exact (huv.ne hab).elim
    · simp [hr.ne.symm] at hab; exact (huv.ne hab.symm).elim
    · rfl
  hadj := by
    intro a ha b hb hab
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (T.loopless.irrefl _ hab).elim
    · simp [hr.ne.symm, huv]
    · simp [hr.ne.symm, huv.symm]
    · exact (T.loopless.irrefl _ hab).elim

end EmbeddingEngine

section MainProof

private lemma card_subset_le_children {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (D : Diam5Decomp T) {S : Finset (Fin (k + 1))}
    (hS : S ⊆ D.V₁.filter fun v => ∃ w ∈ D.W₁, D.par w = v) :
    S.card ≤ (D.W₁.filter fun w => D.par w ∈ S).card := by
  classical
  let ch : Fin (k + 1) → Fin (k + 1) := fun v =>
    if hv : ∃ w ∈ D.W₁, D.par w = v then Classical.choose hv else v
  refine Finset.card_le_card_of_injOn ch ?_ ?_
  · intro v hv
    have hmem := Finset.mem_filter.mp (hS hv)
    have hspec := Classical.choose_spec hmem.2
    simp only [Finset.mem_coe, Finset.mem_filter, ch, dif_pos hmem.2]
    have hv' : v ∈ S := Finset.mem_coe.mp hv
    exact ⟨hspec.1, by rw [hspec.2]; exact hv'⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Finset.mem_filter.mp (hS hv₁)).2
    have h2 := (Finset.mem_filter.mp (hS hv₂)).2
    simp only [ch, dif_pos h1, dif_pos h2] at heq
    rw [← (Classical.choose_spec h1).2, ← (Classical.choose_spec h2).2, heq]


private lemma diam5_disj {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (D : Diam5Decomp T) :
    Disjoint ({D.r₁, D.r₂} : Finset _) D.V₁ ∧
    Disjoint ({D.r₁, D.r₂} : Finset _) D.V₂ ∧
    Disjoint D.V₁ D.V₂ ∧
    Disjoint (({D.r₁, D.r₂} : Finset _) ∪ D.V₁ ∪ D.V₂) D.W₁ ∧
    Disjoint (({D.r₁, D.r₂} : Finset _) ∪ D.V₁ ∪ D.V₂) D.W₂ ∧
    Disjoint D.W₁ D.W₂ := by
  have h12 : T.dist D.r₁ D.r₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr D.hr
  have h21 : T.dist D.r₂ D.r₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr D.hr.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_insert, Finset.mem_singleton] at hx1
    have := (D.hV₁_mem x).mp hx2; rcases hx1 with rfl | rfl <;> simp_all
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_insert, Finset.mem_singleton] at hx1
    have := (D.hV₂_mem x).mp hx2; rcases hx1 with rfl | rfl <;> simp_all
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (D.hV₁_mem x).mp hx1; have h2 := (D.hV₂_mem x).mp hx2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have hW := (D.hW₁_mem x).mp hx2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with ((rfl | rfl) | h1) | h2
    · simp_all
    · simp_all
    · have := (D.hV₁_mem x).mp h1; omega
    · have := (D.hV₂_mem x).mp h2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have hW := (D.hW₂_mem x).mp hx2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with ((rfl | rfl) | h1) | h2
    · simp_all
    · simp_all
    · have := (D.hV₁_mem x).mp h1; omega
    · have := (D.hV₂_mem x).mp h2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (D.hW₁_mem x).mp hx1; have h2 := (D.hW₂_mem x).mp hx2; omega

/-- Embed `{r₁, r₂} ∪ S₁ ∪ S₂` with `S₁ ⊆ V₁` into `Y₁ ⊆ L` and `S₂ ⊆ V₂` into `L`, then finish
by greedy leaf completion. Covers the `S = ∅` case and Claims 1, 2, 10 uniformly. -/
private lemma embed_two_stars {n k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    {G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj]
    (D : Diam5Decomp T) (L : Finset (Fin n)) (hL_deg : ∀ x ∈ L, k ≤ G'.degree x)
    (S₁ S₂ : Finset (Fin (k + 1)))
    (hS₁_sub : S₁ ⊆ D.V₁) (hS₂_sub : S₂ ⊆ D.V₂)
    (hS₁_cov : ∀ w ∈ D.W₁, D.par w ∈ S₁) (hS₂_cov : ∀ w ∈ D.W₂, D.par w ∈ S₂)
    (Y₁ : Finset (Fin n)) (hY₁_L : Y₁ ⊆ L)
    {u v : Fin n} (huv : G'.Adj u v)
    (hu_need : S₁ = D.V₁ ∨ u ∈ L) (hv_need : S₂ = D.V₂ ∨ v ∈ L)
    (hdeg₁ : S₁.card + 1 ≤ degIn G' Y₁ u)
    (hdeg₂ : 1 + (if Disjoint Y₁ (G'.neighborFinset v) then 0 else S₁.card) + S₂.card ≤ degIn G' L v) :
    Nonempty (T.Copy G') := by
  classical
  obtain ⟨hd_r1, hd_r2, hd_12, hd_W1, hd_W2, _⟩ := diam5_disj D
  let E0 := embedEdge (G := G') D.hr huv
  obtain ⟨E1, hE1_eq, hE1_Y1⟩ := E0.extendIndep (hd_r1.mono_right hS₁_sub)
    (fun _ => D.r₁) (fun _ _ => Finset.mem_insert_self _ _)
    (fun x hx z hz hxz => by
      rcases (D.hV₁_adj x (hS₁_sub hx)).2 z hxz with rfl | ⟨hzW, _⟩
      · rfl
      · exfalso
        exact Finset.disjoint_left.mp hd_W1
          (by rw [Finset.mem_union] at hz; rcases hz with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hS₁_sub h))) hzW)
    Y₁
    (fun x _ => by
      have hfp : E0.f D.r₁ = u := by simp [E0, embedEdge]
      rw [hfp]
      have hsub : (({D.r₁, D.r₂} : Finset _).image E0.f ∩ Y₁) ∩ G'.neighborFinset u ⊆ {v} := by
        intro y hy
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy.1.1
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp [E0, embedEdge] at hy
        · simp [E0, embedEdge, D.hr_ne.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega)
  have hdisj2 : Disjoint (({D.r₁, D.r₂} : Finset _) ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_union] at hx1
    rcases hx1 with h | h
    · exact Finset.disjoint_left.mp hd_r2 h (hS₂_sub hx2)
    · exact Finset.disjoint_left.mp hd_12 (hS₁_sub h) (hS₂_sub hx2)
  obtain ⟨E2, hE2_eq, hE2_L⟩ := E1.extendIndep hdisj2 (fun _ => D.r₂)
    (fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun x hx z hz hxz => by
      rcases (D.hV₂_adj x (hS₂_sub hx)).2 z hxz with rfl | ⟨hzW, _⟩
      · rfl
      · exfalso
        rw [Finset.mem_union, Finset.mem_union] at hz
        rcases hz with (h | h) | h
        · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hzW
        · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hS₁_sub h))) hzW
        · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_right _ (hS₂_sub h)) hzW)
    L
    (fun x _ => by
      have hfp : E1.f D.r₂ = v := by
        rw [hE1_eq D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        simp [E0, embedEdge, D.hr_ne.symm]
      rw [hfp]
      by_cases hdisjY : Disjoint Y₁ (G'.neighborFinset v)
      · rw [if_pos hdisjY] at hdeg₂
        have hsub : ((({D.r₁, D.r₂} : Finset _) ∪ S₁).image E1.f ∩ L) ∩ G'.neighborFinset v ⊆ {u} := by
          intro y hy
          rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy.1.1
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with (rfl | rfl) | h1
          · rw [hE1_eq D.r₁ (Finset.mem_insert_self _ _)]; simp [E0, embedEdge]
          · rw [hfp] at hy; exact (G'.loopless.irrefl _ hy.2).elim
          · exact (Finset.disjoint_left.mp hdisjY (hE1_Y1 a h1)
              ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy.2)).elim
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      · rw [if_neg hdisjY] at hdeg₂
        have hsub : ((({D.r₁, D.r₂} : Finset _) ∪ S₁).image E1.f ∩ L) ∩ G'.neighborFinset v ⊆
            ({D.r₁} ∪ S₁).image E1.f := by
          intro y hy
          rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy.1.1
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with (rfl | rfl) | h1
          · exact Finset.mem_image.mpr ⟨D.r₁, Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl⟩
          · rw [hfp] at hy; exact (G'.loopless.irrefl _ hy.2).elim
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_union_right _ h1, rfl⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hle2 := Finset.card_union_le ({D.r₁} : Finset _) S₁
        rw [Finset.card_singleton] at hle2
        omega)
  refine E2.extendLeaves fun w hw => ?_
  rcases D.hcover w with rfl | rfl | hw1 | hw2 | hwW1 | hwW2
  · exact absurd (by simp) hw
  · exact absurd (by simp) hw
  · have hnot : w ∉ S₁ := fun h => hw (by simp [h])
    rcases hu_need with rfl | huL
    · exact absurd hw1 hnot
    · have hfu : E2.f D.r₁ = u := by
        rw [hE2_eq D.r₁ (by simp), hE1_eq D.r₁ (by simp)]; simp [E0, embedEdge]
      refine ⟨D.r₁, by simp, fun y hwy => ?_, hfu ▸ hL_deg u huL⟩
      rcases (D.hV₁_adj w hw1).2 y hwy with rfl | ⟨hyW, hyp⟩
      · rfl
      · exact absurd (hyp ▸ hS₁_cov y hyW) hnot
  · have hnot : w ∉ S₂ := fun h => hw (by simp [h])
    rcases hv_need with rfl | hvL
    · exact absurd hw2 hnot
    · have hfv : E2.f D.r₂ = v := by
        rw [hE2_eq D.r₂ (by simp), hE1_eq D.r₂ (by simp)]; simp [E0, embedEdge, D.hr_ne.symm]
      refine ⟨D.r₂, by simp, fun y hwy => ?_, hfv ▸ hL_deg v hvL⟩
      rcases (D.hV₂_adj w hw2).2 y hwy with rfl | ⟨hyW, hyp⟩
      · rfl
      · exact absurd (hyp ▸ hS₂_cov y hyW) hnot
  · obtain ⟨_, _, huniq⟩ := D.hpar₁ w hwW1
    have hpS : D.par w ∈ S₁ := hS₁_cov w hwW1
    have hfeq : E2.f (D.par w) = E1.f (D.par w) := hE2_eq _ (by simp [hpS])
    exact ⟨D.par w, by simp [hpS], huniq, hfeq ▸ hL_deg _ (hY₁_L (hE1_Y1 _ hpS))⟩
  · obtain ⟨_, _, huniq⟩ := D.hpar₂ w hwW2
    have hpS : D.par w ∈ S₂ := hS₂_cov w hwW2
    exact ⟨D.par w, by simp [hpS], huniq, hL_deg _ (hE2_L _ hpS)⟩

/-- Embed `r₁ ↦ u ∈ L`, `r₂ ↦ v`, `V₁'` into `C ∪ L`, then `W₁^C ∪ S₂` into `L`, and finish by
greedy leaf completion. Covers Claims 4, 7, and 8 uniformly without any case split! -/
private lemma embed_via_CL {n k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    {G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj]
    (D : Diam5Decomp T) (L C : Finset (Fin n))
    (hC_disj_L : Disjoint C L) (hL_deg : ∀ x ∈ L, k ≤ G'.degree x)
    (S₂ : Finset (Fin (k + 1))) (hS₂_sub : S₂ ⊆ D.V₂) (hS₂_cov : ∀ w ∈ D.W₂, D.par w ∈ S₂)
    {u v : Fin n} (huv : G'.Adj u v) (huL : u ∈ L) (hv_need : S₂ = D.V₂ ∨ v ∈ L)
    (hv_noC : ∀ c ∈ C, ¬ G'.Adj c v)
    (hdeg_u : (D.V₁.filter fun x => ∃ w ∈ D.W₁, D.par w = x).card + 1 ≤ degIn G' (C ∪ L) u)
    (hdeg_v : 1 + D.W₁.card + S₂.card ≤ degIn G' L v)
    (hdeg_C : ∀ c ∈ C, 1 + D.W₁.card + S₂.card ≤ degIn G' L c) :
    Nonempty (T.Copy G') := by
  classical
  obtain ⟨hd_r1, hd_r2, hd_12, hd_W1, hd_W2, hd_W12⟩ := diam5_disj D
  let V₁' : Finset (Fin (k + 1)) := D.V₁.filter fun x => ∃ w ∈ D.W₁, D.par w = x
  have hV₁'_sub : V₁' ⊆ D.V₁ := Finset.filter_subset _ _
  let E0 := embedEdge (G := G') D.hr huv
  obtain ⟨E1, hE1_eq, hE1_CL⟩ := E0.extendIndep (hd_r1.mono_right hV₁'_sub)
    (fun _ => D.r₁) (fun _ _ => Finset.mem_insert_self _ _)
    (fun x hx z hz hxz => by
      rcases (D.hV₁_adj x (hV₁'_sub hx)).2 z hxz with rfl | ⟨hzW, _⟩
      · rfl
      · exfalso
        exact Finset.disjoint_left.mp hd_W1
          (by rw [Finset.mem_union] at hz; rcases hz with h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hV₁'_sub h))) hzW)
    (C ∪ L)
    (fun x _ => by
      have hfp : E0.f D.r₁ = u := by simp [E0, embedEdge]
      rw [hfp]
      have hsub : (({D.r₁, D.r₂} : Finset _).image E0.f ∩ (C ∪ L)) ∩ G'.neighborFinset u ⊆ {v} := by
        intro y hy
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy.1.1
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp [E0, embedEdge] at hy
        · simp [E0, embedEdge, D.hr_ne.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      change V₁'.card + 1 ≤ degIn G' (C ∪ L) u at hdeg_u
      omega)
  let V₁C : Finset (Fin (k + 1)) := V₁'.filter fun x => E1.f x ∈ C
  let V₁L : Finset (Fin (k + 1)) := V₁'.filter fun x => E1.f x ∉ C
  let W₁C : Finset (Fin (k + 1)) := D.W₁.filter fun w => D.par w ∈ V₁C
  have hV₁L_le : V₁L.card ≤ (D.W₁ \ W₁C).card := by
    have h1 := card_subset_le_children D (S := V₁L) (Finset.filter_subset _ _)
    refine h1.trans (Finset.card_le_card fun w hw => ?_)
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_sdiff]
    refine ⟨hw.1, fun h => ?_⟩
    exact (Finset.mem_filter.mp hw.2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2
  have hW₁_split : W₁C.card + (D.W₁ \ W₁C).card = D.W₁.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsum_le : V₁L.card + W₁C.card ≤ D.W₁.card := by omega
  have hdisj_WC_S2 : Disjoint W₁C S₂ :=
    hd_W1.symm.mono (Finset.filter_subset _ _) (hS₂_sub.trans Finset.subset_union_right)
  let S_ext := W₁C ∪ S₂
  have hdisj_U1_Sext : Disjoint (({D.r₁, D.r₂} : Finset _) ∪ V₁') S_ext := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_union] at hx2
    rcases hx2 with hW | hS2
    · exact Finset.disjoint_left.mp hd_W1
        (by rw [Finset.mem_union] at hx1; rcases hx1 with h | h
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hV₁'_sub h)))
        (Finset.filter_subset _ _ hW)
    · rw [Finset.mem_union] at hx1
      rcases hx1 with h | h
      · exact Finset.disjoint_left.mp hd_r2 h (hS₂_sub hS2)
      · exact Finset.disjoint_left.mp hd_12 (hV₁'_sub h) (hS₂_sub hS2)
  let par₂ : Fin (k + 1) → Fin (k + 1) := fun x => if x ∈ W₁C then D.par x else D.r₂
  obtain ⟨E2, hE2_eq, hE2_L⟩ := E1.extendIndep hdisj_U1_Sext par₂
    (fun x hx => by
      rw [Finset.mem_union] at hx
      rcases hx with hW | hS2
      · simp only [par₂, if_pos hW]
        exact Finset.mem_union_right _ (Finset.filter_subset _ _ (Finset.mem_filter.mp hW).2)
      · have hnot : x ∉ W₁C := Finset.disjoint_right.mp hdisj_WC_S2 hS2
        simp only [par₂, if_neg hnot]
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun x hx z hz hxz => by
      rw [Finset.mem_union] at hx
      rcases hx with hW | hS2
      · simp only [par₂, if_pos hW]
        exact (D.hpar₁ x (Finset.filter_subset _ _ hW)).2.2 z hxz
      · have hnot : x ∉ W₁C := Finset.disjoint_right.mp hdisj_WC_S2 hS2
        simp only [par₂, if_neg hnot]
        rcases (D.hV₂_adj x (hS₂_sub hS2)).2 z hxz with rfl | ⟨hzW2, _⟩
        · rfl
        · exfalso
          rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hz
          rcases hz with (h | h) | (h | h)
          · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hzW2
          · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hV₁'_sub h))) hzW2
          · exact Finset.disjoint_left.mp hd_W12 (Finset.filter_subset _ _ h) hzW2
          · exact Finset.disjoint_left.mp hd_W2 (Finset.mem_union_right _ (hS₂_sub h)) hzW2)
    L
    (fun x hx => by
      have hfp_not_adj_v : ¬ G'.Adj (E1.f (par₂ x)) v := by
        rw [Finset.mem_union] at hx
        rcases hx with hW | hS2
        · simp only [par₂, if_pos hW]
          exact hv_noC _ (Finset.mem_filter.mp (Finset.mem_filter.mp hW).2).2
        · have hnot : x ∉ W₁C := Finset.disjoint_right.mp hdisj_WC_S2 hS2
          simp only [par₂, if_neg hnot]
          rw [hE1_eq D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          simp [E0, embedEdge, D.hr_ne.symm]
      have hpdeg : 1 + D.W₁.card + S₂.card ≤ degIn G' L (E1.f (par₂ x)) := by
        rw [Finset.mem_union] at hx
        rcases hx with hW | hS2
        · simp only [par₂, if_pos hW]
          exact hdeg_C _ (Finset.mem_filter.mp (Finset.mem_filter.mp hW).2).2
        · have hnot : x ∉ W₁C := Finset.disjoint_right.mp hdisj_WC_S2 hS2
          simp only [par₂, if_neg hnot]
          rw [hE1_eq D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          simpa [E0, embedEdge, D.hr_ne.symm] using hdeg_v
      have hsub : ((({D.r₁, D.r₂} : Finset _) ∪ V₁').image E1.f ∩ L) ∩
          G'.neighborFinset (E1.f (par₂ x)) ⊆ ({D.r₁} ∪ V₁L).image E1.f := by
        intro y hy
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy.1.1
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with (rfl | rfl) | h1
        · exact Finset.mem_image.mpr ⟨D.r₁, Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl⟩
        · have hr2v : E1.f D.r₂ = v := by
            rw [hE1_eq D.r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            simp [E0, embedEdge, D.hr_ne.symm]
          rw [hr2v] at hy; exact (hfp_not_adj_v hy.2).elim
        · have ha_notC : E1.f a ∉ C := Finset.disjoint_right.mp hC_disj_L hy.1.2
          exact Finset.mem_image.mpr ⟨a, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, ha_notC⟩), rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hle2 := Finset.card_union_le ({D.r₁} : Finset _) V₁L
      rw [Finset.card_singleton] at hle2
      have hSext : S_ext.card = W₁C.card + S₂.card := Finset.card_union_of_disjoint hdisj_WC_S2
      omega)
  refine E2.extendLeaves fun w hw => ?_
  rcases D.hcover w with rfl | rfl | hw1 | hw2 | hwW1 | hwW2
  · exact absurd (by simp) hw
  · exact absurd (by simp) hw
  · have hnot : w ∉ V₁' := fun h => hw (by simp [h])
    have hfu : E2.f D.r₁ = u := by
      rw [hE2_eq D.r₁ (by simp), hE1_eq D.r₁ (by simp)]; simp [E0, embedEdge]
    refine ⟨D.r₁, by simp, fun y hwy => ?_, hfu ▸ hL_deg u huL⟩
    rcases (D.hV₁_adj w hw1).2 y hwy with rfl | ⟨hyW, hyp⟩
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨hw1, y, hyW, hyp⟩) hnot
  · have hnot : w ∉ S₂ := fun h => hw (by simp [S_ext, h])
    rcases hv_need with rfl | hvL
    · exact absurd hw2 hnot
    · have hfv : E2.f D.r₂ = v := by
        rw [hE2_eq D.r₂ (by simp), hE1_eq D.r₂ (by simp)]; simp [E0, embedEdge, D.hr_ne.symm]
      refine ⟨D.r₂, by simp, fun y hwy => ?_, hfv ▸ hL_deg v hvL⟩
      rcases (D.hV₂_adj w hw2).2 y hwy with rfl | ⟨hyW, hyp⟩
      · rfl
      · exact absurd (hyp ▸ hS₂_cov y hyW) hnot
  · obtain ⟨hpV, _, huniq⟩ := D.hpar₁ w hwW1
    have hp' : D.par w ∈ V₁' := Finset.mem_filter.mpr ⟨hpV, w, hwW1, rfl⟩
    have hnotC : D.par w ∉ V₁C := fun h =>
      hw (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwW1, h⟩)))
    have hpL : E1.f (D.par w) ∈ L := by
      have hcl := hE1_CL (D.par w) hp'
      rw [Finset.mem_union] at hcl
      exact hcl.resolve_left fun hC => hnotC (Finset.mem_filter.mpr ⟨hp', hC⟩)
    have hfeq : E2.f (D.par w) = E1.f (D.par w) :=
      hE2_eq _ (Finset.mem_union_right _ hp')
    exact ⟨D.par w, by simp [hp'], huniq, hfeq ▸ hL_deg _ hpL⟩
  · obtain ⟨_, _, huniq⟩ := D.hpar₂ w hwW2
    have hpS : D.par w ∈ S₂ := hS₂_cov w hwW2
    have hpL : E2.f (D.par w) ∈ L := hE2_L _ (Finset.mem_union_right _ hpS)
    exact ⟨D.par w, Finset.mem_union_right _ (Finset.mem_union_right _ hpS), huniq, hL_deg _ hpL⟩

/-- Core Piguet–Stein proof for trees of diameter ≤ 5 on `k + 1` vertices (`k ≥ 4`). -/
private theorem lks_diam5 {n k : ℕ} (hk : 4 ≤ k) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hhalf : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hdiam : T.diam ≤ 5) :
    Nonempty (T.Copy G) := by
  classical
  let L₀ : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  let G' := deleteSS G L₀
  suffices hcopy : Nonempty (T.Copy G') by
    rcases hcopy with ⟨c⟩
    exact ⟨⟨⟨c.toHom, fun {u v} huv => deleteSS_le G L₀ (c.toHom.map_adj huv)⟩, c.injective⟩⟩
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G'.degree v
  have hL_eq : L = L₀ := by
    ext v
    simp only [L, L₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv; exact hv.trans (deleteSS_degree_le G L₀ v)
    · intro hv; rw [deleteSS_degree_of_mem G L₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)]; exact hv
  have hhalf' : n ≤ 2 * L.card := hL_eq ▸ hhalf
  let S : Finset (Fin n) := Lᶜ
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G'.Adj u v := by
    intro u hu v hv
    rw [Finset.mem_compl, hL_eq] at hu hv
    exact deleteSS_indep G L₀ hu hv
  have hL_deg : ∀ v ∈ L, k ≤ G'.degree v := fun v hv => (Finset.mem_filter.mp hv).2
  have hS_deg : ∀ v ∈ S, G'.degree v < k := by
    intro v hv; rw [Finset.mem_compl, Finset.mem_filter] at hv; simp at hv; exact hv
  obtain ⟨D₀⟩ := build_diam5_decomp (by omega) T hT hdiam
  have hD_ex : ∃ D : Diam5Decomp T, 2 * (D.V₂.card + D.W₁.card) < k := by
    by_cases h : 2 * (D₀.V₂.card + D₀.W₁.card) < k
    · exact ⟨D₀, h⟩
    · refine ⟨D₀.swap, ?_⟩
      change 2 * (D₀.V₁.card + D₀.W₂.card) < k
      have := D₀.hcard
      omega
  obtain ⟨D, hRQ⟩ := hD_ex
  -- Handle S = ∅ via embed_two_stars
  by_cases hS_empty : S = ∅
  · have hL_univ : L = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hxS : x ∈ S := Finset.mem_compl.mpr hx
      rw [hS_empty] at hxS
      exact Finset.notMem_empty x hxS
    let u₀ : Fin n := ⟨0, by omega⟩
    have hu_deg : k ≤ G'.degree u₀ := hL_deg _ (by simp [hL_univ])
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G'.card_neighborFinset_eq_degree]; omega :
      0 < (G'.neighborFinset u₀).card)
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hv_deg : k ≤ G'.degree v := hL_deg _ (by simp [hL_univ])
    have := D.hcard
    refine embed_two_stars D L hL_deg D.V₁ D.V₂ (subset_refl _) (subset_refl _)
      (fun w hw => (D.hpar₁ w hw).1) (fun w hw => (D.hpar₂ w hw).1)
      L (subset_refl _) hv (Or.inl rfl) (Or.inl rfl) ?_ ?_
    · rw [hL_univ, degIn_univ]; omega
    · rw [hL_univ, degIn_univ]; split <;> omega
  -- S is nonempty; proceed by contradiction
  by_contra hno
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  let V₁' : Finset (Fin (k + 1)) := D.V₁.filter fun v => ∃ w ∈ D.W₁, D.par w = v
  let V₂' : Finset (Fin (k + 1)) := D.V₂.filter fun v => ∃ w ∈ D.W₂, D.par w = v
  have hV₁'_sub : V₁' ⊆ D.V₁ := Finset.filter_subset _ _
  have hV₂'_sub : V₂' ⊆ D.V₂ := Finset.filter_subset _ _
  have hV₁'_cov : ∀ w ∈ D.W₁, D.par w ∈ V₁' := fun w hw => Finset.mem_filter.mpr ⟨(D.hpar₁ w hw).1, w, hw, rfl⟩
  have hV₂'_cov : ∀ w ∈ D.W₂, D.par w ∈ V₂' := fun w hw => Finset.mem_filter.mpr ⟨(D.hpar₂ w hw).1, w, hw, rfl⟩
  have hV₁'_le_W₁ : V₁'.card ≤ D.W₁.card :=
    (card_subset_le_children D (subset_refl _)).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hV₂'_le_V₂ : V₂'.card ≤ D.V₂.card := Finset.card_le_card hV₂'_sub
  have hP'Q : 2 * (V₁'.card + D.V₂.card) < k := by omega
  let A : Finset (Fin n) := L.filter fun v => 2 * degIn G' L v < k
  let B : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G' L v
  let C : Finset (Fin n) := S.filter fun v => k ≤ 2 * degIn G' L v
  let Dset : Finset (Fin n) := S.filter fun v => 2 * degIn G' L v < k
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v h1 h2; simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hAB_union : A ∪ B = L := by
    ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    by_cases h : v ∈ L <;> [simp [h]; simp [h]]; omega
  have hCD_disj : Disjoint C Dset := by
    rw [Finset.disjoint_left]; intro v h1 h2; simp only [C, Dset, Finset.mem_filter] at h1 h2; omega
  have hCD_union : C ∪ Dset = S := by
    ext v; simp only [C, Dset, Finset.mem_union, Finset.mem_filter]
    by_cases h : v ∈ S <;> [simp [h]; simp [h]]; omega
  have hL_card_add : A.card + B.card = L.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hS_card_add : C.card + Dset.card = S.card := by
    rw [← Finset.card_union_of_disjoint hCD_disj, hCD_union]
  have hS_le_L : S.card ≤ L.card := by
    have h1 : S.card + L.card = n := by rw [Finset.card_compl_add_card L, Fintype.card_fin]
    omega
  have hC_disj_L : Disjoint C L :=
    Finset.disjoint_left.mpr fun v hvC hvL => (Finset.mem_compl.mp (Finset.mem_filter.mp hvC).1) hvL
  -- Claim 1 (eq:B): B is independent
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G'.Adj u v := by
    intro u hu v hv huv
    have huL : u ∈ L := (Finset.mem_filter.mp hu).1
    have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
    have hudeg : k ≤ 2 * degIn G' L u := (Finset.mem_filter.mp hu).2
    have hvdeg : k ≤ 2 * degIn G' L v := (Finset.mem_filter.mp hv).2
    exact hno (embed_two_stars D L hL_deg V₁' V₂' hV₁'_sub hV₂'_sub hV₁'_cov hV₂'_cov
      L (subset_refl _) huv (Or.inr huL) (Or.inr hvL) (by omega) (by split <;> omega))
  -- Claim 2 (eq:deg_B>k/4): N := N(B) ∩ L ⊆ A and ∀ v ∈ N, 4 * deg_B(v) < k
  let N : Finset (Fin n) := L.filter fun v => ∃ u ∈ B, G'.Adj v u
  have hN_sub_A : N ⊆ A := by
    intro v hv
    obtain ⟨hvL, u, huB, hvu⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp (hAB_union.symm ▸ hvL)).resolve_right fun hvB => hB_indep v hvB u huB hvu
  have hdegB_small : ∀ v ∈ N, 4 * degIn G' B v < k := by
    intro v hvN
    by_contra hge; push Not at hge
    have hvL : v ∈ L := (Finset.mem_filter.mp hvN).1
    have hBpos : 0 < degIn G' B v := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hBpos
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    have huB : u ∈ B := hu.2
    have huL : u ∈ L := (Finset.mem_filter.mp huB).1
    have hudeg : k ≤ 2 * degIn G' L u := (Finset.mem_filter.mp huB).2
    have hB_disj_Nu : Disjoint B (G'.neighborFinset u) := by
      rw [Finset.disjoint_left]; intro x hxB hxN
      exact hB_indep u huB x hxB ((SimpleGraph.mem_neighborFinset _ _ _).mp hxN)
    by_cases h1 : 4 * V₁'.card < k
    · exact hno (embed_two_stars D L hL_deg V₁' V₂' hV₁'_sub hV₂'_sub hV₁'_cov hV₂'_cov
        B (Finset.filter_subset _ _) hu.1 (Or.inr hvL) (Or.inr huL) (by omega)
        (by rw [if_pos hB_disj_Nu]; omega))
    · exact hno (embed_two_stars D.swap L hL_deg V₂' V₁' hV₂'_sub hV₁'_sub hV₂'_cov hV₁'_cov
        B (Finset.filter_subset _ _) hu.1 (Or.inr hvL) (Or.inr huL) (by omega)
        (by rw [if_pos hB_disj_Nu]; omega))
  -- Claim 3 (eq:N): 2 * |B| ≤ |N|
  have h2B_le_N : 2 * B.card ≤ N.card := by
    have hlow : 2 * k * B.card ≤ 4 * ∑ u ∈ B, degIn G' N u := by
      have h1 : ∑ _u ∈ B, k ≤ ∑ u ∈ B, 2 * degIn G' N u := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hdeg : k ≤ 2 * degIn G' L u := (Finset.mem_filter.mp hu).2
        have hNL : degIn G' L u ≤ degIn G' N u := by
          unfold degIn; refine Finset.card_le_card fun v hv => ?_
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv ⊢
          exact ⟨hv.1, Finset.mem_filter.mpr ⟨hv.2, u, hu, hv.1.symm⟩⟩
        omega
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
      nlinarith only [h1]
    have hhigh : 4 * ∑ v ∈ N, degIn G' B v ≤ k * N.card := by
      have h1 : ∑ v ∈ N, 4 * degIn G' B v ≤ ∑ _v ∈ N, k :=
        Finset.sum_le_sum fun v hv => (hdegB_small v hv).le
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1
      nlinarith only [h1]
    have hcomm := sum_degIn_comm G' B N
    have hkpos : 0 < k := by omega
    nlinarith only [hlow, hhigh, hcomm, hkpos]
  -- Claim 4 (eq:X-C_edge): X = B and e(B, C) = 0
  let CL : Finset (Fin n) := C ∪ L
  let X : Finset (Fin n) := L.filter fun v => k ≤ 2 * degIn G' CL v
  have hXC_zero : ∀ u ∈ X, ∀ v ∈ C, ¬ G'.Adj u v := by
    intro u huX v hvC huv
    have huL : u ∈ L := (Finset.mem_filter.mp huX).1
    have hu_deg : k ≤ 2 * degIn G' CL u := (Finset.mem_filter.mp huX).2
    have hvS : v ∈ S := (Finset.mem_filter.mp hvC).1
    have hv_deg : k ≤ 2 * degIn G' L v := (Finset.mem_filter.mp hvC).2
    exact hno (embed_via_CL D L C hC_disj_L hL_deg D.V₂ (subset_refl _) (fun w hw => (D.hpar₂ w hw).1)
      huv huL (Or.inl rfl) (fun c hc => hS_indep c (Finset.mem_filter.mp hc).1 v hvS)
      (by change V₁'.card + 1 ≤ degIn G' CL u; omega)
      (by omega)
      (fun c hc => by have := (Finset.mem_filter.mp hc).2; omega))
  have hX_eq_B : X = B := by
    apply Finset.Subset.antisymm
    · intro v hvX
      obtain ⟨hvL, hdeg⟩ := Finset.mem_filter.mp hvX
      have h0 : degIn G' C v = 0 := degIn_eq_zero G' fun c hc => hXC_zero v hvX c hc
      have hsplit := degIn_union_disjoint G' hC_disj_L v
      change degIn G' CL v = degIn G' C v + degIn G' L v at hsplit
      exact Finset.mem_filter.mpr ⟨hvL, by omega⟩
    · intro v hv
      obtain ⟨hvL, hdeg⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvL, hdeg.trans (Nat.mul_le_mul_left 2
        (degIn_mono G' Finset.subset_union_right v))⟩
  have hBC_zero : ∀ u ∈ B, ∀ v ∈ C, ¬ G'.Adj u v := fun u hu => hXC_zero u (hX_eq_B.symm ▸ hu)
  have hCL_disj_D : Disjoint CL Dset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxS : x ∈ S := (Finset.mem_filter.mp hx2).1
    rw [Finset.mem_union] at hx1
    rcases hx1 with hC | hL
    · exact Finset.disjoint_left.mp hCD_disj hC hx2
    · exact Finset.mem_compl.mp hxS hL
  have hCL_union_D : CL ∪ Dset = Finset.univ := by
    ext x; simp only [CL, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ L
    · exact Or.inl (Or.inr hx)
    · have hxS : x ∈ S := Finset.mem_compl.mpr hx
      rw [← hCD_union, Finset.mem_union] at hxS
      rcases hxS with h | h; exact Or.inl (Or.inl h); exact Or.inr h
  have hdeg_CL_D : ∀ v, degIn G' CL v + degIn G' Dset v = G'.degree v := by
    intro v; rw [← degIn_union_disjoint G' hCL_disj_D, hCL_union_D, degIn_univ]
  -- Claim 5 (eq:D): Dset is nonempty
  have hD_ne : Dset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hCS : C = S := by rw [← hCD_union, hemp, Finset.union_empty]
    obtain ⟨c, hcS⟩ := hS_ne
    have hcC : c ∈ C := hCS.symm ▸ hcS
    have hcdeg : 0 < degIn G' L c := by have := (Finset.mem_filter.mp hcC).2; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcdeg
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha
    have hanotX : a ∉ X := fun haX => hXC_zero a haX c hcC ha.1.symm
    have ha_small : 2 * degIn G' CL a < k := by
      by_contra hge; exact hanotX (Finset.mem_filter.mpr ⟨ha.2, by omega⟩)
    have htot := hdeg_CL_D a
    have hadeg := hL_deg a ha.2
    have hDdeg : 0 < degIn G' Dset a := by omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hDdeg
    rw [Finset.mem_inter, hemp] at hd
    exact Finset.notMem_empty d hd.2
  -- Claim 6 (eq:config-1): ∃ w ∈ N, k ≤ 4 * deg_{CL}(w)
  have hconfig1 : ∃ w ∈ N, k ≤ 4 * degIn G' CL w := by
    by_contra hall; push Not at hall
    have hlow : 2 * k * A.card + k * N.card ≤ 4 * ∑ v ∈ A, degIn G' Dset v := by
      have hsplit : ∑ v ∈ A, 4 * degIn G' Dset v =
          (∑ v ∈ A \ N, 4 * degIn G' Dset v) + ∑ v ∈ N, 4 * degIn G' Dset v := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hN_sub_A]
      have h1 : ∑ _v ∈ A \ N, 2 * k ≤ ∑ v ∈ A \ N, 4 * degIn G' Dset v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
        have hvL : v ∈ L := (Finset.mem_filter.mp hvA).1
        have hvnotX : v ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj hvA
        have hvCL : 2 * degIn G' CL v < k := by
          by_contra hge; exact hvnotX (Finset.mem_filter.mpr ⟨hvL, by omega⟩)
        have hd := hdeg_CL_D v; have hdk := hL_deg v hvL; omega
      have h2 : ∑ _v ∈ N, 3 * k ≤ ∑ v ∈ N, 4 * degIn G' Dset v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
        have hvCL := hall v hv; have hd := hdeg_CL_D v; have hdk := hL_deg v hvL; omega
      rw [Finset.sum_const, smul_eq_mul] at h1 h2
      rw [Finset.mul_sum, hsplit]
      have hAN : (A \ N).card + N.card = A.card := Finset.card_sdiff_add_card_eq_card hN_sub_A
      nlinarith only [h1, h2, hAN]
    have hhigh : 4 * ∑ d ∈ Dset, degIn G' A d < 2 * k * Dset.card := by
      have h1 : ∑ d ∈ Dset, 4 * degIn G' A d < ∑ _d ∈ Dset, 2 * k := by
        refine Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => ?_
        have hdL : 2 * degIn G' L d < k := (Finset.mem_filter.mp hd).2
        have hdA : degIn G' A d ≤ degIn G' L d := degIn_mono G' (Finset.filter_subset _ _) d
        omega
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1; nlinarith only [h1]
    have hcomm := sum_degIn_comm G' A Dset
    have hD_le_S : Dset.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hkpos : 0 < k := by omega
    nlinarith only [hlow, hhigh, hcomm, h2B_le_N, hL_card_add, hS_le_L, hD_le_S, hkpos]
  obtain ⟨w0, hw0N, hw0deg⟩ := hconfig1
  have hw0L : w0 ∈ L := (Finset.mem_filter.mp hw0N).1
  obtain ⟨u0, hu0B, hwu0⟩ := (Finset.mem_filter.mp hw0N).2
  have hu0L : u0 ∈ L := (Finset.mem_filter.mp hu0B).1
  have hu0deg : k ≤ 2 * degIn G' L u0 := (Finset.mem_filter.mp hu0B).2
  -- Claim 7 (eq:B-C): k ≤ 4 * |V₁'| (via embed_via_CL)
  have hV₁'_ge : k ≤ 4 * V₁'.card := by
    by_contra hlt; push Not at hlt
    exact hno (embed_via_CL D L C hC_disj_L hL_deg D.V₂ (subset_refl _) (fun w hw => (D.hpar₂ w hw).1)
      hwu0 hw0L (Or.inl rfl) (fun c hc h => hBC_zero u0 hu0B c hc h.symm)
      (by change V₁'.card + 1 ≤ degIn G' CL w0; omega)
      (by omega)
      (fun c hc => by have := (Finset.mem_filter.mp hc).2; omega))
  -- Corollary (eq:V2): 4 * |V₂| < k
  have hV₂_small : 4 * D.V₂.card < k := by omega
  -- Claim 8 (eq:P'US): k ≤ 2 * (|V₁'| + |W₂|) (via embed_via_CL on D.swap!)
  have hP'US : k ≤ 2 * (V₁'.card + D.W₂.card) := by
    by_contra hlt; push Not at hlt
    exact hno (embed_via_CL D.swap L C hC_disj_L hL_deg V₁' hV₁'_sub hV₁'_cov
      hwu0 hw0L (Or.inr hu0L) (fun c hc h => hBC_zero u0 hu0B c hc h.symm)
      (by change V₂'.card + 1 ≤ degIn G' CL w0; omega)
      (by change 1 + D.W₂.card + V₁'.card ≤ degIn G' L u0; omega)
      (fun c hc => by change 1 + D.W₂.card + V₁'.card ≤ degIn G' L c; have := (Finset.mem_filter.mp hc).2; omega))
  -- Claim 9 (eq:QP): 2 * (|V₁| + |V₂|) < k
  have hQP : 2 * (D.V₁.card + D.V₂.card) < k := by have := D.hcard; omega
  -- Claim 10 (eq:no-vertex): Ntilde := N(B ∪ C) ∩ L ⊆ A and ∀ v ∈ Ntilde, 4 * deg_L(v) < k
  let BC : Finset (Fin n) := B ∪ C
  let Ntilde : Finset (Fin n) := L.filter fun v => ∃ u ∈ BC, G'.Adj v u
  have hNtilde_sub_A : Ntilde ⊆ A := by
    intro v hv
    obtain ⟨hvL, u, huBC, hvu⟩ := Finset.mem_filter.mp hv
    refine (Finset.mem_union.mp (hAB_union.symm ▸ hvL)).resolve_right fun hvB => ?_
    rw [Finset.mem_union] at huBC
    rcases huBC with huB | huC
    · exact hB_indep v hvB u huB hvu
    · exact hBC_zero v hvB u huC hvu
  have hdegL_Ntilde : ∀ v ∈ Ntilde, 4 * degIn G' L v < k := by
    intro v hvN
    by_contra hge; push Not at hge
    obtain ⟨hvL, u, huBC, hvu⟩ := Finset.mem_filter.mp hvN
    have hudeg : k ≤ 2 * degIn G' L u := by
      rw [Finset.mem_union] at huBC
      rcases huBC with huB | huC
      · exact (Finset.mem_filter.mp huB).2
      · exact (Finset.mem_filter.mp huC).2
    exact hno (embed_two_stars D.swap L hL_deg D.V₂ D.V₁ (subset_refl _) (subset_refl _)
      (fun w hw => (D.hpar₂ w hw).1) (fun w hw => (D.hpar₁ w hw).1)
      L (subset_refl _) hvu (Or.inl rfl) (Or.inl rfl) (by omega) (by split <;> omega))
  -- Final double counting
  have hB_disj_C : Disjoint B C := hC_disj_L.symm.mono_left (Finset.filter_subset _ _)
  have h2BC_le_Ntilde : 2 * (B.card + C.card) ≤ Ntilde.card := by
    have hL_split : ∑ v ∈ L, 4 * degIn G' Dset v =
        (∑ v ∈ A \ Ntilde, 4 * degIn G' Dset v) +
        (∑ v ∈ Ntilde, 4 * degIn G' Dset v) +
        (∑ v ∈ B, 4 * degIn G' Dset v) := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
      congr 1
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have h1 : ∑ _v ∈ A \ Ntilde, 2 * k ≤ ∑ v ∈ A \ Ntilde, 4 * degIn G' Dset v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
      have hvL : v ∈ L := (Finset.mem_filter.mp hvA).1
      have hvnotX : v ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj hvA
      have hvCL : 2 * degIn G' CL v < k := by
        by_contra hge; exact hvnotX (Finset.mem_filter.mpr ⟨hvL, by omega⟩)
      have hd := hdeg_CL_D v; have hdk := hL_deg v hvL; omega
    have h2 : ∑ _v ∈ Ntilde, 3 * k ≤
        ∑ v ∈ Ntilde, (4 * degIn G' Dset v + 4 * degIn G' C v) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
      have hvdegL := hdegL_Ntilde v hv
      have hsplit := degIn_union_disjoint G' hC_disj_L v
      change degIn G' CL v = degIn G' C v + degIn G' L v at hsplit
      have hd := hdeg_CL_D v; have hdk := hL_deg v hvL; omega
    have h3 : ∑ _v ∈ B, 4 * k ≤
        ∑ v ∈ B, (4 * degIn G' Dset v + 4 * degIn G' Ntilde v) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
      have h0C : degIn G' C v = 0 := degIn_eq_zero G' fun c hc => hBC_zero v hv c hc
      have hL_to_Nt : degIn G' L v ≤ degIn G' Ntilde v := by
        unfold degIn; refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx ⊢
        exact ⟨hx.1, Finset.mem_filter.mpr ⟨hx.2, v, Finset.mem_union_left _ hv, hx.1.symm⟩⟩
      have hsplit := degIn_union_disjoint G' hC_disj_L v
      change degIn G' CL v = degIn G' C v + degIn G' L v at hsplit
      have hd := hdeg_CL_D v; have hdk := hL_deg v hvL; omega
    rw [Finset.sum_const, smul_eq_mul] at h1 h2 h3
    rw [Finset.sum_add_distrib] at h2 h3
    have hDL_hi : 4 * ∑ d ∈ Dset, degIn G' L d ≤ 2 * k * Dset.card := by
      have h := Finset.sum_le_sum (s := Dset) fun d hd =>
        show 4 * degIn G' L d ≤ 2 * k by have := (Finset.mem_filter.mp hd).2; omega
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h; nlinarith only [h]
    have hBC_Nt_eq : (∑ v ∈ Ntilde, degIn G' C v) + (∑ v ∈ B, degIn G' Ntilde v) =
        ∑ v ∈ Ntilde, degIn G' BC v := by
      rw [sum_degIn_comm G' B Ntilde, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [degIn_union_disjoint G' hB_disj_C, add_comm]
    have hBC_Nt_hi : 4 * ∑ v ∈ Ntilde, degIn G' BC v ≤ 2 * k * Ntilde.card := by
      have h := Finset.sum_le_sum (s := Ntilde) fun v hv => by
        have hvA := hNtilde_sub_A hv
        have hvL : v ∈ L := (Finset.mem_filter.mp hvA).1
        have hvnotX : v ∉ X := by rw [hX_eq_B]; exact Finset.disjoint_left.mp hAB_disj hvA
        have hvCL : 2 * degIn G' CL v < k := by
          by_contra hge; exact hvnotX (Finset.mem_filter.mpr ⟨hvL, by omega⟩)
        have hBCsub : BC ⊆ CL := Finset.union_subset
          (Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_right)
          Finset.subset_union_left
        have hle := degIn_mono G' hBCsub v
        show 4 * degIn G' BC v ≤ 2 * k; omega
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h; nlinarith only [h]
    have hcommDL := sum_degIn_comm G' L Dset
    have hANt : (A \ Ntilde).card + Ntilde.card = A.card :=
      Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    have hkpos : 0 < k := by omega
    simp only [← Finset.mul_sum] at hL_split h1 h2 h3
    nlinarith only [hL_split, h1, h2, h3, hDL_hi, hBC_Nt_eq, hBC_Nt_hi, hcommDL, hANt,
      hL_card_add, hS_card_add, hS_le_L, hkpos]
  have hAS_low : 2 * k * A.card + k * Ntilde.card ≤ 4 * ∑ v ∈ A, degIn G' S v := by
    have hsplit : ∑ v ∈ A, 4 * degIn G' S v =
        (∑ v ∈ A \ Ntilde, 4 * degIn G' S v) + ∑ v ∈ Ntilde, 4 * degIn G' S v := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNtilde_sub_A]
    have hLS : ∀ v, degIn G' L v + degIn G' S v = G'.degree v := by
      intro v
      rw [← degIn_union_disjoint G' disjoint_compl_right, Finset.union_compl, degIn_univ]
    have h1 : ∑ _v ∈ A \ Ntilde, 2 * k ≤ ∑ v ∈ A \ Ntilde, 4 * degIn G' S v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
      have hvL : v ∈ L := (Finset.mem_filter.mp hvA).1
      have hvdegL : 2 * degIn G' L v < k := (Finset.mem_filter.mp hvA).2
      have hdk := hL_deg v hvL; have hs := hLS v; omega
    have h2 : ∑ _v ∈ Ntilde, 3 * k ≤ ∑ v ∈ Ntilde, 4 * degIn G' S v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvL : v ∈ L := (Finset.mem_filter.mp hv).1
      have hvdegL := hdegL_Ntilde v hv
      have hdk := hL_deg v hvL; have hs := hLS v; omega
    rw [Finset.sum_const, smul_eq_mul] at h1 h2
    rw [Finset.mul_sum, hsplit]
    have hANt : (A \ Ntilde).card + Ntilde.card = A.card :=
      Finset.card_sdiff_add_card_eq_card hNtilde_sub_A
    nlinarith only [h1, h2, hANt]
  have hAS_high : 4 * ∑ u ∈ S, degIn G' A u < 2 * k * Dset.card + 4 * k * C.card := by
    have hsplit : ∑ u ∈ S, 4 * degIn G' A u =
        (∑ u ∈ Dset, 4 * degIn G' A u) + ∑ u ∈ C, 4 * degIn G' A u := by
      rw [← hCD_union, Finset.sum_union hCD_disj, add_comm]
    have h1 : ∑ u ∈ Dset, 4 * degIn G' A u < ∑ _u ∈ Dset, 2 * k := by
      refine Finset.sum_lt_sum_of_nonempty hD_ne fun d hd => ?_
      have hdL : 2 * degIn G' L d < k := (Finset.mem_filter.mp hd).2
      have hdA : degIn G' A d ≤ degIn G' L d := degIn_mono G' (Finset.filter_subset _ _) d
      omega
    have h2 : ∑ u ∈ C, 4 * degIn G' A u ≤ ∑ _u ∈ C, 4 * k := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      have hcdeg := hS_deg c hcS; have hle := degIn_le_degree G' A c; omega
    rw [Finset.sum_const, smul_eq_mul] at h1 h2
    rw [Finset.mul_sum, hsplit]
    nlinarith only [h1, h2]
  have hcommAS := sum_degIn_comm G' A S
  have hkpos : 0 < k := by omega
  nlinarith only [hAS_low, hAS_high, hcommAS, h2BC_le_Ntilde, hL_card_add, hS_card_add, hS_le_L, hkpos]

end MainProof

end LKS5

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1.H1 := by
  intro n k hk hn _ G _ _ hS T hT hdiam
  exact LKS5.lks_diam5 hk (by omega) G hS T hT hdiam
