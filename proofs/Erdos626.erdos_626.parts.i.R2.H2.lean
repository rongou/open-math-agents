import OMAReductions.R_Erdos626_erdos_626_parts_i_R2

-- Step Erdos626.erdos_626.parts.i.R2.H2: hypothesis H2 of reduction Erdos626.erdos_626.parts.i.R2
-- Credit: @geopi1
-- H2 := ∀ k : ℕ, 4 ≤ k → ∃ B : ℝ, ∀ i : ℕ, 0 < i →     (g k (2^i) : ℝ) ≤ B * i

namespace OMA.Erdos626R2H2

open SimpleGraph

private lemma exists_min_deg_ge_three_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      (∃ T ⊆ S, T.Nonempty ∧ ∀ v ∈ T, 3 ≤ (T.filter (G.Adj v)).card) ∨
        (G.induce (S : Set V)).Colorable 3 := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    right
    refine ⟨⟨fun x => Fin.mk 0 (by decide), ?_⟩⟩
    intro a _ _
    exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp hSe) a.1 a.2)
  | succ n ih =>
    intro S hS
    by_cases hne : S.Nonempty
    · by_cases hdeg : ∀ v ∈ S, 3 ≤ (S.filter (G.Adj v)).card
      · exact Or.inl ⟨S, Finset.Subset.rfl, hne, hdeg⟩
      · push Not at hdeg
        obtain ⟨v, hvS, hlt⟩ := hdeg
        have herase : (S.erase v).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hvS
          omega
        rcases ih (S.erase v) herase with ⟨T, hTsub, hTne, hTdeg⟩ | hc
        · exact Or.inl ⟨T, hTsub.trans (Finset.erase_subset v S), hTne, hTdeg⟩
        · right
          let c := hc.some
          let N : Finset ↥((S.erase v : Finset V) : Set V) :=
            Finset.univ.filter (fun u => G.Adj v u.1)
          have hN_card : N.card ≤ (S.filter (G.Adj v)).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun a _ b _ h => Subtype.ext h)
            intro u hu
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hu ⊢
            exact ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp u.2)).2, hu⟩
          have himg_lt : (N.image c).card < (Finset.univ : Finset (Fin 3)).card := by
            have h1 : (N.image c).card ≤ N.card := Finset.card_image_le
            have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
            omega
          obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
          refine ⟨⟨fun x =>
            if hx : x.1 = v then col
            else c ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩, ?_⟩⟩
          intro x y hxy
          change G.Adj x.1 y.1 at hxy
          by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
          · exfalso
            rw [hx, hy] at hxy
            exact G.loopless.irrefl v hxy
          · simp only [dif_pos hx, dif_neg hy]
            intro heq
            apply hcol
            refine Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hy, Finset.mem_coe.mp y.2⟩)⟩, ?_, heq.symm⟩
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← hx]
          · simp only [dif_neg hx, dif_pos hy]
            intro heq
            apply hcol
            refine Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx, Finset.mem_coe.mp x.2⟩)⟩, ?_, heq⟩
            simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hy]
            exact hxy.symm
          · simp only [dif_neg hx, dif_neg hy]
            exact c.valid hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      right
      refine ⟨⟨fun x => Fin.mk 0 (by decide), ?_⟩⟩
      intro a _ _
      exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp hne) a.1 a.2)

private lemma exists_min_deg_ge_three {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.chromaticNumber = k) (hk : 4 ≤ k) :
    ∃ T : Finset (Fin n), T.Nonempty ∧ ∀ v ∈ T, 3 ≤ (T.filter (G.Adj v)).card := by
  rcases exists_min_deg_ge_three_aux G n Finset.univ (by simp) with ⟨T, _, hTne, hTdeg⟩ | hc
  · exact ⟨T, hTne, hTdeg⟩
  · exfalso
    let c := hc.some
    have hc3 : G.Colorable 3 := by
      refine ⟨⟨fun v => c ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩, ?_⟩⟩
      intro u v huv
      exact c.valid huv
    have hle : G.chromaticNumber ≤ 3 := hc3.chromaticNumber_le
    rw [hG] at hle
    have hk3 : k ≤ 3 := by exact_mod_cast hle
    omega

private lemma path_self_eq_nil {W : Type*} {H : SimpleGraph W} {u : W}
    {p : H.Walk u u} (hp : p.IsPath) : p = .nil := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    exfalso
    have hnd : (Walk.cons hadj q).support.Nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 q.end_mem_support

private lemma unique_short_path_aux {W : Type*} [DecidableEq W] {H : SimpleGraph W} {r : ℕ}
    (hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length) :
    ∀ s : ℕ, ∀ {u x : W} (p q : H.Walk u x),
      p.IsPath → q.IsPath → p.length ≤ r → q.length ≤ r → p.length + q.length ≤ s → p = q := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro u x p q hp hq hpr hqr hs
    cases p with
    | nil =>
      exact (path_self_eq_nil hq).symm
    | @cons _ a _ hp_adj p' =>
      cases q with
      | nil =>
        exact path_self_eq_nil hp
      | @cons _ b _ hq_adj q' =>
        have hp' : p'.IsPath := hp.of_cons
        have hq' : q'.IsPath := hq.of_cons
        by_cases hab : a = b
        · subst hab
          have hsub : p' = q' := ih (p'.length + q'.length)
            (by simp only [Walk.length_cons] at hs; omega)
            p' q' hp' hq' (by simp only [Walk.length_cons] at hpr; omega)
            (by simp only [Walk.length_cons] at hqr; omega) le_rfl
          rw [hsub]
        · exfalso
          have hu_p' : u ∉ p'.support := by
            have := (Walk.cons_isPath_iff hp_adj p').mp hp
            exact this.2
          have hu_q' : u ∉ q'.support := by
            have := (Walk.cons_isPath_iff hq_adj q').mp hq
            exact this.2
          have hdisj : ∀ y ∈ p'.support, y ∈ q'.support → y = x := by
            intro y hyp hyq
            by_contra hyx
            have hyp_full : y ∈ (Walk.cons hp_adj p').support := by simp [hyp]
            have hyq_full : y ∈ (Walk.cons hq_adj q').support := by simp [hyq]
            let p1 := (Walk.cons hp_adj p').takeUntil y hyp_full
            let q1 := (Walk.cons hq_adj q').takeUntil y hyq_full
            have hp1_path : p1.IsPath := hp.takeUntil hyp_full
            have hq1_path : q1.IsPath := hq.takeUntil hyq_full
            have hp1_lt : p1.length < (Walk.cons hp_adj p').length :=
              Walk.length_takeUntil_lt_length hyp_full hyx
            have hq1_lt : q1.length < (Walk.cons hq_adj q').length :=
              Walk.length_takeUntil_lt_length hyq_full hyx
            have hp1q1 : p1 = q1 := ih (p1.length + q1.length) (by omega) p1 q1
              hp1_path hq1_path (by omega) (by omega) le_rfl
            have huy : u ≠ y := fun h => hu_p' (h ▸ hyp)
            have h1 : p1 = Walk.cons hp_adj (p'.takeUntil y hyp) :=
              Walk.takeUntil_cons hyp huy hp_adj
            have h2 : q1 = Walk.cons hq_adj (q'.takeUntil y hyq) :=
              Walk.takeUntil_cons hyq huy hq_adj
            rw [h1, h2] at hp1q1
            have hget := congrArg (fun w : H.Walk u y => w.getVert 1) hp1q1
            simp only [Walk.getVert, Walk.getVert_zero] at hget
            exact hab hget
          let w : H.Walk a u := p'.append (Walk.cons hq_adj q').reverse
          have hw_path : w.IsPath := by
            rw [Walk.isPath_def, Walk.support_append]
            refine List.Nodup.append hp'.support_nodup ?_ ?_
            · have hqrev : (Walk.cons hq_adj q').reverse.IsPath :=
                (Walk.isPath_reverse_iff _).mpr hq
              exact hqrev.support_nodup.tail
            · intro y hyp hyqt
              have hyqrev : y ∈ (Walk.cons hq_adj q').reverse.support :=
                List.mem_of_mem_tail hyqt
              rw [Walk.support_reverse, List.mem_reverse] at hyqrev
              rcases List.mem_cons.mp hyqrev with rfl | hyq'
              · exact hu_p' hyp
              · have hyx : y = x := hdisj y hyp hyq'
                rw [hyx] at hyqt
                have hrev_nd : (Walk.cons hq_adj q').reverse.support.Nodup :=
                  ((Walk.isPath_reverse_iff _).mpr hq).support_nodup
                cases hsup : (Walk.cons hq_adj q').reverse.support with
                | nil => exact absurd hsup (Walk.support_ne_nil _)
                | cons z zs =>
                  have hhd : z = x := by
                    have := Walk.head_support (Walk.cons hq_adj q').reverse
                    simp only [hsup, List.head_cons] at this
                    exact this
                  rw [hsup, hhd, List.nodup_cons] at hrev_nd
                  rw [hsup] at hyqt
                  exact hrev_nd.1 hyqt
          have he_not : s(u, a) ∉ w.edges := by
            intro he
            dsimp only [w] at he
            rw [Walk.edges_append, List.mem_append] at he
            rcases he with he_p' | he_qrev
            · exact hu_p' (p'.fst_mem_support_of_mem_edges he_p')
            · rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_cons, List.mem_cons] at he_qrev
              rcases he_qrev with heq | he_q'
              · have : a = b := by
                  have hmem : b ∈ s(u, a) := by rw [heq]; simp
                  rcases Sym2.mem_iff.mp hmem with hbu | hba
                  · exact absurd hbu.symm hq_adj.ne
                  · exact hba.symm
                exact hab this
              · exact hu_q' (q'.fst_mem_support_of_mem_edges he_q')
          have hc : (Walk.cons hp_adj w).IsCycle :=
            (Walk.cons_isCycle_iff w hp_adj).mpr ⟨hw_path, he_not⟩
          have hlen_gt := hgirth u (Walk.cons hp_adj w) hc
          have hlen_eq : (Walk.cons hp_adj w).length =
              (Walk.cons hp_adj p').length + (Walk.cons hq_adj q').length := by
            simp only [w, Walk.length_cons, Walk.length_append, Walk.length_reverse]
            omega
          rw [hlen_eq] at hlen_gt
          omega

private lemma unique_short_path {W : Type*} [DecidableEq W] {H : SimpleGraph W} {r : ℕ}
    (hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length)
    {u x : W} {p q : H.Walk u x} (hp : p.IsPath) (hq : q.IsPath)
    (hpr : p.length ≤ r) (hqr : q.length ≤ r) : p = q :=
  unique_short_path_aux hgirth (p.length + q.length) p q hp hq hpr hqr le_rfl

private def ball {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) : ℕ → Finset W
  | 0 => {v0}
  | d + 1 => ball H v0 d ∪ (ball H v0 d).biUnion (fun u => H.neighborFinset u)

private def layer {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) : ℕ → Finset W
  | 0 => {v0}
  | d + 1 => ball H v0 (d + 1) \ ball H v0 d

private lemma ball_mono {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) : Monotone (ball H v0) := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact Finset.Subset.rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by simp [ball])

private lemma layer_subset_ball {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) (d : ℕ) : layer H v0 d ⊆ ball H v0 d := by
  cases d with
  | zero => exact Finset.Subset.rfl
  | succ d => exact Finset.sdiff_subset

private lemma mem_ball_iff {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) :
    ∀ (d : ℕ) (u : W), u ∈ ball H v0 d ↔ ∃ p : H.Walk v0 u, p.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro u
    simp only [ball, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp0
  | succ d ih =>
    intro u
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset]
    constructor
    · rintro (hu | ⟨w, hw, hwu⟩)
      · obtain ⟨p, hp⟩ := (ih u).mp hu
        exact ⟨p, hp.trans (Nat.le_succ d)⟩
      · obtain ⟨p, hp⟩ := (ih w).mp hw
        exact ⟨p.concat hwu, by simp [Walk.length_concat]; omega⟩
    · rintro ⟨p, hp⟩
      rcases Nat.eq_or_lt_of_le hp with hlen | hlt
      · right
        have hpos : 0 < p.length := by omega
        obtain ⟨y, q, hadj, rfl⟩ : ∃ y, ∃ q : H.Walk v0 y, ∃ h : H.Adj y u, p = q.concat h := by
          cases hrev : p.reverse with
          | nil =>
            exfalso
            have := congrArg Walk.length hrev
            simp only [Walk.length_reverse, Walk.length_nil] at this
            omega
          | @cons _ y _ hadj q =>
            refine ⟨y, q.reverse, hadj.symm, ?_⟩
            have := congrArg Walk.reverse hrev
            simp only [Walk.reverse_reverse, Walk.reverse_cons] at this
            rw [this, Walk.concat_eq_append]
        refine ⟨y, (ih y).mpr ⟨q, ?_⟩, hadj⟩
        simp only [Walk.length_concat] at hlen
        omega
      · left
        exact (ih u).mpr ⟨p, Nat.lt_succ_iff.mp hlt⟩

private lemma exists_path_of_mem_ball {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {v0 u : W} {d : ℕ} (hu : u ∈ ball H v0 d) :
    ∃ p : H.Walk v0 u, p.IsPath ∧ p.length ≤ d := by
  obtain ⟨p, hp⟩ := (mem_ball_iff H v0 d u).mp hu
  exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length.trans hp⟩

private lemma dist_gt_of_not_mem_ball {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {v0 u : W} {d : ℕ} (hu : u ∉ ball H v0 d) (p : H.Walk v0 u) :
    d < p.length := by
  by_contra hle
  push Not at hle
  exact hu ((mem_ball_iff H v0 d u).mpr ⟨p, hle⟩)

private lemma path_concat_of_not_mem_ball {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {v0 w z : W} {d : ℕ} (hz : z ∉ ball H v0 d)
    {p : H.Walk v0 w} (hp : p.IsPath) (hplen : p.length ≤ d) (hadj : H.Adj w z) :
    (p.concat hadj).IsPath := by
  refine hp.concat ?_ hadj
  intro hz_supp
  have hlt : (p.takeUntil z hz_supp).length ≤ p.length :=
    Walk.length_takeUntil_le_length p hz_supp
  have hgt : d < (p.takeUntil z hz_supp).length :=
    dist_gt_of_not_mem_ball hz (p.takeUntil z hz_supp)
  omega

private lemma back_neighbors_le_one {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {v0 : W} {r d : ℕ}
    (hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length)
    (hd0 : 0 < d) (hdr : d < r) {u : W} (hu : u ∈ layer H v0 d) :
    (H.neighborFinset u ∩ ball H v0 d).card ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hu_not : u ∉ ball H v0 k := (Finset.mem_sdiff.mp hu).2
  refine Finset.card_le_one.mpr ?_
  intro w1 hw1 w2 hw2
  simp only [Finset.mem_inter, mem_neighborFinset] at hw1 hw2
  obtain ⟨p1, hp1_path, hp1_len⟩ := exists_path_of_mem_ball hw1.2
  obtain ⟨p2, hp2_path, hp2_len⟩ := exists_path_of_mem_ball hw2.2
  have hp1_not : u ∉ p1.support := by
    intro hu_supp
    have hlt_len := Walk.length_takeUntil_lt_length hu_supp (H.ne_of_adj hw1.1)
    have hgt := dist_gt_of_not_mem_ball hu_not (p1.takeUntil u hu_supp)
    omega
  have hp2_not : u ∉ p2.support := by
    intro hu_supp
    have hlt_len := Walk.length_takeUntil_lt_length hu_supp (H.ne_of_adj hw2.1)
    have hgt := dist_gt_of_not_mem_ball hu_not (p2.takeUntil u hu_supp)
    omega
  let q1 := p1.concat hw1.1.symm
  let q2 := p2.concat hw2.1.symm
  have hq1_path : q1.IsPath := hp1_path.concat hp1_not hw1.1.symm
  have hq2_path : q2.IsPath := hp2_path.concat hp2_not hw2.1.symm
  have hq1_len : q1.length ≤ r := by simp [q1, Walk.length_concat]; omega
  have hq2_len : q2.length ≤ r := by simp [q2, Walk.length_concat]; omega
  have hqeq : q1 = q2 := unique_short_path hgirth hq1_path hq2_path hq1_len hq2_len
  have hrev := congrArg Walk.reverse hqeq
  simp only [q1, q2, Walk.reverse_concat] at hrev
  have hget := congrArg (fun w : H.Walk u v0 => w.getVert 1) hrev
  simp only [Walk.getVert, Walk.getVert_zero] at hget
  exact hget

private lemma forward_neighbors_disjoint {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {v0 : W} {r d : ℕ}
    (hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length)
    (hdr : d < r) :
    (layer H v0 d : Set W).PairwiseDisjoint (fun u => H.neighborFinset u \ ball H v0 d) := by
  intro u1 hu1 u2 hu2 hne
  refine Finset.disjoint_left.mpr ?_
  intro z hz1 hz2
  simp only [Finset.mem_sdiff, mem_neighborFinset] at hz1 hz2
  obtain ⟨p1, hp1_path, hp1_len⟩ := exists_path_of_mem_ball (layer_subset_ball H v0 d hu1)
  obtain ⟨p2, hp2_path, hp2_len⟩ := exists_path_of_mem_ball (layer_subset_ball H v0 d hu2)
  have hq1_path : (p1.concat hz1.1).IsPath :=
    path_concat_of_not_mem_ball hz1.2 hp1_path hp1_len hz1.1
  have hq2_path : (p2.concat hz2.1).IsPath :=
    path_concat_of_not_mem_ball hz2.2 hp2_path hp2_len hz2.1
  have hq1_len : (p1.concat hz1.1).length ≤ r := by simp [Walk.length_concat]; omega
  have hq2_len : (p2.concat hz2.1).length ≤ r := by simp [Walk.length_concat]; omega
  have hqeq : p1.concat hz1.1 = p2.concat hz2.1 :=
    unique_short_path hgirth hq1_path hq2_path hq1_len hq2_len
  have hrev := congrArg Walk.reverse hqeq
  simp only [Walk.reverse_concat] at hrev
  have hget := congrArg (fun w : H.Walk z v0 => w.getVert 1) hrev
  simp only [Walk.getVert, Walk.getVert_zero] at hget
  exact hne hget

private lemma layer_card_ge_two_pow {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (v0 : W) (r : ℕ)
    (hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length)
    (hdeg : ∀ u : W, 3 ≤ (H.neighborFinset u).card) :
    ∀ d ≤ r, 2 ^ d ≤ (layer H v0 d).card := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [layer]
  | succ d ih =>
    intro hdr
    have hle : d ≤ r := Nat.le_of_succ_le hdr
    have hlt : d < r := Nat.lt_of_succ_le hdr
    have ihd := ih hle
    have hsub : (layer H v0 d).biUnion (fun u => H.neighborFinset u \ ball H v0 d) ⊆
        layer H v0 (d + 1) := by
      intro z hz
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, mem_neighborFinset] at hz
      rcases hz with ⟨u, hu, hzu, hz_not⟩
      refine Finset.mem_sdiff.mpr ⟨?_, hz_not⟩
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset]
      exact Or.inr ⟨u, layer_subset_ball H v0 d hu, hzu⟩
    have hcard_union :
        ((layer H v0 d).biUnion (fun u => H.neighborFinset u \ ball H v0 d)).card =
          ∑ u ∈ layer H v0 d, (H.neighborFinset u \ ball H v0 d).card :=
      Finset.card_biUnion (forward_neighbors_disjoint hgirth hlt)
    have hterm : ∀ u ∈ layer H v0 d, 2 ≤ (H.neighborFinset u \ ball H v0 d).card := by
      intro u hu
      have hsplit : (H.neighborFinset u \ ball H v0 d).card +
          (H.neighborFinset u ∩ ball H v0 d).card = (H.neighborFinset u).card :=
        Finset.card_sdiff_add_card_inter _ _
      have hu3 := hdeg u
      cases d with
      | zero =>
        have hv0 : u = v0 := Finset.mem_singleton.mp hu
        have hinter : H.neighborFinset u ∩ ball H v0 0 = ∅ := by
          ext x
          simp only [Finset.mem_inter, mem_neighborFinset, ball, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          intro hadj hxv0
          rw [← hv0] at hxv0
          rw [hxv0] at hadj
          exact H.loopless.irrefl u hadj
        rw [hinter, Finset.card_empty] at hsplit
        omega
      | succ d' =>
        have hinter : (H.neighborFinset u ∩ ball H v0 (d' + 1)).card ≤ 1 :=
          back_neighbors_le_one hgirth (Nat.succ_pos d') hlt hu
        change (H.neighborFinset u \ ball H v0 (d' + 1)).card +
            (H.neighborFinset u ∩ ball H v0 (d' + 1)).card = (H.neighborFinset u).card at hsplit
        omega
    have hsum : 2 * (layer H v0 d).card ≤
        ∑ u ∈ layer H v0 d, (H.neighborFinset u \ ball H v0 d).card := by
      calc 2 * (layer H v0 d).card
          = ∑ _u ∈ layer H v0 d, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ layer H v0 d, (H.neighborFinset u \ ball H v0 d).card :=
          Finset.sum_le_sum hterm
    have hcard_le := Finset.card_le_card hsub
    rw [hcard_union] at hcard_le
    calc 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      _ ≤ 2 * (layer H v0 d).card := Nat.mul_le_mul_left 2 ihd
      _ ≤ (layer H v0 (d + 1)).card := by omega

private lemma moore_bound {n k m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.chromaticNumber = k) (hk : 4 ≤ k) (hm : (m : ℕ∞) < G.egirth) (hm2 : 2 ≤ m) :
    1 + 2 ^ (m / 2) ≤ n := by
  obtain ⟨T, hTne, hTdeg⟩ := exists_min_deg_ge_three G hG hk
  let H : SimpleGraph ↥T := G.induce (T : Set (Fin n))
  let v0 : ↥T := ⟨hTne.choose, hTne.choose_spec⟩
  let r : ℕ := m / 2
  have hr : 1 ≤ r := Nat.div_pos hm2 (by decide)
  have hgirth : ∀ a (c : H.Walk a a), c.IsCycle → 2 * r < c.length := by
    intro a c hc
    let f := @SimpleGraph.Embedding.induce (Fin n) G (T : Set (Fin n))
    have hcG : (c.map f.toHom).IsCycle := hc.map f.injective
    have hle : G.egirth ≤ (c.map f.toHom).length := egirth_le_length hcG
    rw [Walk.length_map] at hle
    have hlt : (m : ℕ∞) < (c.length : ℕ∞) := lt_of_lt_of_le hm hle
    have hmc : m < c.length := by exact_mod_cast hlt
    omega
  have hHdeg : ∀ u : ↥T, 3 ≤ (H.neighborFinset u).card := by
    intro u
    have hcard_eq : (T.filter (G.Adj u.1)).card = (H.neighborFinset u).card := by
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter] at hw
        simp only [mem_neighborFinset]
        exact hw.2
      · intro a _ b _ h
        exact congrArg Subtype.val h
      · intro w hw
        simp only [mem_neighborFinset] at hw
        exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, Subtype.ext rfl⟩
    have := hTdeg u.1 u.2
    omega
  have hlayer_r : 2 ^ r ≤ (layer H v0 r).card :=
    layer_card_ge_two_pow v0 r hgirth hHdeg r le_rfl
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hdisj : Disjoint (layer H v0 0) (layer H v0 r) := by
    rw [hr']
    refine Finset.disjoint_left.mpr ?_
    intro x hx0 hxr
    have hxv0 : x = v0 := Finset.mem_singleton.mp hx0
    have hnot : x ∉ ball H v0 r' := (Finset.mem_sdiff.mp hxr).2
    have hv0_ball0 : v0 ∈ ball H v0 0 := by simp [ball]
    have hv0_ballr' : v0 ∈ ball H v0 r' := ball_mono H v0 (Nat.zero_le r') hv0_ball0
    rw [hxv0] at hnot
    exact hnot hv0_ballr'
  have hunion_le : (layer H v0 0 ∪ layer H v0 r).card ≤ Fintype.card ↥T :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  have hlayer0 : (layer H v0 0).card = 1 := by simp [layer]
  have hT_le : Fintype.card ↥T ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  dsimp only [r] at hlayer_r hunion_le
  omega

end OMA.Erdos626R2H2

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_i_R2.H2 := by
  classical
  intro k hk
  refine ⟨(2 : ℝ), fun i hi => ?_⟩
  have hnat : Erdos626.g k (2 ^ i) ≤ 2 * i := by
    unfold Erdos626.g
    by_cases hne :
        {m : ℕ | ∃ G : SimpleGraph (Fin (2 ^ i)), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}.Nonempty
    · refine csSup_le hne ?_
      intro m hm
      rcases hm with ⟨G, hG, hmg⟩
      by_cases hm2 : 2 ≤ m
      · have hbound : 1 + 2 ^ (m / 2) ≤ 2 ^ i :=
          OMA.Erdos626R2H2.moore_bound G hG hk hmg hm2
        have hpow : 2 ^ (m / 2) < 2 ^ i := by omega
        have hdiv : m / 2 < i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
        omega
      · omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hreal : (Erdos626.g k (2 ^ i) : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hreal
