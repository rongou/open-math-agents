import OMAReductions.R_opg_obstacle_number_of_planar_graphs_R1

/-!
Proof of `OMA.R_opg_obstacle_number_of_planar_graphs_R1.H1`:
Every finite nonempty subset `S` of a connected open set `U ⊆ ℝ × ℝ` is contained in a simple
polygon `P ⊆ U` (here constructed as an axis-aligned finite tree of closed line segments).
-/

namespace OpgObstacleH1Proof

open OMA.S_opg_obstacle_number_of_planar_graphs
open Set

private lemma mem_ball_point {p q : Point} {r : ℝ} :
    p ∈ Metric.ball q r ↔ |p.1 - q.1| < r ∧ |p.2 - q.2| < r := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]

private lemma mem_segment_point {a b p : Point} :
    p ∈ segment ℝ a b ↔
      ∃ t ∈ Icc (0 : ℝ) 1,
        p = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply_module, smul_eq_mul]
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    rw [hp]
    ext <;> simp [AffineMap.lineMap_apply_module, smul_eq_mul]

private def AxisAligned (a b : Point) : Prop :=
  a.1 = b.1 ∨ a.2 = b.2

private lemma isCompact_segment_point (a b : Point) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

private lemma interior_segment_eq_empty {a b : Point} (h : AxisAligned a b) :
    interior (segment ℝ a b) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have hq_seg : q ∈ segment ℝ a b := hball (Metric.mem_ball_self hr)
  rcases h with h1 | h2
  · have hq1_mem : (q.1 + r / 2, q.2) ∈ Metric.ball q r := by
      rw [mem_ball_point]
      refine ⟨?_, ?_⟩
      · simp [abs_of_pos (half_pos hr), half_lt_self hr]
      · simp [hr]
    have hq1_seg : (q.1 + r / 2, q.2) ∈ segment ℝ a b := hball hq1_mem
    obtain ⟨t₁, _, ht₁⟩ := mem_segment_point.mp hq_seg
    obtain ⟨t₂, _, ht₂⟩ := mem_segment_point.mp hq1_seg
    have hq_fst : q.1 = a.1 := by
      have := congrArg Prod.fst ht₁
      dsimp at this
      rw [h1] at this
      linarith
    have hq1_fst : q.1 + r / 2 = a.1 := by
      have := congrArg Prod.fst ht₂
      dsimp at this
      rw [h1] at this
      linarith
    linarith
  · have hq2_mem : (q.1, q.2 + r / 2) ∈ Metric.ball q r := by
      rw [mem_ball_point]
      refine ⟨?_, ?_⟩
      · simp [hr]
      · simp [abs_of_pos (half_pos hr), half_lt_self hr]
    have hq2_seg : (q.1, q.2 + r / 2) ∈ segment ℝ a b := hball hq2_mem
    obtain ⟨t₁, _, ht₁⟩ := mem_segment_point.mp hq_seg
    obtain ⟨t₂, _, ht₂⟩ := mem_segment_point.mp hq2_seg
    have hq_snd : q.2 = a.2 := by
      have := congrArg Prod.snd ht₁
      dsimp at this
      rw [h2] at this
      linarith
    have hq2_snd : q.2 + r / 2 = a.2 := by
      have := congrArg Prod.snd ht₂
      dsimp at this
      rw [h2] at this
      linarith
    linarith

private lemma interior_union_eq_empty_of_isClosed {F G : Set Point}
    (hF_closed : IsClosed F) (hF : interior F = ∅) (hG : interior G = ∅) :
    interior (F ∪ G) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  let V : Set Point := interior (F ∪ G)
  have hVG : V ∩ Fᶜ ⊆ G := by
    rintro w ⟨hw, hwF⟩
    exact (interior_subset hw).resolve_left hwF
  have hW_open : IsOpen (V ∩ Fᶜ) := isOpen_interior.inter hF_closed.isOpen_compl
  have hW_sub : V ∩ Fᶜ ⊆ interior G := interior_maximal hVG hW_open
  rw [hG] at hW_sub
  have hVF : V ⊆ F := fun w hw => by_contra fun hwF => hW_sub ⟨hw, hwF⟩
  have hV_sub : V ⊆ interior F := interior_maximal hVF isOpen_interior
  rw [hF] at hV_sub
  exact hV_sub hz

private lemma interior_biUnion_segment_eq_empty (E : Finset (Point × Point))
    (hE : ∀ e ∈ E, AxisAligned e.1 e.2) :
    interior (⋃ e ∈ E, segment ℝ e.1 e.2) = ∅ := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp
  | insert a s _ ih =>
    have hunion :
        (⋃ e ∈ insert a s, segment ℝ e.1 e.2) =
          segment ℝ a.1 a.2 ∪ ⋃ e ∈ s, segment ℝ e.1 e.2 := by
      ext x
      simp
    rw [hunion]
    refine interior_union_eq_empty_of_isClosed
      (isCompact_segment_point a.1 a.2).isClosed
      (interior_segment_eq_empty (hE a (Finset.mem_insert_self a s)))
      (ih fun e he => hE e (Finset.mem_insert_of_mem he))

private def GoodSet (U P : Set Point) : Prop :=
  P ⊆ U ∧ IsCompact P ∧ IsPathConnected P ∧ IsPathConnected Pᶜ ∧
    ∃ E : Finset (Point × Point), E.Nonempty ∧
      (∀ e ∈ E, e.1 ≠ e.2 ∧ AxisAligned e.1 e.2) ∧
      P = ⋃ e ∈ E, segment ℝ e.1 e.2

private lemma GoodSet.isPolygon {U P : Set Point} (hG : GoodSet U P) : IsPolygon P := by
  rcases hG with ⟨_, hComp, hPath, hPathc, E, hEne, hEprop, hPeq⟩
  have hInt : interior P = ∅ := by
    rw [hPeq]
    exact interior_biUnion_segment_eq_empty E fun e he => (hEprop e he).2
  have hFront : frontier P = P := by
    rw [hComp.isClosed.frontier_eq, hInt, sdiff_empty]
  refine ⟨hComp, hPath.isConnected, hPathc.isConnected, E, fun e he => (hEprop e he).1, ?_⟩
  intro q
  rw [hFront, hPeq]
  simp

private lemma joinedIn_of_segment_subset {S : Set Point} {a b : Point} (h : segment ℝ a b ⊆ S) :
    JoinedIn S a b := by
  refine ⟨⟨⟨fun t => AffineMap.lineMap a b (t : ℝ),
    AffineMap.lineMap_continuous.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro t
    exact h (segment_eq_image_lineMap ℝ a b ▸ ⟨(t : ℝ), t.2, rfl⟩)

private lemma isPathConnected_compl_singleton (s₀ : Point) :
    IsPathConnected ({s₀}ᶜ : Set Point) := by
  let ref : Point := (s₀.1 + 1, s₀.2 + 1)
  have href : ref ∈ ({s₀}ᶜ : Set Point) := by
    intro h
    have := congrArg Prod.fst h
    dsimp [ref] at this
    linarith
  refine ⟨ref, href, fun p hp => ?_⟩
  have hp_ne : p ≠ s₀ := hp
  by_cases hp1 : p.1 = s₀.1
  · have hp2 : p.2 ≠ s₀.2 := fun h2 => hp_ne (Prod.ext hp1 h2)
    let mid : Point := (s₀.1 + 1, p.2)
    have hseg1 : segment ℝ ref mid ⊆ ({s₀}ᶜ : Set Point) := by
      intro z hz hzs
      obtain ⟨t, _, ht⟩ := mem_segment_point.mp hz
      have hfst := congrArg Prod.fst ht
      rw [hzs] at hfst
      dsimp [ref, mid] at hfst
      linarith
    have hseg2 : segment ℝ mid p ⊆ ({s₀}ᶜ : Set Point) := by
      intro z hz hzs
      obtain ⟨t, _, ht⟩ := mem_segment_point.mp hz
      have hsnd := congrArg Prod.snd ht
      rw [hzs] at hsnd
      dsimp [mid] at hsnd
      have hz2 : s₀.2 = p.2 := by linarith
      exact hp2 hz2.symm
    exact (joinedIn_of_segment_subset hseg1).trans (joinedIn_of_segment_subset hseg2)
  · let mid : Point := (p.1, s₀.2 + 1)
    have hseg1 : segment ℝ ref mid ⊆ ({s₀}ᶜ : Set Point) := by
      intro z hz hzs
      obtain ⟨t, _, ht⟩ := mem_segment_point.mp hz
      have hsnd := congrArg Prod.snd ht
      rw [hzs] at hsnd
      dsimp [ref, mid] at hsnd
      linarith
    have hseg2 : segment ℝ mid p ⊆ ({s₀}ᶜ : Set Point) := by
      intro z hz hzs
      obtain ⟨t, _, ht⟩ := mem_segment_point.mp hz
      have hfst := congrArg Prod.fst ht
      rw [hzs] at hfst
      dsimp [mid] at hfst
      have hz1 : s₀.1 = p.1 := by linarith
      exact hp1 hz1.symm
    exact (joinedIn_of_segment_subset hseg1).trans (joinedIn_of_segment_subset hseg2)

private lemma segment_horizontal_eq {x₀ x₁ y₀ : ℝ} (hx : x₀ < x₁) :
    segment ℝ (x₀, y₀) (x₁, y₀) = Icc x₀ x₁ ×ˢ {y₀} := by
  ext p
  constructor
  · intro hp
    obtain ⟨t, ht, hp_eq⟩ := mem_segment_point.mp hp
    rw [hp_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
    · simp only [mem_singleton_iff]
      ring
  · rintro ⟨⟨hx0, hx1⟩, hy⟩
    rw [mem_segment_point]
    refine ⟨(p.1 - x₀) / (x₁ - x₀), ⟨div_nonneg (by linarith) (by linarith),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
    have hden : x₁ - x₀ ≠ 0 := by linarith
    ext <;> dsimp
    · field_simp [hden]
      ring
    · rw [hy]
      ring

private lemma isPathConnected_compl_union_segment_right
    {P : Set Point} {x₀ x₁ y₀ : ℝ}
    (hx : x₀ < x₁)
    (hPc : IsCompact P)
    (hP_pathc : IsPathConnected Pᶜ)
    (hcP : (x₀, y₀) ∈ P)
    (hinter : ∀ q ∈ segment ℝ (x₀, y₀) (x₁, y₀), q ∈ P → q = (x₀, y₀)) :
    IsPathConnected (P ∪ segment ℝ (x₀, y₀) (x₁, y₀))ᶜ := by
  let K : Set Point := P ∪ segment ℝ (x₀, y₀) (x₁, y₀)
  have hseg_eq : segment ℝ (x₀, y₀) (x₁, y₀) = Icc x₀ x₁ ×ˢ {y₀} :=
    segment_horizontal_eq hx
  have hK_compact : IsCompact K := hPc.union (isCompact_segment_point (x₀, y₀) (x₁, y₀))
  obtain ⟨M, hM⟩ := (hK_compact.image continuous_fst).bddAbove
  let base : Point := (M + 1, y₀)
  have hbase : base ∈ Kᶜ := by
    intro hb
    have hM1 : M + 1 ≤ M := hM ⟨base, hb, rfl⟩
    linarith
  refine ⟨base, hbase, fun q hq => ?_⟩
  change JoinedIn Kᶜ base q
  obtain ⟨γ, hγ⟩ := hP_pathc.joinedIn base (fun hb => hbase (Or.inl hb)) q (fun hqP => hq (Or.inl hqP))
  have hγ_closed : IsClosed (Set.range γ) := (isCompact_range γ.continuous).isClosed
  have hc_not_range : (x₀, y₀) ∉ Set.range γ := by
    rintro ⟨t, ht⟩
    have := hγ t
    rw [ht] at this
    exact this hcP
  obtain ⟨δ, hδ, hball_δ⟩ :=
    Metric.mem_nhds_iff.mp (hγ_closed.isOpen_compl.mem_nhds hc_not_range)
  let x' : ℝ := x₀ + min (δ / 2) ((x₁ - x₀) / 2)
  have hx0_x' : x₀ < x' := by
    dsimp [x']
    linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx))]
  have hx'_x1 : x' < x₁ := by
    dsimp [x']
    linarith [min_le_right (δ / 2) ((x₁ - x₀) / 2)]
  have hx'_δ : x' - x₀ < δ := by
    dsimp [x']
    have h1 : min (δ / 2) ((x₁ - x₀) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hγ_past_x' : ∀ t : unitInterval, γ t ∈ segment ℝ (x₀, y₀) (x₁, y₀) → x' < (γ t).1 := by
    intro t ht
    rw [hseg_eq] at ht
    by_contra hle
    have hle' : (γ t).1 ≤ x' := not_lt.mp hle
    have hball : γ t ∈ Metric.ball (x₀, y₀) δ := by
      rw [mem_ball_point]
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr ht.1.1)]
        linarith
      · rw [ht.2]
        simpa using hδ
    exact hball_δ hball ⟨t, rfl⟩
  let x'' : ℝ := (x₀ + x') / 2
  let xL : ℝ := (x'' + x') / 2
  have hx0_x'' : x₀ < x'' := by dsimp [x'']; linarith
  have hx''_x' : x'' < x' := by dsimp [x'']; linarith
  have hx''_xL : x'' < xL := by dsimp [xL]; linarith
  have hxL_x' : xL < x' := by dsimp [xL]; linarith
  let I₀ : Set Point := Icc x'' x₁ ×ˢ {y₀}
  let Q : Set Point := P ∪ ({base, q} : Set Point)
  have hI₀_comp : IsCompact I₀ := isCompact_Icc.prod isCompact_singleton
  have hQ_closed : IsClosed Q :=
    hPc.isClosed.union (isClosed_singleton.union isClosed_singleton)
  have hDisj_IQ : ∀ z ∈ I₀, z ∉ Q := by
    rintro z ⟨⟨hz1, hz2⟩, hzy⟩ hQz
    have hz_seg : z ∈ segment ℝ (x₀, y₀) (x₁, y₀) := by
      rw [hseg_eq]
      exact ⟨⟨by linarith, hz2⟩, hzy⟩
    have hz_ne : z ≠ (x₀, y₀) := by
      intro h
      have := congrArg Prod.fst h
      dsimp at this
      linarith
    rcases hQz with hzP | rfl | rfl
    · exact hz_ne (hinter z hz_seg hzP)
    · exact hbase (Or.inr hz_seg)
    · exact hq (Or.inr hz_seg)
  have hcover : ∀ z : I₀, ∃ r > 0, Metric.ball z.1 r ⊆ Qᶜ := fun z =>
    Metric.mem_nhds_iff.mp (hQ_closed.isOpen_compl.mem_nhds (hDisj_IQ z.1 z.2))
  choose rad hrad_pos hrad_sub using hcover
  have hI₀_sub_cov : I₀ ⊆ ⋃ z : I₀, Metric.ball z.1 (rad z / 2) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨z, hz⟩))⟩
  obtain ⟨F, hF⟩ := hI₀_comp.elim_finite_subcover
    (fun z : I₀ => Metric.ball z.1 (rad z / 2)) (fun _ => Metric.isOpen_ball) hI₀_sub_cov
  have hx1_I₀ : (x₁, y₀) ∈ I₀ := ⟨⟨by linarith, le_rfl⟩, rfl⟩
  have hF_ne : F.Nonempty := by
    have := hF hx1_I₀
    simp only [mem_iUnion, exists_prop] at this
    rcases this with ⟨z, hzF, _⟩
    exact ⟨z, hzF⟩
  let r₀ : ℝ := F.inf' hF_ne (fun z => rad z / 2)
  have hr₀ : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    intro z _
    exact half_pos (hrad_pos z)
  have hr₀_avoid : ∀ z ∈ I₀, ∀ w : Point, dist w z < r₀ → w ∉ Q := by
    intro z hz w hdist
    have hmem := hF hz
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨z₀, hz₀F, hz_ball⟩
    have hr₀_le : r₀ ≤ rad z₀ / 2 := Finset.inf'_le _ hz₀F
    have hdist_z₀ : dist w z₀.1 < rad z₀ := by
      have h1 : dist z z₀.1 < rad z₀ / 2 := Metric.mem_ball.mp hz_ball
      linarith [dist_triangle w z z₀.1]
    exact hrad_sub z₀ hdist_z₀
  let ε : ℝ := r₀ / 2
  have hε : 0 < ε := half_pos hr₀
  have hε_lt : ε < r₀ := half_lt_self hr₀
  let R : Set Point := Icc xL (x₁ + ε) ×ˢ Icc (y₀ - ε) (y₀ + ε)
  have hR_closed : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hR_sub_Qc : ∀ w ∈ R, w ∉ Q := by
    rintro w ⟨⟨hwxL, hwx1⟩, ⟨hwy1, hwy2⟩⟩
    by_cases hle : w.1 ≤ x₁
    · refine hr₀_avoid (w.1, y₀) ⟨⟨by linarith, hle⟩, rfl⟩ w ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨by simpa using hr₀, ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hε_lt]
    · have hgt : x₁ < w.1 := not_le.mp hle
      refine hr₀_avoid (x₁, y₀) hx1_I₀ w ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [abs_lt]
        constructor <;> linarith [hε_lt]
      · rw [abs_lt]
        constructor <;> linarith [hε_lt]
  have hR_disj_P : ∀ w ∈ R, w ∉ P := fun w hw hwP => hR_sub_Qc w hw (Or.inl hwP)
  have hbase_not_R : base ∉ R := fun hb => hR_sub_Qc base hb (Or.inr (Or.inl rfl))
  have hq_not_R : q ∉ R := fun hqR => hR_sub_Qc q hqR (Or.inr (Or.inr rfl))
  have hseg_to_R : ∀ t : unitInterval, γ t ∈ segment ℝ (x₀, y₀) (x₁, y₀) → γ t ∈ R := by
    intro t ht
    have hx't : x' < (γ t).1 := hγ_past_x' t ht
    rw [hseg_eq] at ht
    refine ⟨⟨by linarith, by linarith [ht.1.2]⟩, ?_⟩
    rw [ht.2]
    exact ⟨by linarith, by linarith⟩
  let hub : Point := (x₁ + ε, y₀)
  have hhub_mem : hub ∈ Kᶜ := by
    rintro (hP | hseg)
    · exact hR_disj_P hub ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩ hP
    · rw [hseg_eq] at hseg
      dsimp [hub] at hseg
      linarith [hseg.1.2]
  have hseg_in_Kc_of_R :
      ∀ a b : Point, segment ℝ a b ⊆ R →
        (∀ z ∈ segment ℝ a b, z ∉ segment ℝ (x₀, y₀) (x₁, y₀)) →
        JoinedIn Kᶜ a b := by
    intro a b haR hanot
    refine joinedIn_of_segment_subset ?_
    rintro z hz (hzP | hzseg)
    · exact hR_disj_P z (haR hz) hzP
    · exact hanot z hz hzseg
  have hright_edge : ∀ v : ℝ, v ∈ Icc (y₀ - ε) (y₀ + ε) →
      JoinedIn Kᶜ (x₁ + ε, v) hub := by
    intro v hv
    refine hseg_in_Kc_of_R _ _ ?_ ?_
    · intro z hz
      obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
      rw [hp]
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨?_, ?_⟩⟩ <;> dsimp
      · nlinarith [ht.1, ht.2, hv.1]
      · nlinarith [ht.1, ht.2, hv.2]
    · intro z hz hseg
      rw [hseg_eq] at hseg
      obtain ⟨t, _, hp⟩ := mem_segment_point.mp hz
      have hfst := congrArg Prod.fst hp
      dsimp at hfst
      have hzx : z.1 = x₁ + ε := by linarith
      linarith [hseg.1.2]
  have htop_edge : ∀ u : ℝ, u ∈ Icc xL (x₁ + ε) →
      JoinedIn Kᶜ (u, y₀ + ε) hub := by
    intro u hu
    have h1 : JoinedIn Kᶜ (u, y₀ + ε) (x₁ + ε, y₀ + ε) := by
      refine hseg_in_Kc_of_R _ _ ?_ ?_
      · intro z hz
        obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
        rw [hp]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp
        · nlinarith [ht.1, ht.2, hu.1]
        · nlinarith [ht.1, ht.2, hu.2]
        · have : (1 - t) * (y₀ + ε) + t * (y₀ + ε) = y₀ + ε := by ring
          linarith
        · have : (1 - t) * (y₀ + ε) + t * (y₀ + ε) = y₀ + ε := by ring
          linarith
      · intro z hz hseg
        rw [hseg_eq] at hseg
        obtain ⟨t, _, hp⟩ := mem_segment_point.mp hz
        have hsnd := congrArg Prod.snd hp
        dsimp at hsnd
        rw [hseg.2] at hsnd
        linarith
    exact h1.trans (hright_edge (y₀ + ε) ⟨by linarith, le_rfl⟩)
  have hbot_edge : ∀ u : ℝ, u ∈ Icc xL (x₁ + ε) →
      JoinedIn Kᶜ (u, y₀ - ε) hub := by
    intro u hu
    have h1 : JoinedIn Kᶜ (u, y₀ - ε) (x₁ + ε, y₀ - ε) := by
      refine hseg_in_Kc_of_R _ _ ?_ ?_
      · intro z hz
        obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
        rw [hp]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp
        · nlinarith [ht.1, ht.2, hu.1]
        · nlinarith [ht.1, ht.2, hu.2]
        · have : (1 - t) * (y₀ - ε) + t * (y₀ - ε) = y₀ - ε := by ring
          linarith
        · have : (1 - t) * (y₀ - ε) + t * (y₀ - ε) = y₀ - ε := by ring
          linarith
      · intro z hz hseg
        rw [hseg_eq] at hseg
        obtain ⟨t, _, hp⟩ := mem_segment_point.mp hz
        have hsnd := congrArg Prod.snd hp
        dsimp at hsnd
        rw [hseg.2] at hsnd
        linarith
    exact h1.trans (hright_edge (y₀ - ε) ⟨le_rfl, by linarith⟩)
  let O : Set Point := Ioo xL (x₁ + ε) ×ˢ Ioo (y₀ - ε) (y₀ + ε)
  have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hBoundary_arc : ∀ w ∈ R, w ∉ O → w ≠ (xL, y₀) → JoinedIn Kᶜ w hub := by
    rintro ⟨u, v⟩ ⟨⟨hux1, hux2⟩, ⟨hvy1, hvy2⟩⟩ hwO hwne
    have hsplit : u = xL ∨ u = x₁ + ε ∨ v = y₀ - ε ∨ v = y₀ + ε := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h2, h3, h4⟩
      exact hwO ⟨⟨lt_of_le_of_ne hux1 h1.symm, lt_of_le_of_ne hux2 h2⟩,
        ⟨lt_of_le_of_ne hvy1 h3.symm, lt_of_le_of_ne hvy2 h4⟩⟩
    rcases hsplit with rfl | rfl | rfl | rfl
    · have hvne : v ≠ y₀ := fun hvy => hwne (Prod.ext rfl hvy)
      rcases lt_or_gt_of_ne hvne with hvlt | hvgt
      · have h1 : JoinedIn Kᶜ (xL, v) (xL, y₀ - ε) := by
          refine hseg_in_Kc_of_R _ _ ?_ ?_
          · intro z hz
            obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
            rw [hp]
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp
            · have : (1 - t) * xL + t * xL = xL := by ring
              linarith
            · have : (1 - t) * xL + t * xL = xL := by ring
              linarith
            · nlinarith [ht.1, ht.2, hvy1]
            · nlinarith [ht.1, ht.2, hvy2]
          · intro z hz hseg
            rw [hseg_eq] at hseg
            obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
            have hsnd := congrArg Prod.snd hp
            dsimp at hsnd
            rw [hseg.2] at hsnd
            nlinarith [ht.1, ht.2]
        exact h1.trans (hbot_edge xL ⟨le_rfl, by linarith⟩)
      · have h1 : JoinedIn Kᶜ (xL, v) (xL, y₀ + ε) := by
          refine hseg_in_Kc_of_R _ _ ?_ ?_
          · intro z hz
            obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
            rw [hp]
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp
            · have : (1 - t) * xL + t * xL = xL := by ring
              linarith
            · have : (1 - t) * xL + t * xL = xL := by ring
              linarith
            · nlinarith [ht.1, ht.2, hvy1]
            · nlinarith [ht.1, ht.2, hvy2]
          · intro z hz hseg
            rw [hseg_eq] at hseg
            obtain ⟨t, ht, hp⟩ := mem_segment_point.mp hz
            have hsnd := congrArg Prod.snd hp
            dsimp at hsnd
            rw [hseg.2] at hsnd
            nlinarith [ht.1, ht.2]
        exact h1.trans (htop_edge xL ⟨le_rfl, by linarith⟩)
    · exact hright_edge v ⟨hvy1, hvy2⟩
    · exact hbot_edge u ⟨hux1, hux2⟩
    · exact htop_edge u ⟨hux1, hux2⟩
  have hBoundary_not_seg : ∀ w ∈ R, w ∉ O → w ≠ (xL, y₀) →
      w ∉ segment ℝ (x₀, y₀) (x₁, y₀) := by
    rintro ⟨u, v⟩ ⟨⟨hux1, hux2⟩, ⟨hvy1, hvy2⟩⟩ hwO hwne hseg
    rw [hseg_eq] at hseg
    rcases hseg with ⟨⟨_, hux⟩, rfl⟩
    dsimp at *
    have hsplit : u = xL ∨ u = x₁ + ε := by
      by_contra hnot
      push Not at hnot
      exact hwO ⟨⟨lt_of_le_of_ne hux1 hnot.1.symm, lt_of_le_of_ne hux2 hnot.2⟩,
        ⟨by linarith, by linarith⟩⟩
    rcases hsplit with h_u | h_u
    · exact hwne (Prod.ext h_u rfl)
    · linarith
  by_cases hhit : ∃ t : unitInterval, γ t ∈ R
  · let clamp : ℝ → unitInterval := fun t =>
      ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have hclamp_mem : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (clamp t : ℝ) = t := by
      intro t ⟨ht0, ht1⟩
      dsimp [clamp]
      rw [min_eq_right ht1, max_eq_right ht0]
    let γR : ℝ → Point := fun t => γ (clamp t)
    have hγR_cont : Continuous γR := γ.continuous.comp hclamp_cont
    let T : Set ℝ := Icc 0 1 ∩ γR ⁻¹' R
    have hT_closed : IsClosed T := isClosed_Icc.inter (hR_closed.preimage hγR_cont)
    have hT_ne : T.Nonempty := by
      obtain ⟨t, ht⟩ := hhit
      refine ⟨(t : ℝ), t.2, ?_⟩
      change γ (clamp (t : ℝ)) ∈ R
      have hcl : clamp (t : ℝ) = t := Subtype.ext (hclamp_mem t.1 t.2)
      rwa [hcl]
    have h0_not_T : (0 : ℝ) ∉ T := by
      rintro ⟨_, h0⟩
      have hcl0 : clamp 0 = 0 := Subtype.ext (hclamp_mem 0 ⟨le_rfl, zero_le_one⟩)
      change γ (clamp 0) ∈ R at h0
      rw [hcl0, γ.source] at h0
      exact hbase_not_R h0
    have h1_not_T : (1 : ℝ) ∉ T := by
      rintro ⟨_, h1⟩
      have hcl1 : clamp 1 = 1 := Subtype.ext (hclamp_mem 1 ⟨zero_le_one, le_rfl⟩)
      change γ (clamp 1) ∈ R at h1
      rw [hcl1, γ.target] at h1
      exact hq_not_R h1
    let t₁ : ℝ := sInf T
    let t₂ : ℝ := sSup T
    have ht₁_mem : t₁ ∈ T := hT_closed.csInf_mem hT_ne ⟨0, fun _ ht => ht.1.1⟩
    have ht₂_mem : t₂ ∈ T := hT_closed.csSup_mem hT_ne ⟨1, fun _ ht => ht.1.2⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h => h0_not_T (h ▸ ht₁_mem)
    have ht₂_lt1 : t₂ < 1 := lt_of_le_of_ne ht₂_mem.1.2 fun h => h1_not_T (h.symm ▸ ht₂_mem)
    have ht₁_not_O : γR t₁ ∉ O := by
      intro ht₁O
      have hnhds : γR ⁻¹' O ∈ nhds t₁ := (hO_open.preimage hγR_cont).mem_nhds ht₁O
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let s : ℝ := max 0 (t₁ - min η t₁ / 2)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hs_lt : s < t₁ := by
        dsimp [s]
        refine max_lt ht₁_pos ?_
        linarith [lt_min hη ht₁_pos]
      have hs1 : s ≤ 1 := le_trans hs_lt.le ht₁_mem.1.2
      have hdist : s ∈ Metric.ball t₁ η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hmin1 : min η t₁ ≤ η := min_le_left _ _
        have hmin2 : min η t₁ ≤ t₁ := min_le_right _ _
        have hs_ge : t₁ - min η t₁ / 2 ≤ s := le_max_right _ _
        constructor <;> linarith
      have hsT : s ∈ T :=
        ⟨⟨hs0, hs1⟩, ⟨⟨(hball hdist).1.1.le, (hball hdist).1.2.le⟩,
          ⟨(hball hdist).2.1.le, (hball hdist).2.2.le⟩⟩⟩
      exact absurd (csInf_le ⟨0, fun _ ht => ht.1.1⟩ hsT) (not_le_of_gt hs_lt)
    have ht₂_not_O : γR t₂ ∉ O := by
      intro ht₂O
      have hnhds : γR ⁻¹' O ∈ nhds t₂ := (hO_open.preimage hγR_cont).mem_nhds ht₂O
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let s : ℝ := min 1 (t₂ + min η (1 - t₂) / 2)
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs_gt : t₂ < s := by
        dsimp [s]
        refine lt_min ht₂_lt1 ?_
        linarith [lt_min hη (sub_pos.mpr ht₂_lt1)]
      have hs0 : 0 ≤ s := le_trans ht₂_mem.1.1 hs_gt.le
      have hdist : s ∈ Metric.ball t₂ η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hmin1 : min η (1 - t₂) ≤ η := min_le_left _ _
        have hs_le : s ≤ t₂ + min η (1 - t₂) / 2 := min_le_right _ _
        constructor <;> linarith
      have hsT : s ∈ T :=
        ⟨⟨hs0, hs1⟩, ⟨⟨(hball hdist).1.1.le, (hball hdist).1.2.le⟩,
          ⟨(hball hdist).2.1.le, (hball hdist).2.2.le⟩⟩⟩
      exact absurd (le_csSup ⟨1, fun _ ht => ht.1.2⟩ hsT) (not_le_of_gt hs_gt)
    have hxL_not_range : (xL, y₀) ∉ Set.range γ := by
      intro hmem
      apply hball_δ _ hmem
      rw [mem_ball_point]
      refine ⟨?_, by simpa using hδ⟩
      rw [abs_of_pos (by linarith)]
      linarith
    have ht₁_ne_xL : γR t₁ ≠ (xL, y₀) := fun h => hxL_not_range ⟨clamp t₁, h⟩
    have ht₂_ne_xL : γR t₂ ≠ (xL, y₀) := fun h => hxL_not_range ⟨clamp t₂, h⟩
    have hjoin_base_t₁ : JoinedIn Kᶜ base (γR t₁) := by
      refine ⟨⟨⟨fun s => γR ((s : ℝ) * t₁),
        hγR_cont.comp (continuous_subtype_val.mul continuous_const)⟩, ?_, ?_⟩, ?_⟩
      · have hcl0 : clamp 0 = 0 := Subtype.ext (hclamp_mem 0 ⟨le_rfl, zero_le_one⟩)
        dsimp [γR]
        simp [hcl0, γ.source]
      · simp [γR]
      · rintro s (hP | hseg)
        · exact hγ _ hP
        · by_cases hs1 : (s : ℝ) = 1
          · change γR ((s : ℝ) * t₁) ∈ segment ℝ (x₀, y₀) (x₁, y₀) at hseg
            rw [hs1, one_mul] at hseg
            exact hBoundary_not_seg (γR t₁) ht₁_mem.2 ht₁_not_O ht₁_ne_xL hseg
          · have hslt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
            have hst1_0 : 0 ≤ (s : ℝ) * t₁ := mul_nonneg s.2.1 ht₁_mem.1.1
            have hst1_lt : (s : ℝ) * t₁ < t₁ := mul_lt_of_lt_one_left ht₁_pos hslt1
            have hst1_1 : (s : ℝ) * t₁ ≤ 1 := le_trans hst1_lt.le ht₁_mem.1.2
            have hcl_eq : clamp ((s : ℝ) * t₁) =
                ⟨(s : ℝ) * t₁, ⟨hst1_0, hst1_1⟩⟩ :=
              Subtype.ext (hclamp_mem ((s : ℝ) * t₁) ⟨hst1_0, hst1_1⟩)
            have hseg' : γ ⟨(s : ℝ) * t₁, ⟨hst1_0, hst1_1⟩⟩ ∈ segment ℝ (x₀, y₀) (x₁, y₀) := by
              dsimp [γR] at hseg
              rwa [hcl_eq] at hseg
            have hR : γR ((s : ℝ) * t₁) ∈ R := by
              dsimp [γR]
              rw [hcl_eq]
              exact hseg_to_R ⟨(s : ℝ) * t₁, ⟨hst1_0, hst1_1⟩⟩ hseg'
            have hinT : (s : ℝ) * t₁ ∈ T := ⟨⟨hst1_0, hst1_1⟩, hR⟩
            exact absurd (csInf_le ⟨0, fun _ ht => ht.1.1⟩ hinT) (not_le_of_gt hst1_lt)
    have hjoin_t₂_q : JoinedIn Kᶜ (γR t₂) q := by
      refine ⟨⟨⟨fun s => γR ((1 - (s : ℝ)) * t₂ + (s : ℝ)),
        hγR_cont.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val)⟩, ?_, ?_⟩, ?_⟩
      · simp [γR]
      · have hcl1 : clamp 1 = 1 := Subtype.ext (hclamp_mem 1 ⟨zero_le_one, le_rfl⟩)
        dsimp [γR]
        simp [hcl1, γ.target]
      · rintro s (hP | hseg)
        · exact hγ _ hP
        · by_cases hs0 : (s : ℝ) = 0
          · change γR ((1 - (s : ℝ)) * t₂ + (s : ℝ)) ∈ segment ℝ (x₀, y₀) (x₁, y₀) at hseg
            rw [hs0, sub_zero, one_mul, add_zero] at hseg
            exact hBoundary_not_seg (γR t₂) ht₂_mem.2 ht₂_not_O ht₂_ne_xL hseg
          · have hsgt0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
            let u : ℝ := (1 - (s : ℝ)) * t₂ + (s : ℝ)
            have hu_gt : t₂ < u := by
              dsimp [u]
              nlinarith [ht₂_lt1]
            have hu_0 : 0 ≤ u := le_trans ht₂_mem.1.1 hu_gt.le
            have hu_1 : u ≤ 1 := by
              dsimp [u]
              nlinarith [s.2.1, s.2.2, ht₂_mem.1.2]
            have hcl_eq : clamp u = ⟨u, ⟨hu_0, hu_1⟩⟩ :=
              Subtype.ext (hclamp_mem u ⟨hu_0, hu_1⟩)
            have hseg' : γ ⟨u, ⟨hu_0, hu_1⟩⟩ ∈ segment ℝ (x₀, y₀) (x₁, y₀) := by
              change γ (clamp u) ∈ segment ℝ (x₀, y₀) (x₁, y₀) at hseg
              rwa [hcl_eq] at hseg
            have hR : γR u ∈ R := by
              dsimp [γR]
              rw [hcl_eq]
              exact hseg_to_R ⟨u, ⟨hu_0, hu_1⟩⟩ hseg'
            have hinT : u ∈ T := ⟨⟨hu_0, hu_1⟩, hR⟩
            exact absurd (le_csSup ⟨1, fun _ ht => ht.1.2⟩ hinT) (not_le_of_gt hu_gt)
    have hjoin_mid1 : JoinedIn Kᶜ (γR t₁) hub :=
      hBoundary_arc (γR t₁) ht₁_mem.2 ht₁_not_O ht₁_ne_xL
    have hjoin_mid2 : JoinedIn Kᶜ hub (γR t₂) :=
      (hBoundary_arc (γR t₂) ht₂_mem.2 ht₂_not_O ht₂_ne_xL).symm
    exact ((hjoin_base_t₁.trans hjoin_mid1).trans hjoin_mid2).trans hjoin_t₂_q
  · refine ⟨γ, ?_⟩
    rintro t (hP | hseg)
    · exact hγ t hP
    · exact hhit ⟨t, hseg_to_R t hseg⟩

private lemma homeomorph_image_compl (e : Point ≃ₜ Point) (s : Set Point) :
    (e '' s)ᶜ = e '' sᶜ := by
  ext x
  constructor
  · intro hx
    exact ⟨e.symm x, fun h => hx ⟨e.symm x, h, e.apply_symm_apply x⟩, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hez⟩
    exact hy (e.injective hez.symm ▸ hz)

private lemma isPathConnected_compl_union_segment_of_homeomorph
    (e : Point ≃ₜ Point)
    (he_seg : ∀ u v : Point, e '' segment ℝ u v = segment ℝ (e u) (e v))
    {P : Set Point} {c b : Point}
    (h_target : IsPathConnected ((e '' P) ∪ segment ℝ (e c) (e b))ᶜ) :
    IsPathConnected (P ∪ segment ℝ c b)ᶜ := by
  have himg : (e '' P) ∪ segment ℝ (e c) (e b) = e '' (P ∪ segment ℝ c b) := by
    rw [← he_seg c b, ← image_union]
  have hcompl : ((e '' P) ∪ segment ℝ (e c) (e b))ᶜ = e '' (P ∪ segment ℝ c b)ᶜ := by
    rw [himg, homeomorph_image_compl]
  have hpc : IsPathConnected (e.symm '' ((e '' P ∪ segment ℝ (e c) (e b))ᶜ)) :=
    h_target.image' e.symm.continuous.continuousOn
  rw [hcompl] at hpc
  simpa [Set.image_image, e.symm_apply_apply] using hpc

private def reflX : Point ≃ₜ Point where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

private def swapXY : Point ≃ₜ Point where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := continuous_snd.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk continuous_fst

private lemma reflX_image_segment (u v : Point) :
    reflX '' segment ℝ u v = segment ℝ (reflX u) (reflX v) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, hqt⟩ := mem_segment_point.mp hq
    rw [mem_segment_point]
    refine ⟨t, ht, ?_⟩
    rw [hqt]
    ext <;> (simp [reflX]; try ring)
  · intro hp
    obtain ⟨t, ht, hpt⟩ := mem_segment_point.mp hp
    refine ⟨reflX p, ?_, by simp [reflX]⟩
    rw [mem_segment_point]
    refine ⟨t, ht, ?_⟩
    rw [hpt]
    ext <;> (simp [reflX]; try ring)

private lemma swapXY_image_segment (u v : Point) :
    swapXY '' segment ℝ u v = segment ℝ (swapXY u) (swapXY v) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht, hqt⟩ := mem_segment_point.mp hq
    rw [mem_segment_point]
    refine ⟨t, ht, ?_⟩
    rw [hqt]
    ext <;> rfl
  · intro hp
    obtain ⟨t, ht, hpt⟩ := mem_segment_point.mp hp
    refine ⟨swapXY p, ?_, by simp [swapXY]⟩
    rw [mem_segment_point]
    refine ⟨t, ht, ?_⟩
    rw [hpt]
    ext <;> rfl

private lemma isPathConnected_compl_union_segment_horiz
    {P : Set Point} {c b : Point}
    (hc2 : c.2 = b.2)
    (hne : c.1 ≠ b.1)
    (hPc : IsCompact P)
    (hP_pathc : IsPathConnected Pᶜ)
    (hcP : c ∈ P)
    (hinter : ∀ q ∈ segment ℝ c b, q ∈ P → q = c) :
    IsPathConnected (P ∪ segment ℝ c b)ᶜ := by
  rcases c with ⟨cx, cy⟩
  rcases b with ⟨bx, by'⟩
  dsimp at hc2 hne
  subst hc2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isPathConnected_compl_union_segment_right hlt hPc hP_pathc hcP hinter
  · refine isPathConnected_compl_union_segment_of_homeomorph reflX reflX_image_segment ?_
    have hlt : -cx < -bx := by linarith
    have hPc' : IsCompact (reflX '' P) := hPc.image reflX.continuous
    have hP_pathc' : IsPathConnected (reflX '' P)ᶜ := by
      rw [homeomorph_image_compl]
      exact hP_pathc.image' reflX.continuous.continuousOn
    have hcP' : (-cx, cy) ∈ reflX '' P := mem_image_of_mem reflX hcP
    have hinter' : ∀ q ∈ segment ℝ (-cx, cy) (-bx, cy), q ∈ reflX '' P → q = (-cx, cy) := by
      intro q hq hqP
      change q ∈ segment ℝ (reflX (cx, cy)) (reflX (bx, cy)) at hq
      rw [← reflX_image_segment] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      have hq₀P : q₀ ∈ P := (reflX.injective.mem_set_image).mp hqP
      exact congrArg reflX (hinter q₀ hq₀ hq₀P)
    exact isPathConnected_compl_union_segment_right hlt hPc' hP_pathc' hcP' hinter'

private lemma isPathConnected_compl_union_segment
    {P : Set Point} {c b : Point}
    (halign : AxisAligned c b)
    (hne : c ≠ b)
    (hPc : IsCompact P)
    (hP_pathc : IsPathConnected Pᶜ)
    (hcP : c ∈ P)
    (hinter : ∀ q ∈ segment ℝ c b, q ∈ P → q = c) :
    IsPathConnected (P ∪ segment ℝ c b)ᶜ := by
  rcases halign with h1 | h2
  · refine isPathConnected_compl_union_segment_of_homeomorph swapXY swapXY_image_segment ?_
    have hc2' : (swapXY c).2 = (swapXY b).2 := h1
    have hne1' : (swapXY c).1 ≠ (swapXY b).1 := by
      intro heq
      apply hne
      exact Prod.ext h1 heq
    have hPc' : IsCompact (swapXY '' P) := hPc.image swapXY.continuous
    have hP_pathc' : IsPathConnected (swapXY '' P)ᶜ := by
      rw [homeomorph_image_compl]
      exact hP_pathc.image' swapXY.continuous.continuousOn
    have hcP' : swapXY c ∈ swapXY '' P := mem_image_of_mem swapXY hcP
    have hinter' : ∀ q ∈ segment ℝ (swapXY c) (swapXY b), q ∈ swapXY '' P → q = swapXY c := by
      intro q hq hqP
      rw [← swapXY_image_segment] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      have hq₀P : q₀ ∈ P := (swapXY.injective.mem_set_image).mp hqP
      exact congrArg swapXY (hinter q₀ hq₀ hq₀P)
    exact isPathConnected_compl_union_segment_horiz hc2' hne1' hPc' hP_pathc' hcP' hinter'
  · have hne1 : c.1 ≠ b.1 := fun h1 => hne (Prod.ext h1 h2)
    exact isPathConnected_compl_union_segment_horiz h2 hne1 hPc hP_pathc hcP hinter

private lemma attach_segment_goodSet {U P : Set Point} {a b : Point}
    (hG : GoodSet U P) (haP : a ∈ P) (hbP : b ∉ P)
    (halign : AxisAligned a b) (hsegU : segment ℝ a b ⊆ U) :
    ∃ P' : Set Point, GoodSet U P' ∧ P ⊆ P' ∧ b ∈ P' := by
  rcases hG with ⟨hPU, hPcomp, hPpath, hPpathc, E, hEne, hEprop, hPeq⟩
  let f : ℝ → Point := AffineMap.lineMap a b
  have hf_cont : Continuous f := AffineMap.lineMap_continuous
  have hf_coord : ∀ t : ℝ,
      f t = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
    intro t
    ext <;> simp [f, AffineMap.lineMap_apply_module, smul_eq_mul]
  let A : Set ℝ := Icc 0 1 ∩ f ⁻¹' P
  have hA_closed : IsClosed A := isClosed_Icc.inter (hPcomp.isClosed.preimage hf_cont)
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [f] using haP⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht => ht.1.2⟩
  let tStar : ℝ := sSup A
  have htStar_mem : tStar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have h1_not_A : (1 : ℝ) ∉ A := fun h => hbP (by simpa [f] using h.2)
  let c : Point := f tStar
  have hcP : c ∈ P := htStar_mem.2
  have hc_ne_b : c ≠ b := fun h => hbP (h ▸ hcP)
  have hc_align : AxisAligned c b := by
    dsimp [c]
    rw [hf_coord]
    rcases halign with h1 | h2
    · left
      dsimp
      rw [h1]
      ring
    · right
      dsimp
      rw [h2]
      ring
  have hc_seg : c ∈ segment ℝ a b :=
    segment_eq_image_lineMap ℝ a b ▸ ⟨tStar, htStar_mem.1, rfl⟩
  have hseg_sub : segment ℝ c b ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hc_seg (right_mem_segment ℝ a b)
  have hsegU' : segment ℝ c b ⊆ U := hseg_sub.trans hsegU
  have hinter : ∀ q ∈ segment ℝ c b, q ∈ P → q = c := by
    intro q hq hqP
    obtain ⟨u, hu, hqu⟩ := mem_segment_point.mp hq
    let s : ℝ := (1 - u) * tStar + u
    have hqs : q = f s := by
      rw [hqu]
      dsimp [c]
      rw [hf_coord tStar, hf_coord s]
      ext <;> dsimp [s] <;> ring
    have hs0 : 0 ≤ s := by
      dsimp [s]
      nlinarith [hu.1, hu.2, htStar_mem.1.1]
    have hs1 : s ≤ 1 := by
      dsimp [s]
      nlinarith [hu.1, hu.2, htStar_mem.1.2]
    have hts : tStar ≤ s := by
      dsimp [s]
      nlinarith [hu.1, htStar_mem.1.2]
    have hsA : s ∈ A := ⟨⟨hs0, hs1⟩, by change f s ∈ P; rwa [← hqs]⟩
    have hst : s ≤ tStar := le_csSup hA_bdd hsA
    have hs_eq : s = tStar := le_antisymm hst hts
    rw [hqs, hs_eq]
  have hPpathc' : IsPathConnected (P ∪ segment ℝ c b)ᶜ :=
    isPathConnected_compl_union_segment hc_align hc_ne_b hPcomp hPpathc hcP hinter
  have hPpath' : IsPathConnected (P ∪ segment ℝ c b) :=
    hPpath.union ((convex_segment c b).isPathConnected ⟨c, left_mem_segment ℝ c b⟩)
      ⟨c, hcP, left_mem_segment ℝ c b⟩
  refine ⟨P ∪ segment ℝ c b, ⟨union_subset hPU hsegU',
    hPcomp.union (isCompact_segment_point c b), hPpath', hPpathc', insert (c, b) E,
    Finset.insert_nonempty _ _, ?_, ?_⟩, subset_union_left, Or.inr (right_mem_segment ℝ c b)⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heE
    · exact ⟨hc_ne_b, hc_align⟩
    · exact hEprop e heE
  · ext x
    simp [hPeq, or_comm]

private inductive AxisReach (U : Set Point) (p₀ : Point) : Point → Prop
  | base : p₀ ∈ U → AxisReach U p₀ p₀
  | step (a b : Point) : AxisReach U p₀ a → AxisAligned a b → segment ℝ a b ⊆ U →
      AxisReach U p₀ b

private lemma axisReach_mem {U : Set Point} {p₀ p : Point} (h : AxisReach U p₀ p) :
    p ∈ U := by
  induction h with
  | base h0 => exact h0
  | step _ _ _ _ hseg _ => exact hseg (right_mem_segment ℝ _ _)

private lemma isOpen_axisReach {U : Set Point} {p₀ : Point} (hU : IsOpen U) :
    IsOpen {p | AxisReach U p₀ p} := by
  rw [Metric.isOpen_iff]
  intro q hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q (axisReach_mem hq)
  refine ⟨r, hr, fun q' hq' => ?_⟩
  rw [mem_ball_point] at hq'
  let m : Point := (q'.1, q.2)
  have hseg1 : segment ℝ q m ⊆ U := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_segment_point.mp hz
    apply hball
    rw [mem_ball_point, hzt]
    refine ⟨?_, ?_⟩ <;> dsimp [m]
    · have : (1 - t) * q.1 + t * q'.1 - q.1 = t * (q'.1 - q.1) := by ring
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg (q'.1 - q.1), hq'.1]
    · have : (1 - t) * q.2 + t * q.2 - q.2 = 0 := by ring
      rw [this, abs_zero]
      exact hr
  have hseg2 : segment ℝ m q' ⊆ U := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_segment_point.mp hz
    apply hball
    rw [mem_ball_point, hzt]
    refine ⟨?_, ?_⟩ <;> dsimp [m]
    · have : (1 - t) * q'.1 + t * q'.1 - q.1 = q'.1 - q.1 := by ring
      rw [this]
      exact hq'.1
    · have : (1 - t) * q.2 + t * q'.2 - q.2 = t * (q'.2 - q.2) := by ring
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg (q'.2 - q.2), hq'.2]
  exact AxisReach.step m q' (AxisReach.step q m hq (Or.inr rfl) hseg1) (Or.inl rfl) hseg2

private lemma isOpen_diff_axisReach {U : Set Point} {p₀ : Point} (hU : IsOpen U) :
    IsOpen (U \ {p | AxisReach U p₀ p}) := by
  rw [Metric.isOpen_iff]
  intro q ⟨hqU, hqnA⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU q hqU
  refine ⟨r, hr, fun q' hq' => ⟨hball hq', fun hq'A => hqnA ?_⟩⟩
  rw [mem_ball_point] at hq'
  let n : Point := (q.1, q'.2)
  have hseg1 : segment ℝ q' n ⊆ U := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_segment_point.mp hz
    apply hball
    rw [mem_ball_point, hzt]
    refine ⟨?_, ?_⟩ <;> dsimp [n]
    · have : (1 - t) * q'.1 + t * q.1 - q.1 = (1 - t) * (q'.1 - q.1) := by ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [ht.1, abs_nonneg (q'.1 - q.1), hq'.1]
    · have : (1 - t) * q'.2 + t * q'.2 - q.2 = q'.2 - q.2 := by ring
      rw [this]
      exact hq'.2
  have hseg2 : segment ℝ n q ⊆ U := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_segment_point.mp hz
    apply hball
    rw [mem_ball_point, hzt]
    refine ⟨?_, ?_⟩ <;> dsimp [n]
    · have : (1 - t) * q.1 + t * q.1 - q.1 = 0 := by ring
      rw [this, abs_zero]
      exact hr
    · have : (1 - t) * q'.2 + t * q.2 - q.2 = (1 - t) * (q'.2 - q.2) := by ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [ht.1, abs_nonneg (q'.2 - q.2), hq'.2]
  exact AxisReach.step n q (AxisReach.step q' n hq'A (Or.inr rfl) hseg1) (Or.inl rfl) hseg2

private lemma axisReach_of_mem {U : Set Point} {p₀ w : Point}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hp₀ : p₀ ∈ U) (hw : w ∈ U) : AxisReach U p₀ w := by
  have hsub : U ⊆ {p | AxisReach U p₀ p} :=
    hU_conn.isPreconnected.subset_left_of_subset_union
      (isOpen_axisReach hU_open)
      (isOpen_diff_axisReach hU_open)
      disjoint_sdiff_self_right
      (fun x hx => by
        by_cases hxA : AxisReach U p₀ x
        · exact Or.inl hxA
        · exact Or.inr ⟨hx, hxA⟩)
      ⟨p₀, hp₀, AxisReach.base hp₀⟩
  exact hsub hw

private lemma goodSet_reach {U P : Set Point} {p₀ w : Point}
    (hG : GoodSet U P) (hp₀ : p₀ ∈ P) (hreach : AxisReach U p₀ w) :
    ∃ P' : Set Point, GoodSet U P' ∧ P ⊆ P' ∧ w ∈ P' := by
  induction hreach with
  | base _ => exact ⟨P, hG, subset_rfl, hp₀⟩
  | step a b _ halign hseg ih =>
    obtain ⟨P₁, hG₁, hPP₁, haP₁⟩ := ih
    by_cases hbP₁ : b ∈ P₁
    · exact ⟨P₁, hG₁, hPP₁, hbP₁⟩
    · obtain ⟨P₂, hG₂, hP₁P₂, hbP₂⟩ := attach_segment_goodSet hG₁ haP₁ hbP₁ halign hseg
      exact ⟨P₂, hG₂, hPP₁.trans hP₁P₂, hbP₂⟩

private lemma goodSet_base {U : Set Point} {s₀ : Point}
    (hU : IsOpen U) (hs₀ : s₀ ∈ U) :
    ∃ P : Set Point, GoodSet U P ∧ s₀ ∈ P := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  let s₁ : Point := (s₀.1 + r / 2, s₀.2)
  let P₀ : Set Point := segment ℝ s₀ s₁
  have hs01 : s₀ ≠ s₁ := by
    intro h
    have := congrArg Prod.fst h
    dsimp [s₁] at this
    linarith
  have hsegU : P₀ ⊆ U := by
    intro q hq
    apply hball
    obtain ⟨t, ht, hqt⟩ := mem_segment_point.mp hq
    rw [mem_ball_point, hqt]
    refine ⟨?_, ?_⟩ <;> dsimp [s₁]
    · have : (1 - t) * s₀.1 + t * (s₀.1 + r / 2) - s₀.1 = t * (r / 2) := by ring
      rw [this, abs_of_nonneg (mul_nonneg ht.1 (half_pos hr).le)]
      nlinarith [ht.2]
    · have : (1 - t) * s₀.2 + t * s₀.2 - s₀.2 = 0 := by ring
      rw [this, abs_zero]
      exact hr
  have hP0_eq : ({s₀} : Set Point) ∪ P₀ = P₀ := by
    ext x
    constructor
    · rintro (hx | hx)
      · rw [hx]
        exact left_mem_segment ℝ s₀ s₁
      · exact hx
    · exact fun hx => Or.inr hx
  have hP0_pathc : IsPathConnected P₀ᶜ := by
    rw [← hP0_eq]
    exact isPathConnected_compl_union_segment (Or.inr rfl) hs01
      isCompact_singleton (isPathConnected_compl_singleton s₀) rfl fun _ _ h => h
  refine ⟨P₀, ⟨hsegU, isCompact_segment_point s₀ s₁,
    (convex_segment s₀ s₁).isPathConnected ⟨s₀, left_mem_segment ℝ s₀ s₁⟩, hP0_pathc,
    {(s₀, s₁)}, Finset.singleton_nonempty _, ?_, ?_⟩, left_mem_segment ℝ s₀ s₁⟩
  · intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact ⟨hs01, Or.inr rfl⟩
  · ext x
    simp [P₀]

end OpgObstacleH1Proof

theorem OMA.solution : OMA.R_opg_obstacle_number_of_planar_graphs_R1.H1 := by
  classical
  intro U S hU_open hU_conn hS_ne hSU
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨P₀, hG₀, hs₀P₀⟩ := OpgObstacleH1Proof.goodSet_base hU_open (hSU hs₀)
  have hall : ∀ T : Finset (ℝ × ℝ), (T : Set (ℝ × ℝ)) ⊆ U →
      ∃ P : Set (ℝ × ℝ), OpgObstacleH1Proof.GoodSet U P ∧ s₀ ∈ P ∧ (T : Set (ℝ × ℝ)) ⊆ P := by
    intro T hTU
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨P₀, hG₀, hs₀P₀, by simp⟩
    | @insert w T _ ih =>
      have hTU' : (T : Set (ℝ × ℝ)) ⊆ U := by
        intro x hx
        exact hTU (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
      obtain ⟨P, hGP, hs₀P, hTP⟩ := ih hTU'
      have hwU : w ∈ U := hTU (Finset.mem_coe.mpr (Finset.mem_insert_self w T))
      have hreach := OpgObstacleH1Proof.axisReach_of_mem hU_open hU_conn (hSU hs₀) hwU
      obtain ⟨P', hGP', hPP', hwP'⟩ := OpgObstacleH1Proof.goodSet_reach hGP hs₀P hreach
      refine ⟨P', hGP', hPP' hs₀P, ?_⟩
      intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxT
      · exact hwP'
      · exact hPP' (hTP hxT)
  obtain ⟨P, hGP, _, hSP⟩ := hall S hSU
  exact ⟨P, hGP.isPolygon, hSP, hGP.1⟩
