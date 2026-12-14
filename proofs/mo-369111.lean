import OMAStatements.S_mo_369111

open Set Topology

namespace OMA.S_mo_369111

abbrev planeSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

abbrev rect (s t : Set ℝ) : Set (ℝ × ℝ) := planeSquare ∩ (s ×ˢ t)

abbrev relativelyOpen (S : Set (ℝ × ℝ)) : Prop :=
  ∃ O : Set (ℝ × ℝ), IsOpen O ∧ S = planeSquare ∩ O

lemma mem_rect {z : ℝ × ℝ} {s t : Set ℝ} :
    z ∈ rect s t ↔ (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) ∧ z.1 ∈ s ∧ z.2 ∈ t := by
  simp only [rect, planeSquare, mem_inter_iff, mem_prod, mem_Icc]
  tauto

lemma rect_relopen {s t : Set ℝ} (hs : IsOpen s) (ht : IsOpen t) :
    relativelyOpen (rect s t) := ⟨s ×ˢ t, hs.prod ht, rfl⟩

lemma relopen_union {S T : Set (ℝ × ℝ)} (hs : relativelyOpen S) (ht : relativelyOpen T) :
    relativelyOpen (S ∪ T) := by
  obtain ⟨O, ho, rfl⟩ := hs
  obtain ⟨P, hp, rfl⟩ := ht
  exact ⟨O ∪ P, ho.union hp, (inter_union_distrib_left ..).symm⟩

lemma rect_preconnected {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    IsPreconnected (rect s t) :=
  (((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1)).inter (hs.prod ht)).isPreconnected

lemma frontier_bottom {z : ℝ × ℝ} (hz : z ∈ planeSquare)
    (hx : 0 < z.1) (hx' : z.1 < 1) (hy : z.2 < 1) :
    z ∈ frontier planeSquare ↔ z.2 = 0 := by
  have hy0 : 0 ≤ z.2 := hz.2.1
  have hc : IsClosed planeSquare := isClosed_Icc.prod isClosed_Icc
  have hi : interior planeSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    change interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
    rw [interior_prod_eq, interior_Icc]
  rw [frontier, hc.closure_eq, hi]
  simp only [mem_sdiff, hz, true_and, mem_prod, mem_Ioo, hx, hx', hy, and_true, true_and]
  constructor <;> intro h <;> linarith

end OMA.S_mo_369111

open OMA.S_mo_369111

theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  dsimp only
  intro hall
  let a : ℝ × ℝ := (1/4, 0)
  let b : ℝ × ℝ := (3/4, 0)
  let m : ℝ × ℝ := (1/2, 0)
  let L := rect (Ioo 0 (1/3)) (Iio 1)
  let R := rect (Ioo (2/3) 1) (Iio 1)
  let T := rect (Ioo 0 1) (Ioo (1/2) 1)
  let B := rect (Ioo 0 1) (Iio (1/2))
  let H := (L ∪ T) ∪ R
  let U := H ∪ B
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (1/3 : ℝ) (2/3)
  let V := U ∩ S
  have ha : a ∈ H := Or.inl (Or.inl (by norm_num [L,a]))
  have hb : b ∈ H := Or.inr (by norm_num [R,b])
  have cH : IsPreconnected H := by
    refine IsPreconnected.union ((3/4 : ℝ), (3/4 : ℝ)) (Or.inr ?_) ?_
      (IsPreconnected.union ((1/4 : ℝ), (3/4 : ℝ)) ?_ ?_ ?_ ?_) ?_
    all_goals first | exact rect_preconnected (convex_Ioo ..) (convex_Iio ..) |
      exact rect_preconnected (convex_Ioo ..) (convex_Ioo ..) | norm_num [L,T,R]
  have uOpen : relativelyOpen U :=
    relopen_union (relopen_union (relopen_union (rect_relopen isOpen_Ioo isOpen_Iio)
      (rect_relopen isOpen_Ioo isOpen_Ioo)) (rect_relopen isOpen_Ioo isOpen_Iio))
      (rect_relopen isOpen_Ioo isOpen_Iio)
  have vOpen : relativelyOpen V := by
    obtain ⟨O, ho, hU⟩ := uOpen
    refine ⟨O ∩ S, ho.inter (isOpen_Ioo.preimage continuous_fst), ?_⟩
    change U ∩ S = planeSquare ∩ (O ∩ S)
    rw [hU, inter_assoc]
  have cU : IsConnected U :=
    ⟨⟨a, Or.inl ha⟩, IsPreconnected.union a ha (by norm_num [B,a]) cH
      (rect_preconnected (convex_Ioo ..) (convex_Iio ..))⟩
  have bounds {z : ℝ × ℝ} (hz : z ∈ U) :
      z ∈ planeSquare ∧ 0 < z.1 ∧ z.1 < 1 ∧ z.2 < 1 := by
    rcases hz with (((hz | hz) | hz) | hz)
    · have h := (mem_rect.mp hz).2.2
      exact ⟨hz.1,h.1.1,by linarith [h.1.2],h.2⟩
    · have h := (mem_rect.mp hz).2.2
      exact ⟨hz.1,h.1.1,h.1.2,h.2.2⟩
    · have h := (mem_rect.mp hz).2.2
      exact ⟨hz.1,by linarith [h.1.1],h.1.2,h.2⟩
    · have h := (mem_rect.mp hz).2.2
      have hl : z.2 < (1 : ℝ)/2 := h.2
      exact ⟨hz.1,h.1.1,h.1.2,by linarith⟩
  have uFront : U ∩ frontier planeSquare = Ioo (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hf⟩
      obtain ⟨hq, hx, hx', hy⟩ := bounds hz
      exact ⟨⟨hx,hx'⟩, mem_singleton_iff.mpr ((frontier_bottom hq hx hx' hy).mp hf)⟩
    · rintro ⟨hx, hz⟩
      have hy : z.2 = 0 := mem_singleton_iff.mp hz
      have hB : z ∈ B := mem_rect.mpr ⟨⟨hx.1.le, hx.2.le⟩, by simp [hy], hx, by norm_num [hy]⟩
      exact ⟨Or.inr hB, (frontier_bottom hB.1 hx.1 hx.2 (by norm_num [hy])).mpr hy⟩
  have vFront : V ∩ frontier planeSquare = Ioo (1/3 : ℝ) (2/3) ×ˢ ({0} : Set ℝ) := by
    change (U ∩ S) ∩ frontier planeSquare = _
    rw [inter_right_comm, uFront]
    ext z
    change (z.1 ∈ Ioo 0 1 ∧ z.2 = 0) ∧ z.1 ∈ Ioo (1/3 : ℝ) (2/3) ↔
      z.1 ∈ Ioo (1/3 : ℝ) (2/3) ∧ z.2 = 0
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩,hx⟩
  have aUV : a ∈ U \ V := by
    refine ⟨Or.inl ha, fun h => ?_⟩
    have hs : a ∈ S := h.2
    norm_num [S,a] at hs
  have sep : b ∉ connectedComponentIn (U \ V) a := by
    intro hc
    have hp : IsPreconnected (connectedComponentIn (U \ V) a) := isPreconnected_connectedComponentIn
    obtain ⟨z,hz,he⟩ := hp.intermediate_value (mem_connectedComponentIn aUV) hc
      continuous_fst.continuousOn (show (1/2 : ℝ) ∈ Icc a.1 b.1 by norm_num [a,b])
    have h := connectedComponentIn_subset _ _ hz
    exact h.2 ⟨h.1, by norm_num [S,he]⟩
  have hm : m ∈ V := ⟨Or.inr (by norm_num [B,m]), by norm_num [S,m]⟩
  have noMid {z : ℝ × ℝ} (hz : z ∈ V) (he : z.2 = 1/2) : False := by
    have hx : z.1 ∈ Ioo (1/3 : ℝ) (2/3) := hz.2
    rcases hz.1 with (((h | h) | h) | h)
    · exact (not_lt_of_ge hx.1.le) (mem_rect.mp h).2.2.1.2
    · have ht : (1 : ℝ)/2 < z.2 := (mem_rect.mp h).2.2.2.1
      linarith
    · exact (not_lt_of_ge hx.2.le) (mem_rect.mp h).2.2.1.1
    · have ht : z.2 < (1 : ℝ)/2 := (mem_rect.mp h).2.2.2
      linarith
  have subH : H ⊆ U \ connectedComponentIn V m := by
    intro z hz
    refine ⟨Or.inl hz, fun hc => ?_⟩
    have hv := connectedComponentIn_subset _ _ hc
    have hx : z.1 ∈ Ioo (1/3 : ℝ) (2/3) := hv.2
    rcases hz with ((h | h) | h)
    · exact (not_lt_of_ge hx.1.le) (mem_rect.mp h).2.2.1.2
    · have hp : IsPreconnected (connectedComponentIn V m) := isPreconnected_connectedComponentIn
      obtain ⟨w,hw,he⟩ := hp.intermediate_value (mem_connectedComponentIn hm) hc
        continuous_snd.continuousOn
        (show (1/2 : ℝ) ∈ Icc m.2 z.2 from ⟨by norm_num [m], (mem_rect.mp h).2.2.2.1.le⟩)
      exact noMid (connectedComponentIn_subset _ _ hw) he
    · exact (not_lt_of_ge hx.2.le) (mem_rect.mp h).2.2.1.1
  exact hall U V uOpen cU uFront inter_subset_left vOpen vFront sep
    (cH.subset_connectedComponentIn ha subH hb)
