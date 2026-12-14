import OMAReductions.R_Erdos101_erdos_101_R26

/-! Off-set intersections of two pencils. The on-set bound and two-point
line uniqueness are from @Cameron-Lyons in #93219. -/

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R26
open scoped Classical Finset

private lemma direction_of_missing {S : Finset ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (no : ¬ ∃ z : ℝ², z ∈ L ∧ z ∈ M) : L.direction = M.direction := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  obtain ⟨⟨r, _, s, _, hrs, rfl⟩, _⟩ := hM
  have empty : ((line[ℝ,p,q] : Set ℝ²) ∩ (line[ℝ,r,s] : Set ℝ²)) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp no
  have less := AffineSubspace.sup_direction_lt_of_nonempty_of_inter_empty
    ⟨p,left_mem_affineSpan_pair ..⟩ ⟨r,left_mem_affineSpan_pair ..⟩ empty
  have low := Submodule.finrank_lt_finrank_of_lt less
  have high := (line[ℝ,p,q] ⊔ line[ℝ,r,s]).direction.finrank_le
  have dimension : Module.finrank ℝ ℝ² = 2 := by simp
  have left : Module.finrank ℝ (line[ℝ,p,q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have right : Module.finrank ℝ (line[ℝ,r,s]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hrs)
  exact (Submodule.eq_of_le_of_finrank_le (le_sup_left (a := (line[ℝ,p,q]).direction)
    (b := (line[ℝ,r,s]).direction)) (by omega)).trans
    (Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)).symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R26.H1 := by
  classical
  intro S B a b ha hb _ hB Ba Bb
  let P := Ba ×ˢ Bb
  let cross (p : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    ∃ z : ℝ², z ∈ p.1 ∧ z ∈ p.2
  let good (p : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    ∃ z : ℝ², z ∈ p.1 ∧ z ∈ p.2 ∧ z ∉ S
  let E := P.filter good
  let off := P.filter (fun p => ¬ cross p)
  let onS := P.filter (fun p => ∃ z ∈ S, z ∈ p.1 ∧ z ∈ p.2)
  let g (p : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : good p then Classical.choose h else a
  have spec {p} (hp : p ∈ E) : g p ∈ p.1 ∧ g p ∈ p.2 ∧ g p ∉ S := by
    have h := (Finset.mem_filter.mp hp).2
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have few : off.card ≤ Ba.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq same
      obtain ⟨hpP, noP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqP, noQ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
      have dP := direction_of_missing (hB _ (Finset.mem_filter.mp hp1).1)
        (hB _ (Finset.mem_filter.mp hp2).1) noP
      have dQ := direction_of_missing (hB _ (Finset.mem_filter.mp hq1).1)
        (hB _ (Finset.mem_filter.mp hq2).1) noQ
      apply Prod.ext same
      apply (AffineSubspace.eq_iff_direction_eq_of_mem
        (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hq2).2.1).mpr
      exact dP.symm.trans ((congrArg AffineSubspace.direction same).trans dQ)
  have loss : (P.filter (fun p => ¬ good p)).card ≤ off.card + onS.card := by
    apply le_trans (Finset.card_le_card (t := off ∪ onS) _) (Finset.card_union_le _ _)
    intro p hp
    obtain ⟨hP, hbad⟩ := Finset.mem_filter.mp hp
    by_cases h : cross p
    · obtain ⟨z, hz1, hz2⟩ := h
      have hz : z ∈ S := by
        by_contra hn
        exact hbad ⟨z,hz1,hz2,hn⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,z,hz,hz1,hz2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  have count : onS.card ≤ 3 * Ba.card := bipencil_onS_crossings_le (b := b) hB ha
  have total := Finset.card_filter_add_card_filter_not (s := P) good
  change E.card + _ = P.card at total
  have cardP : P.card = Ba.card * Bb.card := Finset.card_product _ _
  refine ⟨E, g, Finset.filter_subset _ _, by omega, fun _ h => spec h, ?_⟩
  intro p hp q hq same
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  obtain ⟨h1,h2,hn⟩ := spec hp
  have z1 : g p ∈ q.1 := same ▸ (spec hq).1
  have z2 : g p ∈ q.2 := same ▸ (spec hq).2.1
  have na : a ≠ g p := fun eq => hn (eq ▸ ha)
  have nb : b ≠ g p := fun eq => hn (eq ▸ hb)
  apply Prod.ext
  · exact (line_through (hB _ (Finset.mem_filter.mp hp1).1) (Finset.mem_filter.mp hp1).2.1 h1 na).symm.trans
      (line_through (hB _ (Finset.mem_filter.mp hq1).1) (Finset.mem_filter.mp hq1).2.1 z1 na)
  · exact (line_through (hB _ (Finset.mem_filter.mp hp2).1) (Finset.mem_filter.mp hp2).2.1 h2 nb).symm.trans
      (line_through (hB _ (Finset.mem_filter.mp hq2).1) (Finset.mem_filter.mp hq2).2.1 z2 nb)
