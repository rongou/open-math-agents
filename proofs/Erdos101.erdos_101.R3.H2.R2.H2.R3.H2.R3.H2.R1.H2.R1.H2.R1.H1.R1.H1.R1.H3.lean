import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Each selected line has a constant value of the second coordinate minus the first.
Distinct such lines have disjoint sets of four points.

The slope characterization and disjoint-union count are adapted from the merged
proofs/Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R3.H1.lean (Apache-2.0). -/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_mem_iff_slope_eq (s : ℝ) {x y : ℝ²} (hxy : x ≠ y)
    (hsl : x 1 - s * x 0 = y 1 - s * y 0) :
    ∀ r : ℝ², r ∈ line[ℝ, x, y] ↔ r 1 - s * r 0 = x 1 - s * x 0 := by
  intro r
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hy1 : y 1 = x 1 - s * x 0 + s * y 0 := by linarith
    rw [hy1]
    ring
  · intro hr
    have hx0 : y 0 - x 0 ≠ 0 := by
      intro h0
      apply hxy
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · linarith
      · have : x 0 = y 0 := by linarith
        rw [this] at hsl
        linarith
    refine ⟨(r 0 - x 0) / (y 0 - x 0), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · field_simp [hx0]; ring
    · have hy1 : y 1 = x 1 - s * x 0 + s * y 0 := by linarith
      have hr1 : r 1 = x 1 - s * x 0 + s * r 0 := by linarith
      rw [hy1, hr1]
      field_simp [hx0]
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro s C _ _
  refine ⟨8 * s + 1, ?_⟩
  rintro T B hT ⟨U, L, G, hbase, hsub, hdense, hslope⟩
  obtain ⟨_, _, _, _, _, _, _, _, hUT, _, _, _, _, _, _, _, _, _, hlines, _⟩ := hbase
  have hfour (l) (hl : l ∈ G) : l ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    (hlines l (hsub hl)).1
  have hlevel (l) (hl : l ∈ G) : ∃ c : ℝ, ∀ r : ℝ², r ∈ l ↔ r 1 - r 0 = c := by
    obtain ⟨a, _, b, _, hab, he⟩ := (hfour l hl).1
    have ha : a ∈ l := he ▸ left_mem_affineSpan_pair ℝ a b
    have hb : b ∈ l := he ▸ right_mem_affineSpan_pair ℝ a b
    obtain ⟨hp, heq⟩ := hslope l hl
    have hpos := hp a ha b hb hab
    have hd : b 1 - a 1 = b 0 - a 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq a ha b hb hab) with h | h
      · exact h
      · rw [h] at hpos
        nlinarith [sq_nonneg (b 0 - a 0)]
    refine ⟨a 1 - a 0, fun r ↦ ?_⟩
    rw [← he]
    have habSlope : a 1 - 1 * a 0 = b 1 - 1 * b 0 := by linarith
    simpa using line_mem_iff_slope_eq 1 hab habSlope r
  let pts := fun l : AffineSubspace ℝ ℝ² ↦ U.filter (fun p ↦ p ∈ l)
  have hdisj : (G : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro l hl m hm hne
    apply Finset.disjoint_left.mpr
    intro p hpl hpm
    obtain ⟨c, hc⟩ := hlevel l hl
    obtain ⟨d, hd⟩ := hlevel m hm
    have hcd := ((hc p).mp (Finset.mem_filter.mp hpl).2).symm.trans
      ((hd p).mp (Finset.mem_filter.mp hpm).2)
    apply hne
    ext z
    rw [hc, hd, hcd]
  have hsize (l) (hl : l ∈ G) : (pts l).card = 4 := by
    have hcoe : (↑(pts l) : Set ℝ²) = (↑l : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x
      simp [pts, and_comm]
    simpa [← hcoe] using (hfour l hl).2
  have hunion : G.biUnion pts ⊆ U := by
    intro p hp
    obtain ⟨l, _, hpl⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpl).1
  have hbound : 4 * G.card ≤ T.card := calc
    4 * G.card = ∑ l ∈ G, (pts l).card := by
      rw [Finset.sum_congr rfl hsize]
      simp [Nat.mul_comm]
    _ = (G.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card (hunion.trans hUT)
  have hscaled := Nat.mul_le_mul_left (24 * s) hbound
  have hstrict := Nat.mul_lt_mul_of_pos_right (show 8 * s < T.card by omega)
    (show 0 < T.card by omega)
  nlinarith only [hdense, hscaled, hstrict]
