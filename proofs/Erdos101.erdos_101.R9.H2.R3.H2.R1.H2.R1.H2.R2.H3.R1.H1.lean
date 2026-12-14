import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H3.R1
-- H1 := non-collinear pairwise linked corners (a, b, c) in T number at most
-- 12 alpha |S|^3 + 12 |richBases| |S|.
-- Proof: for a corner, a and b lie on a line l of L, a != b and c is off l (non-collinear), so c is
-- in the set R l of points linked to two points of l; charge the corner to (l, (a, b), c). A line
-- has 4 points of S, so at most 12 ordered pairs (a, b). Rich lines have |R l| <= |S|; the others
-- have |R l| < alpha |S|, and |L| <= |S|^2 because a line is determined by two of its points.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro α hα S L D onL F linked T corners richBases hF4
  let R : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => T.filter fun r => ∃ p ∈ T, ∃ q ∈ T,
    p ≠ q ∧ onL l p ∧ onL l q ∧ ¬ onL l r ∧ linked p r ∧ linked q r
  have hsub : corners ⊆ L.biUnion (fun l => ((F l).offDiag ×ˢ R l).image
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (w.1.1, (w.1.2, w.2)))) := by
    intro z hz
    obtain ⟨hzT, hab, hac, hbc, hdet⟩ := Finset.mem_filter.1 hz
    obtain ⟨ha, hbc'⟩ := Finset.mem_product.1 hzT
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc'
    obtain ⟨l, hl, hal, hbl⟩ := hab
    have hne : z.1 ≠ z.2.1 := by
      intro h
      apply hdet
      rw [← h]
      ring
    have hal' : z.1.2 = l.1 * z.1.1 + l.2 := hal
    have hbl' : z.2.1.2 = l.1 * z.2.1.1 + l.2 := hbl
    have hcl : ¬ onL l z.2.2 := by
      intro hc'
      have hc'' : z.2.2.2 = l.1 * z.2.2.1 + l.2 := hc'
      apply hdet
      linear_combination (z.2.1.1 - z.1.1) * hc'' - (z.2.2.1 - z.1.1) * hbl' +
        (z.2.2.1 - z.2.1.1) * hal'
    have haS : z.1 ∈ S := (Finset.mem_filter.1 ha).1
    have hbS : z.2.1 ∈ S := (Finset.mem_filter.1 hb).1
    rw [Finset.mem_biUnion]
    refine ⟨l, hl, Finset.mem_image.2 ⟨((z.1, z.2.1), z.2.2), Finset.mem_product.2
      ⟨Finset.mem_offDiag.2 ⟨Finset.mem_filter.2 ⟨haS, hal⟩, Finset.mem_filter.2 ⟨hbS, hbl⟩, hne⟩,
        Finset.mem_filter.2 ⟨hc, z.1, ha, z.2.1, hb, hne, hal, hbl, hcl, hac, hbc⟩⟩, rfl⟩⟩
  have hpiece : ∀ l ∈ L, (((F l).offDiag ×ˢ R l).image
      (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (w.1.1, (w.1.2, w.2)))).card ≤
      12 * (R l).card := by
    intro l hl
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.offDiag_card, hF4 l hl]
  have hRS : ∀ l, (R l).card ≤ S.card := fun l =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  have hLS : L.card ≤ S.card ^ 2 := by
    have hsubL : L ⊆ S.offDiag.image (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1),
          pq.1.2 - (pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1) * pq.1.1)) := by
      intro l hl
      have h1 : 1 < (F l).card := by rw [hF4 l hl]; norm_num
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
      obtain ⟨hpS, hpl⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqS, hql⟩ := Finset.mem_filter.1 hq
      have hpl' : p.2 = l.1 * p.1 + l.2 := hpl
      have hql' : q.2 = l.1 * q.1 + l.2 := hql
      have hx : q.1 - p.1 ≠ 0 := by
        intro h0
        apply hpq
        have h1' : p.1 = q.1 := by linarith
        exact Prod.ext h1' (by rw [hpl', hql', h1'])
      rw [Finset.mem_image]
      refine ⟨(p, q), Finset.mem_offDiag.2 ⟨hpS, hqS, hpq⟩, ?_⟩
      have hm : (q.2 - p.2) / (q.1 - p.1) = l.1 := by
        rw [div_eq_iff hx, hpl', hql']
        ring
      show ((q.2 - p.2) / (q.1 - p.1), p.2 - (q.2 - p.2) / (q.1 - p.1) * p.1) = l
      rw [hm]
      exact Prod.ext rfl (show p.2 - l.1 * p.1 = l.2 by linarith)
    calc L.card ≤ _ := Finset.card_le_card hsubL
      _ ≤ S.offDiag.card := Finset.card_image_le
      _ ≤ S.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  have hcount : corners.card ≤ ∑ l ∈ L, 12 * (R l).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hpiece))
  have hcountR : (corners.card : ℝ) ≤ ∑ l ∈ L, (12 * ((R l).card : ℝ)) := by
    exact_mod_cast hcount
  rw [← Finset.sum_filter_add_sum_filter_not L
    (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ))] at hcountR
  have hrich : ∑ l ∈ L.filter (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ)),
      (12 * ((R l).card : ℝ)) ≤ 12 * richBases.card * S.card := by
    calc _ ≤ ∑ _l ∈ L.filter (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ)),
          (12 * (S.card : ℝ)) := Finset.sum_le_sum (fun l _ => by
            have : ((R l).card : ℝ) ≤ S.card := by exact_mod_cast hRS l
            linarith)
      _ = (L.filter (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ))).card * (12 * (S.card : ℝ)) :=
          by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 * richBases.card * S.card := by
          rw [show (L.filter (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ))).card =
            richBases.card from rfl]
          ring
  have hpoor : ∑ l ∈ L.filter (fun l => ¬ α * (S.card : ℝ) ≤ ((R l).card : ℝ)),
      (12 * ((R l).card : ℝ)) ≤ 12 * α * (S.card : ℝ) ^ 3 := by
    calc _ ≤ ∑ _l ∈ L.filter (fun l => ¬ α * (S.card : ℝ) ≤ ((R l).card : ℝ)),
          (12 * (α * S.card) : ℝ) := Finset.sum_le_sum (fun l hl => by
            have := (Finset.mem_filter.1 hl).2
            push_neg at this
            linarith)
      _ = (L.filter (fun l => ¬ α * (S.card : ℝ) ≤ ((R l).card : ℝ))).card *
          (12 * (α * S.card) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L.card : ℝ) * (12 * (α * S.card)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
            (by positivity)
      _ ≤ ((S.card : ℝ) ^ 2) * (12 * (α * S.card)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hLS) (by positivity)
      _ = 12 * α * (S.card : ℝ) ^ 3 := by ring
  linarith
