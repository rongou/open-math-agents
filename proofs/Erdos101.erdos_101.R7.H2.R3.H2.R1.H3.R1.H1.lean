import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1

open scoped Classical Finset

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R1.H1 := by
  intro ε hε
  set r := SimpleGraph.triangleRemovalBound ε with hr
  have hr0 : 0 < r := SimpleGraph.triangleRemovalBound_pos hε
  refine ⟨r / 2, by positivity, ⌈4 / r⌉₊ + 1, ?_⟩
  intro α β W T e hM hT hlin hdense
  have hn : (4 / r : ℝ) + 1 ≤ W.card := by
    have := Nat.le_ceil (4 / r)
    have h2 : ((⌈4 / r⌉₊ + 1 : ℕ) : ℝ) ≤ W.card := by exact_mod_cast hM
    push_cast at h2; linarith
  have h4r : 0 < 4 / r := by positivity
  have hnpos : (0 : ℝ) < W.card := by linarith
  have hrn : 4 ≤ r * W.card := by
    have : 4 / r ≤ W.card := by linarith
    rw [div_le_iff₀ hr0] at this; linarith
  let Ea : β → Finset W := fun a => (e a).subtype (· ∈ W)
  have hEa : ∀ a ∈ T, (Ea a).card = 4 := by
    intro a ha
    simp only [Ea, Finset.card_subtype]
    rw [Finset.filter_true_of_mem (fun x hx => (hT a ha).1 hx)]
    exact (hT a ha).2
  let G : SimpleGraph W :=
    { Adj := fun x y => x ≠ y ∧ ∃ a ∈ T, x.1 ∈ e a ∧ y.1 ∈ e a
      symm := ⟨by
        intro x y h
        obtain ⟨h, a, ha, hx, hy⟩ := h
        exact ⟨Ne.symm h, a, ha, hy, hx⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hclq : ∀ a ∈ T, ∀ t ⊆ Ea a, t.card = 3 → G.IsNClique 3 t := by
    intro a ha t ht hc
    refine ⟨?_, hc⟩
    intro x hx y hy hxy
    exact ⟨hxy, a, ha, Finset.mem_subtype.mp (ht hx), Finset.mem_subtype.mp (ht hy)⟩
  have hex : ∀ a ∈ T, ∃ t ⊆ Ea a, t.card = 3 := by
    intro a ha
    exact Finset.exists_subset_card_eq (by rw [hEa a ha]; norm_num)
  choose f hfsub hfcard using hex
  let tris : Finset (Finset W) := T.attach.image (fun a => f a.1 a.2)
  have key : ∀ a (ha : a ∈ T) b (hb : b ∈ T),
      ((f a ha : Set W) ∩ (f b hb : Set W)).Nontrivial → a = b := by
    intro a ha b hb ⟨x, hx, y, hy, hxy⟩
    have h1 := Finset.mem_subtype.mp (hfsub a ha hx.1)
    have h2 := Finset.mem_subtype.mp (hfsub a ha hy.1)
    have h3 := Finset.mem_subtype.mp (hfsub b hb hx.2)
    have h4 := Finset.mem_subtype.mp (hfsub b hb hy.2)
    exact hlin a ha b hb x.1 h1 y.1 h2 (fun h => hxy (Subtype.ext h)) h3 h4
  have htris_card : tris.card = T.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro a _ b _ hab
    apply Subtype.ext
    apply key a.1 a.2 b.1 b.2
    have hab' : f a.1 a.2 = f b.1 b.2 := hab
    rw [hab', Set.inter_self]
    have := hfcard b.1 b.2
    exact Finset.one_lt_card_iff_nontrivial.mp (by omega)
  have hsub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    exact SimpleGraph.mem_cliqueFinset_iff.mpr (hclq a.1 a.2 _ (hfsub a.1 a.2) (hfcard a.1 a.2))
  have hpd : (tris : Set (Finset W)).Pairwise fun x y => (x ∩ y : Set W).Subsingleton := by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    by_contra hns
    rw [Set.not_subsingleton_iff] at hns
    have hab : a = b := Subtype.ext (key a.1 a.2 b.1 b.2 hns)
    subst hab
    exact hxy rfl
  have hcardW : Fintype.card W = W.card := Fintype.card_coe W
  have far1 : G.FarFromTriangleFree ε := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris hsub hpd
    rw [htris_card, hcardW]; push_cast; exact hdense
  have far2 : G.FarFromTriangleFree ((T.card : ℝ) / (W.card : ℝ) ^ 2) := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris hsub hpd
    rw [htris_card, hcardW]; push_cast; rw [div_mul_cancel₀]; positivity
  have : Nonempty W := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hnpos)
    exact ⟨⟨x, hx⟩⟩
  have hhalf := far2.lt_half
  have hTle : (T.card : ℝ) ≤ (W.card : ℝ) ^ 2 / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hhalf; linarith
  have hcl := far1.le_card_cliqueFinset
  rw [hcardW] at hcl
  have hint : ((G.cliqueFinset 3).filter (fun t => ∃ a ∈ T, t ⊆ Ea a)).card ≤ 4 * T.card := by
    calc _ ≤ (T.biUnion (fun a => (Ea a).powersetCard 3)).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨h1, a, ha, hta⟩ := Finset.mem_filter.mp ht
          rw [Finset.mem_biUnion]
          refine ⟨a, ha, Finset.mem_powersetCard.mpr ⟨hta, ?_⟩⟩
          exact (SimpleGraph.mem_cliqueFinset_iff.mp h1).card_eq
      _ ≤ ∑ a ∈ T, ((Ea a).powersetCard 3).card := Finset.card_biUnion_le
      _ = ∑ a ∈ T, 4 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.card_powersetCard, hEa a ha]; rfl
      _ = 4 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := G.cliqueFinset 3) (fun t => ∃ a ∈ T, t ⊆ Ea a)
  let good := (G.cliqueFinset 3).filter (fun t => ¬ ∃ a ∈ T, t ⊆ Ea a)
  let P : α × α × α → Prop := fun v => ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧
            v.1 ≠ v.2.1 ∧ v.2.1 ≠ v.2.2 ∧ v.2.2 ≠ v.1 ∧
            v.1 ∈ e a ∧ v.2.1 ∈ e a ∧ v.2.1 ∈ e b ∧ v.2.2 ∈ e b ∧
            v.2.2 ∈ e d ∧ v.1 ∈ e d
  refine ⟨(W ×ˢ W ×ˢ W).filter P, ?_, fun v hv => (Finset.mem_filter.mp hv).2⟩
  have hsurj : good.image (fun t => t.map (Function.Embedding.subtype (· ∈ W))) ⊆
      ((W ×ˢ W ×ˢ W).filter P).image (fun v => ({v.1, v.2.1, v.2.2} : Finset α)) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hcl', hng⟩ := Finset.mem_filter.mp ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hcl')
    obtain ⟨nxy, a, ha, hxa, hya⟩ := hxy
    obtain ⟨nyz, b, hb, hyb, hzb⟩ := hyz
    obtain ⟨nxz, d, hd, hxd, hzd⟩ := hxz
    have inside : ∀ c ∈ T, x.1 ∈ e c → y.1 ∈ e c → z.1 ∈ e c → False := by
      intro c hc h1 h2 h3
      apply hng
      refine ⟨c, hc, ?_⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_subtype.mpr h1
      · exact Finset.mem_subtype.mpr h2
      · exact Finset.mem_subtype.mpr h3
    rw [Finset.mem_image]
    refine ⟨(x.1, y.1, z.1), Finset.mem_filter.mpr ⟨?_, a, ha, b, hb, d, hd, ?_, ?_, ?_,
      fun h => nxy (Subtype.ext h), fun h => nyz (Subtype.ext h),
      fun h => nxz (Subtype.ext h.symm), hxa, hya, hyb, hzb, hzd, hxd⟩, ?_⟩
    · simp [Finset.mem_product]
    · rintro rfl; exact inside a ha hxa hya hzb
    · rintro rfl; exact inside b hb hxd hyb hzb
    · rintro rfl; exact inside d hd hxd hya hzd
    · simp [Finset.map_insert]
  have hgood : good.card ≤ ((W ×ˢ W ×ˢ W).filter P).card := by
    calc good.card = (good.image (fun t => t.map (Function.Embedding.subtype (· ∈ W)))).card :=
          (Finset.card_image_of_injective _ (Finset.map_injective _)).symm
      _ ≤ _ := Finset.card_le_card hsurj
      _ ≤ _ := Finset.card_image_le
  have hgood' : (good.card : ℝ) ≤ ((W ×ˢ W ×ˢ W).filter P).card := by exact_mod_cast hgood
  have hsplit' : ((((G.cliqueFinset 3).filter (fun t => ∃ a ∈ T, t ⊆ Ea a)).card : ℕ) : ℝ)
      + (good.card : ℝ) = ((G.cliqueFinset 3).card : ℝ) := by exact_mod_cast hsplit
  have hint' : ((((G.cliqueFinset 3).filter (fun t => ∃ a ∈ T, t ⊆ Ea a)).card : ℕ) : ℝ)
      ≤ 4 * (T.card : ℝ) := by exact_mod_cast hint
  have hfin : r / 2 * (W.card : ℝ) ^ 3 ≤ r * (W.card : ℝ) ^ 3 - 2 * (W.card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (W.card : ℝ)) (sub_nonneg.mpr hrn)]
  linarith
