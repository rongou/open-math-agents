import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R3

/-! Greedy selection of points with distinct witnesses in each pencil. -/

private lemma extract_points (A B : ℂ → Finset ℂ) (S : Finset ℂ)
    (h : ∀ x ∈ S, x ∈ A x ∧ x ∈ B x ∧ (A x).card = 4 ∧ (B x).card = 4) :
    ∃ W ⊆ S, S.card ≤ 8 * W.card ∧
      Set.InjOn A (W : Set ℂ) ∧ Set.InjOn B (W : Set ℂ) := by
  classical
  by_cases he : S = ∅
  · subst S
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let U := A x ∪ B x
  let T := S \ U
  have hxU : x ∈ U := Finset.mem_union_left _ (h x hx).1
  have hT : T ⊆ S := Finset.sdiff_subset
  have hxT : x ∉ T := fun ht => (Finset.mem_sdiff.mp ht).2 hxU
  have hlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hT, fun e => hxT (e ▸ hx)⟩)
  obtain ⟨W, hw, hc, ha, hb⟩ := extract_points A B T (fun y hy => h y (hT hy))
  have hxW : x ∉ W := fun hh => hxT (hw hh)
  have hbound : U.card ≤ 8 := by
    calc
      U.card ≤ (A x).card + (B x).card := Finset.card_union_le _ _
      _ = 8 := by rw [(h x hx).2.2.1, (h x hx).2.2.2]
  have hcover : S ⊆ T ∪ U := by
    intro y hy
    by_cases hu : y ∈ U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hu⟩)
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le T U)
  refine ⟨insert x W, Finset.insert_subset hx (hw.trans hT), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxW]
    omega
  · rw [Finset.coe_insert, Set.injOn_insert hxW]
    refine ⟨ha, ?_⟩
    rintro ⟨y, hy, e⟩
    apply (Finset.mem_sdiff.mp (hw hy)).2
    exact Finset.mem_union_left _ (e ▸ (h y (hT (hw hy))).1)
  · rw [Finset.coe_insert, Set.injOn_insert hxW]
    refine ⟨hb, ?_⟩
    rintro ⟨y, hy, e⟩
    apply (Finset.mem_sdiff.mp (hw hy)).2
    exact Finset.mem_union_right _ (e ▸ (h y (hT (hw hy))).2.1)
termination_by S.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R3.H1 := by
  classical
  intro η Z Q hcard hcount
  let S := Z.filter (fun w => ∃ F ∈ Q, ∃ G ∈ Q,
    F ≠ G ∧ (0 : ℂ) ∈ F ∧ w ∈ F ∧ (1 : ℂ) ∈ G ∧ w ∈ G)
  have witnesses : ∀ w ∈ S, ∃ F G : Finset ℂ, F ∈ Q ∧ G ∈ Q ∧
      F ≠ G ∧ 0 ∈ F ∧ w ∈ F ∧ 1 ∈ G ∧ w ∈ G := by
    intro w hw
    obtain ⟨F, hf, G, hg, hp⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨F, G, hf, hg, hp⟩
  choose! A B hab using witnesses
  obtain ⟨W, hw, hc, ha, hb⟩ := extract_points A B S (by
    intro x hx
    obtain ⟨hf, hg, _, _, hxf, _, hxg⟩ := hab x hx
    exact ⟨hxf, hxg, hcard _ hf, hcard _ hg⟩)
  refine ⟨W, A, B, hw.trans (Finset.filter_subset _ _), ?_, ha, hb, fun x hx => hab x (hw hx)⟩
  exact hcount.trans (by exact_mod_cast hc)
