import OMAStatements.S_mo_179113

open OMA.S_mo_179113 Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_179113.main := by
  intro E B _ _ _ _ g hg he a b ha hb hn
  constructor
  · rintro ⟨F, hF, hEmb, hBase, hZero, hOne⟩ x
    let d : ℝ → ℝ := fun t => (F (t, (x, 1))).2 - (F (t, (x, 0))).2
    have hd : Continuous d := by
      dsimp [d]
      have hc := hF.continuous
      fun_prop
    have h0 : d 0 = a x := by simp [d, hZero]
    have h1 : d 1 = b x := by simp [d, hOne]
    have hnz : ∀ t ∈ Icc (0 : ℝ) 1, d t ≠ 0 := by
      intro t ht hz
      have hs : (F (t, (x, 1))).2 = (F (t, (x, 0))).2 := sub_eq_zero.mp hz
      have hp : F (t, (x, 1)) = F (t, (x, 0)) :=
        Prod.ext (by rw [hBase t ht, hBase t ht]) hs
      have hh := congrArg Prod.snd ((hEmb t ht).injective hp)
      norm_num at hh
    rw [mul_pos_iff]
    by_contra hbad
    push_neg at hbad
    rcases le_or_gt (a x) 0 with hax | hax
    · have han : a x < 0 := lt_of_le_of_ne hax (hn x).1
      have hbx : 0 ≤ b x := hbad.2 han
      have hz : 0 ∈ Icc (d 0) (d 1) := by rw [h0, h1]; exact ⟨hax, hbx⟩
      obtain ⟨t, ht, hh⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hd.continuousOn hz
      exact hnz t ht hh
    · have hbx : b x ≤ 0 := hbad.1 hax
      have hz : 0 ∈ Icc (d 1) (d 0) := by rw [h0, h1]; exact ⟨hbx, hax.le⟩
      obtain ⟨t, ht, hh⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd.continuousOn hz
      exact hnz t ht hh
  · intro hab
    let m : ℝ → E → ℝ := fun t x => (1 - t) * a x + t * b x
    have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) : m t x ≠ 0 := by
      have hT := ht.1
      have hU := ht.2
      rcases mul_pos_iff.mp (hab x) with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · by_cases hz : t = 0
        · simpa [m, hz] using hA.ne'
        · have hP := mul_pos (lt_of_le_of_ne hT (Ne.symm hz)) hB
          have hQ := mul_nonneg (sub_nonneg.mpr hU) hA.le
          exact ne_of_gt (add_pos_of_nonneg_of_pos hQ hP)
      · by_cases hz : t = 0
        · simpa [m, hz] using hA.ne
        · have hP := mul_neg_of_pos_of_neg (lt_of_le_of_ne hT (Ne.symm hz)) hB
          have hQ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hU) hA.le
          exact ne_of_lt (add_neg_of_nonpos_of_neg hQ hP)
    let F : ℝ × (E × ℝ) → B × ℝ :=
      fun p => (g (p.1, p.2.1), m p.1 p.2.1 * p.2.2)
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [F, m]
      fun_prop
    · intro t ht
      have hmc : Continuous (m t) := by
        dsimp [m]
        have hac := ha.continuous
        have hbc := hb.continuous
        fun_prop
      let e : (E × ℝ) ≃ₜ (E × ℝ) :=
        { toFun := fun p => (p.1, m t p.1 * p.2)
          invFun := fun p => (p.1, p.2 / m t p.1)
          left_inv := by
            intro p
            apply Prod.ext
            · rfl
            · dsimp
              field_simp [hm t ht p.1]
          right_inv := by
            intro p
            apply Prod.ext
            · rfl
            · dsimp
              field_simp [hm t ht p.1]
          continuous_toFun := by fun_prop
          continuous_invFun := by
            apply continuous_fst.prodMk
            exact continuous_snd.div (hmc.comp continuous_fst) (fun p => hm t ht p.1) }
      exact ((he t ht).prodMap (IsOpenEmbedding.id (X := ℝ))).comp e.isOpenEmbedding
    · intros
      rfl
    · intro v
      simp [F, m]
    · intro v
      simp [F, m]
