import OMAStatements.S_mo_378576

open OMA.S_mo_378576

theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  refine ⟨?_, fun p => 1 / (1 + p.1 ^ 2), ?_, ?_, ?_⟩
  · apply Topology.IsClosedEmbedding.isProperMap
    apply Function.LeftInverse.isClosedEmbedding
      (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => (r.1.1 - r.2.1, r.2))
    · intro q
      simp [OMA.S_mo_378576.translate]
    · fun_prop
    · unfold OMA.S_mo_378576.translate
      fun_prop
  · exact continuous_const.div (by fun_prop) (fun p => by positivity)
  · intro p
    positivity
  · rintro ⟨f, -, hinv, hmorse, hbd⟩
    have hzero : f = fun _ => 0 := by
      funext p
      by_contra hne
      have ha : 0 < |f p| := abs_pos.mpr hne
      have h := hbd (OMA.S_mo_378576.translate (|f p|⁻¹ - p.1) p)
      rw [hinv] at h
      simp only [OMA.S_mo_378576.translate, sub_add_cancel] at h
      rw [lt_div_iff₀ (by positivity)] at h
      generalize |f p| = a at h ha
      have hb : 0 < a⁻¹ := inv_pos.mpr ha
      have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
      nlinarith [mul_pos ha hb, sq_nonneg (a - 1), sq_nonneg (a⁻¹ - 1)]
    subst hzero
    have h := (hmorse (0, 0) (by simp) (0, 1)).mp (by simp)
    simp at h
