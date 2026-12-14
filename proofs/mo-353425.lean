import OMAStatements.S_mo_353425

theorem OMA.solution : type_of% @OMA.S_mo_353425.main := by
  intro n X Y h
  wlog hlt : Module.finrank ℝ X < Module.finrank ℝ Y generalizing X Y
  · rw [Metric.hausdorffEDist_comm]
    exact this Y X h.symm (by omega)
  have : Nontrivial (Y ⊓ Xᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by
      have := Submodule.finrank_sup_add_finrank_inf_eq Y Xᗮ
      have := Submodule.finrank_add_finrank_orthogonal X
      have := Submodule.finrank_le (Y ⊔ Xᗮ)
      omega)
  obtain ⟨u, hu⟩ := exists_norm_eq
    (Y ⊓ Xᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (c := 1) zero_le_one
  have hmem : (u : EuclideanSpace ℝ (Fin n)) ∈ (Y : Set _) ∩ Metric.sphere 0 1 :=
    ⟨u.property.1, by simpa using hu⟩
  rw [Metric.hausdorffEDist_comm]
  refine lt_of_lt_of_le (b := ENNReal.ofReal (5 / 4)) ?_
    ((Metric.le_infEDist.mpr ?_).trans (Metric.infEDist_le_hausdorffEDist_of_mem hmem))
  · simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 5 / 4)).mpr
        (by norm_num : (1 : ℝ) < 5 / 4)
  · intro x hx
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have hu' : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := hu
    have hx' : ‖x‖ = 1 := by simpa using hx.2
    have hs : ‖(u : EuclideanSpace ℝ (Fin n)) - x‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, Submodule.inner_left_of_mem_orthogonal hx.1 u.property.2, hu', hx']
      norm_num
    nlinarith [norm_nonneg ((u : EuclideanSpace ℝ (Fin n)) - x)]
