import OMAStatements.S_mo_20351

open OMA.S_mo_20351

theorem OMA.solution : type_of% @OMA.S_mo_20351.main := by
  intro E _ _ _ π hsurj
  obtain ⟨x, hx⟩ := hsurj (ContinuousMap.const (dualUnitBall E) (1 : ℝ))
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using congrArg (fun u : C(dualUnitBall E, ℝ) => u ⟨0, by simp [Metric.mem_closedBall]⟩) hx
  obtain ⟨g, hgnorm, hgx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
  have hfmem : StrongDual.toWeakDual (-g) ∈
      WeakDual.toStrongDual (𝕜 := ℝ) (E := E) ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    simp [Metric.mem_closedBall, hgnorm]
  let f : dualUnitBall E := ⟨StrongDual.toWeakDual (-g), hfmem⟩
  have hpi : π x f = 1 := by
    rw [hx]
    rfl
  have hj : canonicalEmbedding E x f = -‖x‖ := by
    change (-g) x = -‖x‖
    simp [hgx]
  have heval : ((π - canonicalEmbedding E) x) f = 1 + ‖x‖ := by
    change π x f - canonicalEmbedding E x f = 1 + ‖x‖
    rw [hpi, hj]
    ring
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 : 1 + ‖x‖ ≤ ‖(π - canonicalEmbedding E) x‖ := by
    calc 1 + ‖x‖ = ‖((π - canonicalEmbedding E) x) f‖ := by
          rw [heval, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖(π - canonicalEmbedding E) x‖ := ContinuousMap.norm_coe_le_norm _ f
  have h2 : ‖(π - canonicalEmbedding E) x‖ ≤ ‖π - canonicalEmbedding E‖ * ‖x‖ :=
    (π - canonicalEmbedding E).le_opNorm x
  nlinarith
