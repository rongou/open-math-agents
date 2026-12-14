import OMAStatements.S_mo_172606

theorem OMA.solution : type_of% @OMA.S_mo_172606.main := by
  intro G φ hGopen hGcomp hφcont _hmaps hfront K hKcomp hKsub
  have hEq : G ∩ φ ⁻¹' K = closure G ∩ φ ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨hzG, hzK⟩
      exact ⟨subset_closure hzG, hzK⟩
    · rintro ⟨hzCl, hzK⟩
      refine ⟨?_, hzK⟩
      by_contra hzNotG
      have hzFront : z ∈ frontier G := ⟨hzCl, fun hzInt => hzNotG (interior_subset hzInt)⟩
      have hnorm : ‖φ z‖ = 1 := hfront z hzFront
      have hlt : ‖φ z‖ < 1 := by
        have hmem : φ z ∈ Metric.ball (0 : ℂ) 1 := hKsub hzK
        simpa [Metric.mem_ball, dist_zero_right] using hmem
      linarith
  rw [hEq]
  exact hGcomp.of_isClosed_subset
    (hφcont.preimage_isClosed_of_isClosed isClosed_closure hKcomp.isClosed)
    Set.inter_subset_left
