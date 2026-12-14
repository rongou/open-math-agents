import OMAReductions.R_erdos_132_R3

theorem OMA.solution : OMA.R_erdos_132_R3.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, tendsto_natCast_atTop_atTop.comp ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [h2 M] with n hn
  unfold OMA.S_erdos_132.minRareCount
  apply le_csInf
  · haveI : Infinite (EuclideanSpace ℝ (Fin 2)) :=
      Infinite.of_injective (fun t : ℝ => EuclideanSpace.single (0 : Fin 2) t) (fun a b h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
        simpa using this)
    obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
    exact ⟨_, A, hA, rfl⟩
  · rintro k ⟨A, hA, rfl⟩
    exact hn A hA
