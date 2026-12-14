import OMAStatements.S_mo_360367

theorem OMA.solution : type_of% @OMA.S_mo_360367.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨contDiff_const, fun _ _ => rfl⟩
  · rintro u v ⟨hu_cd, hu_z⟩ ⟨hv_cd, hv_z⟩
    refine ⟨hu_cd.add hv_cd, fun p hp => ?_⟩
    simp [hu_z p hp, hv_z p hp]
  · rintro h v hh ⟨hv_cd, hv_z⟩
    refine ⟨hh.smul hv_cd, fun p hp => ?_⟩
    simp [hv_z p hp]
  · intro p hp
    ext w
    constructor
    · rintro ⟨v, ⟨_, hv_z⟩, rfl⟩
      exact hv_z p hp
    · intro hw
      refine ⟨fun _ => (w.1, 0), ⟨contDiff_const, fun _ _ => rfl⟩, ?_⟩
      exact Prod.ext rfl hw.symm
  · intro p hp
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    let b : ContDiffBump p.1 := ⟨p.1 / 2, p.1, by linarith, by linarith⟩
    refine ⟨fun q => (w.1, w.2 * b q.1), ⟨?_, ?_⟩, ?_⟩
    · exact contDiff_const.prodMk (contDiff_const.mul (b.contDiff.comp contDiff_fst))
    · intro q hq
      have hdist : p.1 ≤ dist q.1 p.1 := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      have hbz : b q.1 = 0 := b.zero_of_le_dist hdist
      simp [hbz]
    · have hb1 : b p.1 = 1 := b.one_of_mem_closedBall (by simp [b]; linarith)
      ext
      · rfl
      · simp [hb1]
