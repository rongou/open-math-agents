import OMAStatements.S_mo_47417

open OMA.S_mo_47417

theorem OMA.solution : type_of% @OMA.S_mo_47417.main := by
  refine ⟨fun t z => (z.1 + z.2 * t, z.2), fun t z => (z.1 * Real.exp t, z.2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_fst.comp contDiff_snd).add
      ((contDiff_snd.comp contDiff_snd).mul contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · exact ((contDiff_fst.comp contDiff_snd).mul (Real.contDiff_exp.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · intro z; simp
  · intro t u z; simp only [Prod.mk.injEq]; exact ⟨by ring, trivial⟩
  · intro z; simp
  · intro t u z; simp only [Prod.mk.injEq, Real.exp_add]; exact ⟨by ring, trivial⟩
  · intro t x s; simp
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    intro t x; simp
  · intro δ hδ
    refine ⟨δ / 2, ?_, ?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · positivity
    · rintro ⟨Ψ, hΨ⟩
      have h := congrArg Prod.fst (hΨ 1 0)
      simp at h
      linarith
