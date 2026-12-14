import OMAStatements.S_mo_372602

open OMA.S_mo_372602

theorem OMA.solution : type_of% @OMA.S_mo_372602.main := by
  refine ⟨fun p => p.2, fun t p => (p.1 + t, p.2), fun p => (p.1 + 1, p.2),
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp
  · intro s t p
    ext
    · simp only
      ring
    · rfl
  · intro t
    exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  · intro t p
    refine ⟨(1, 0), ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => p.1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add p.1
      exact h1.prodMk (hasDerivAt_const t p.2)
    · intro v
      have hd : fderiv ℝ (fun q : ℝ × ℝ => q.2) (p.1 + t, p.2)
          = ContinuousLinearMap.snd ℝ ℝ ℝ := fderiv_snd
      rw [hd]
      simp
  · intro p n hn h
    have key : ∀ m : ℕ, (fun q : ℝ × ℝ => (q.1 + 1, q.2))^[m] p = (p.1 + m, p.2) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        ext
        · simp only
          push_cast
          ring
        · rfl
    rw [key] at h
    have h2 := congrArg Prod.fst h
    simp only [add_eq_left, Nat.cast_eq_zero] at h2
    omega
