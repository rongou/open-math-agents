import OMAStatements.S_mo_224745

private lemma periodic_exists_Icc {V : Type} [TopologicalSpace V] [Zero V]
    (ξ : OMA.S_mo_224745.Loop V) (t : ℝ) (ht : ξ.toFun t ≠ 0) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ξ.toFun s ≠ 0 := by
  have hper_int : ∀ (n : ℤ) (x : ℝ), ξ.toFun (x + n) = ξ.toFun x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      push_cast at ih ⊢
      rw [← add_assoc, ξ.periodic, ih]
    | pred k ih =>
      intro x
      push_cast at ih ⊢
      have h1 : x + (-(k : ℝ) - 1) + 1 = x + -(k : ℝ) := by ring
      rw [← ξ.periodic (x + (-(k : ℝ) - 1)), h1]
      exact ih x
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩, ?_⟩
  have hEq : ξ.toFun (Int.fract t) = ξ.toFun t := by
    have := hper_int ⌊t⌋ (Int.fract t)
    rw [Int.fract_add_floor] at this
    exact this.symm
  rw [hEq]
  exact ht

theorem OMA.solution : type_of% @OMA.S_mo_224745.main := by
  intro V _ _ _ ω J halt hJinv hpos
  have hpos_loop :
      ∀ ξ : OMA.S_mo_224745.Loop V, (∃ t, ξ.toFun t ≠ 0) →
        0 < OMA.S_mo_224745.loopForm ω ξ (OMA.S_mo_224745.loopMap J ξ) := by
    intro ξ ⟨t, ht⟩
    obtain ⟨s, hs, hξs⟩ := periodic_exists_Icc ξ t ht
    unfold OMA.S_mo_224745.loopForm OMA.S_mo_224745.loopMap
    dsimp only
    have hcont : Continuous (fun x => ω (ξ.toFun x) (J (ξ.toFun x))) :=
      ω.continuous₂.comp (ξ.continuous_toFun.prodMk (J.continuous.comp ξ.continuous_toFun))
    have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ω (ξ.toFun x) (J (ξ.toFun x)) := by
      intro x _
      by_cases hx : ξ.toFun x = 0
      · simp [hx]
      · exact le_of_lt (hpos _ hx)
    exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      hcont.continuousOn hnonneg ⟨s, hs, hpos _ hξs⟩
  refine ⟨?_, ?_, ?_, hpos_loop, ?_⟩
  · intro t₀
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let ξ : OMA.S_mo_224745.Loop V := {
      toFun := fun t => (Real.sin (Real.pi * (t - t₀))) ^ 2 • v₀
      continuous_toFun := by fun_prop
      periodic := fun t => by
        have h1 : Real.pi * (t + 1 - t₀) = Real.pi * (t - t₀) + Real.pi := by ring
        rw [h1, Real.sin_add_pi, neg_sq]
    }
    refine ⟨ξ, ⟨t₀ + 1 / 2, ?_⟩, ?_⟩
    · simp only [ξ]
      have h1 : Real.pi * (t₀ + 1 / 2 - t₀) = Real.pi / 2 := by ring
      rw [h1, Real.sin_pi_div_two]
      simpa using hv₀
    · intro η
      unfold OMA.S_mo_224745.evalPullback
      simp [ξ]
  · intro ξ
    unfold OMA.S_mo_224745.loopForm
    simp [halt]
  · intro ξ η
    unfold OMA.S_mo_224745.loopForm OMA.S_mo_224745.loopMap
    simp [hJinv]
  · intro ξ hξ
    exact ⟨OMA.S_mo_224745.loopMap J ξ, ne_of_gt (hpos_loop ξ hξ)⟩
