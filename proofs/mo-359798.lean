import OMAStatements.S_mo_359798

private lemma upperHalfPlane_isOpen : IsOpen OMA.S_mo_359798.upperHalfPlane := by
  exact isOpen_lt continuous_const Complex.continuous_im

private lemma upperHalfPlane_convex : Convex ℝ OMA.S_mo_359798.upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [OMA.S_mo_359798.upperHalfPlane, Set.mem_setOf_eq] at hx hy ⊢
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy
  · have h1 : 0 < a * x.im := mul_pos ha' hx
    have h2 : 0 ≤ b * y.im := mul_nonneg hb (le_of_lt hy)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_359798.main := by
  intro m m₁ m₂ S₁ S₂ a b hab hdisj hdiff hdecomp
  have hopen : IsOpen OMA.S_mo_359798.upperHalfPlane := upperHalfPlane_isOpen
  have hpreconn : IsPreconnected OMA.S_mo_359798.upperHalfPlane :=
    upperHalfPlane_convex.isPreconnected
  have hanal : AnalyticOnNhd ℂ m OMA.S_mo_359798.upperHalfPlane :=
    hdiff.analyticOnNhd hopen
  let z₀ : ℂ := ⟨(a + b) / 2, 1⟩
  have hz₀_mem : z₀ ∈ OMA.S_mo_359798.upperHalfPlane := by
    simp [OMA.S_mo_359798.upperHalfPlane, z₀]
  let V : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < z.im}
  have hV_open : IsOpen V := by
    refine IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re) ?_
    exact IsOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
      (isOpen_lt continuous_const Complex.continuous_im)
  have hz₀_V : z₀ ∈ V := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [z₀]; linarith
    · simp only [z₀]; linarith
    · simp [z₀]
  have hev : m =ᶠ[nhds z₀] 0 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hz₀_V, ?_⟩
    intro z hz
    have hzU : z ∈ OMA.S_mo_359798.upperHalfPlane := hz.2.2
    have hzIoo : z.re ∈ Set.Ioo a b := ⟨hz.1, hz.2.1⟩
    have hnot : z.re ∉ S₁ ∪ S₂ := Set.disjoint_left.mp hdisj hzIoo
    have hnot1 : z.re ∉ S₁ := fun h => hnot (Or.inl h)
    have hnot2 : z.re ∉ S₂ := fun h => hnot (Or.inr h)
    rw [hdecomp z hzU, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    simp
  exact hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpreconn hz₀_mem hev
