import OMAStatements.S_mo_34741

theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let a : TopologicalSpace.Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩
  let b : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
  have hab : a ⊓ b = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    change x < 0 at h1
    change 0 < x at h2
    linarith
  have htop : aᶜ ⊔ bᶜ = ⊤ := by
    have h0 := h (TopologicalSpace.Opens ℝ) a b
    rwa [hab, compl_bot, top_himp] at h0
  have hmem : (0 : ℝ) ∈ (aᶜ ⊔ bᶜ : TopologicalSpace.Opens ℝ) := by
    rw [htop]
    trivial
  rcases hmem with ha | hb
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp aᶜ.isOpen 0 ha
    have h1 : -(ε / 2) ∈ aᶜ := hball (by simp [Metric.mem_ball, Real.dist_eq, abs_of_pos hε]; linarith)
    have h2 : -(ε / 2) ∈ a := by change -(ε / 2) < 0; linarith
    have hbot : -(ε / 2) ∈ (a ⊓ aᶜ : TopologicalSpace.Opens ℝ) := ⟨h2, h1⟩
    rw [inf_compl_eq_bot] at hbot
    exact hbot
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp bᶜ.isOpen 0 hb
    have h1 : ε / 2 ∈ bᶜ := hball (by simp [Metric.mem_ball, Real.dist_eq, abs_of_pos hε]; linarith)
    have h2 : ε / 2 ∈ b := by change 0 < ε / 2; linarith
    have hbot : ε / 2 ∈ (b ⊓ bᶜ : TopologicalSpace.Opens ℝ) := ⟨h2, h1⟩
    rw [inf_compl_eq_bot] at hbot
    exact hbot
