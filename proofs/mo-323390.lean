import OMAStatements.S_mo_323390

open OMA.S_mo_323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM ⟨u, v, huv⟩
  obtain ⟨u0, -, hu0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hM.continuousOn
  obtain ⟨v0, -, hv0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hM.continuousOn
  have hmax : ∀ x, M x ≤ M u0 := fun x => hu0 (Set.mem_univ x)
  have hmin : ∀ x, M v0 ≤ M x := fun x => hv0 (Set.mem_univ x)
  have hlt : M v0 < M u0 := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact lt_of_le_of_lt (hmin u) (lt_of_lt_of_le h (hmax v))
    · exact lt_of_le_of_lt (hmin v) (lt_of_lt_of_le h (hmax u))
  obtain ⟨s, hs⟩ := Circle.exp_surjective u0
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective v0
  have htmem := toIcoMod_mem_Ico Real.two_pi_pos s t0
  set t := toIcoMod Real.two_pi_pos s t0 with htdef
  have ht : Circle.exp t = v0 := by
    rw [← ht0]
    refine Circle.exp_eq_exp.mpr ⟨-(toIcoDiv Real.two_pi_pos s t0), ?_⟩
    rw [htdef, toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  set f : ℝ → ℝ := fun θ => M (Circle.exp θ) with hfdef
  have hf : Continuous f := hM.comp Circle.exp.continuous
  have hfs : f s = M u0 := by simp [f, hs]
  have hft : f t = M v0 := by simp [f, ht]
  have hfs2 : f (s + 2 * Real.pi) = M u0 := by
    simp only [f]
    rw [Circle.periodic_exp s, hs]
  have hst : s < t := by
    refine lt_of_le_of_ne htmem.1 (fun h => ?_)
    have : f s = f t := by rw [h]
    rw [hfs, hft] at this
    exact absurd this hlt.ne'
  have ht2 : t < s + 2 * Real.pi := htmem.2
  have hsub : Set.Ioo (M v0) (M u0) ⊆ {p | IsDoublePoint M p} := by
    rintro p ⟨hp1, hp2⟩
    have hm1 : p ∈ Set.Icc (f t) (f s) := by rw [hft, hfs]; exact ⟨hp1.le, hp2.le⟩
    have hm2 : p ∈ Set.Icc (f t) (f (s + 2 * Real.pi)) := by rw [hft, hfs2]; exact ⟨hp1.le, hp2.le⟩
    obtain ⟨θ1, hθ1, hf1⟩ := intermediate_value_Icc' hst.le hf.continuousOn hm1
    obtain ⟨θ2, hθ2, hf2⟩ := intermediate_value_Icc ht2.le hf.continuousOn hm2
    have h1t : θ1 < t := by
      refine lt_of_le_of_ne hθ1.2 (fun h => ?_)
      rw [h, hft] at hf1
      exact absurd hf1 hp1.ne
    have h2t : t < θ2 := by
      refine lt_of_le_of_ne hθ2.1 (fun h => ?_)
      rw [← h, hft] at hf2
      exact absurd hf2 hp1.ne
    have h2e : θ2 < s + 2 * Real.pi := by
      refine lt_of_le_of_ne hθ2.2 (fun h => ?_)
      rw [h, hfs2] at hf2
      exact absurd hf2 hp2.ne'
    refine ⟨Circle.exp θ1, Circle.exp θ2, ?_, hf1, hf2⟩
    intro heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
    have hpi := Real.pi_pos
    have hneg : (m : ℝ) < 0 := by
      by_contra hc
      push_neg at hc
      nlinarith [hθ1.1]
    have hgt : (-1 : ℝ) < m := by
      by_contra hc
      push_neg at hc
      nlinarith [hθ1.1]
    have a1 : m < 0 := by exact_mod_cast hneg
    have a2 : -1 < m := by exact_mod_cast hgt
    omega
  exact (Set.Ioo_infinite hlt).mono hsub
