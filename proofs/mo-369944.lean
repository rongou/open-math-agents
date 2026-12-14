import OMAStatements.S_mo_369944

theorem OMA.solution : type_of% @OMA.S_mo_369944.main := by
  let f : C(unitInterval, ℝ) := ⟨(↑), continuous_subtype_val⟩
  let Φ : C(unitInterval, ℝ) →L[ℝ] ℝ :=
    (4 : ℝ) • ContinuousMap.evalCLM ℝ ⟨1/2, by norm_num, by norm_num⟩ - ContinuousMap.evalCLM ℝ 1
  have hΦf : Φ f = 1 := by norm_num [Φ, f]
  have hΦg : Φ (f * f) = 0 := by norm_num [Φ, f]
  refine ⟨unitInterval, inferInstance, inferInstance, Submodule.span ℝ {f, f * f},
    Φ.comp (Submodule.subtypeL _), ?_, ?_⟩
  · rintro ⟨h, hh⟩ hpos
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hh
    have hs : Set.Ioo (0:ℝ) 1 ⊆ {x | 0 ≤ a+b*x} := fun x hx =>
      (mul_nonneg_iff_of_pos_right hx.1).mp (by
        have hp := hpos ⟨x, hx.1.le, hx.2.le⟩
        simp [f] at hp; nlinarith)
    simpa [hΦf, hΦg] using closure_minimal hs (isClosed_le continuous_const (by fun_prop))
      (by norm_num [closure_Ioo] : (0:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1))
  · rintro ⟨E, hE, hext⟩
    have hf := hext ⟨f, Submodule.subset_span (by simp)⟩
    have hg := hext ⟨f * f, Submodule.subset_span (by simp)⟩
    simp [hΦf, hΦg] at hf hg
    have key (t : ℝ) := hE (1 - (2 * t) • f + (t ^ 2) • (f * f)) fun x => by
      simp [f]; nlinarith [sq_nonneg (1 - t * (x : ℝ))]
    have h0 := key 0
    have h1 := key (E 1 + 1)
    simp [hf, hg] at h0 h1
    nlinarith
