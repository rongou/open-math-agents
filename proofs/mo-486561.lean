import OMAStatements.S_mo_486561
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory

theorem OMA.x190w8_prod_eq {S : Type} [MeasurableSpace S] (P Q : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : (P.prod Q) {p : S × S | p.1 ≠ p.2} = 0) : P = Q := by
  ext A hA
  have h1 : P A * Q Aᶜ = 0 := by
    rw [← Measure.prod_prod]
    refine measure_mono_null (fun p hp => ?_) h
    simp only [Set.mem_prod, Set.mem_compl_iff] at hp
    simp only [Set.mem_ofPred_eq]
    intro e; exact hp.2 (e ▸ hp.1)
  have h2 : P Aᶜ * Q A = 0 := by
    rw [← Measure.prod_prod]
    refine measure_mono_null (fun p hp => ?_) h
    simp only [Set.mem_prod, Set.mem_compl_iff] at hp
    simp only [Set.mem_ofPred_eq]
    intro e; exact hp.1 (e ▸ hp.2)
  rcases mul_eq_zero.1 h1 with h | h
  · have hc : P Aᶜ ≠ 0 := by rw [(prob_compl_eq_one_iff hA).2 h]; exact one_ne_zero
    rcases mul_eq_zero.1 h2 with h' | h'
    · exact absurd h' hc
    · rw [h, h']
  · have hq : Q A = 1 := (prob_compl_eq_zero_iff hA).1 h
    rcases mul_eq_zero.1 h2 with h' | h'
    · rw [hq, (prob_compl_eq_zero_iff hA).1 h']
    · rw [hq] at h'; exact absurd h' one_ne_zero

theorem OMA.x190w8_atom {S : Type} [MeasurableSpace S] [MeasurableEq S] (P : Measure S)
    [IsProbabilityMeasure P]
    (h : (P.prod P) {p : S × S | p.1 ≠ p.2} = 0) : ∃ x, ∀ᵐ y ∂P, y = x := by
  have h1 : ∀ᵐ p ∂(P.prod P), p.1 = p.2 := by
    rw [ae_iff]; simpa using h
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  exact ⟨x, hx.mono fun y hy => hy.symm⟩

theorem OMA.x190w8_dirac {S : Type} [MeasurableSpace S] [MeasurableEq S] (P : Measure S)
    [IsProbabilityMeasure P] (x : S) (h : ∀ᵐ y ∂P, y = x) : P = Measure.dirac x := by
  have h0 : P {y | ¬ y = x} = 0 := ae_iff.1 h
  ext A hA
  rw [Measure.dirac_apply' _ hA]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    refine (prob_compl_eq_zero_iff hA).1 (measure_mono_null (fun y hy => ?_) h0)
    intro e; exact hy (e ▸ hx)
  · rw [Set.indicator_of_notMem hx]
    refine measure_mono_null (fun y hy => ?_) h0
    intro e; exact hx (e ▸ hy)

theorem OMA.x190w8_ae {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    (ν : Measure W) [SFinite ν] (κ : Kernel W S) [IsSFiniteKernel κ] {s : Set (W × S)}
    (hs : MeasurableSet s) (h : (ν ⊗ₘ κ) s = 0) : ∀ᵐ w ∂ν, κ w (Prod.mk w ⁻¹' s) = 0 := by
  rw [Measure.compProd_apply hs] at h
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)).1 h

theorem OMA.x190w8_p1 {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    (μ₁ μ₂ : Measure (W × S)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hf : μ₁.fst = μ₂.fst)
    (h0 : (μ₁.fst ⊗ₘ Kernel.prod μ₁.condKernel μ₂.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) : μ₁ = μ₂ := by
  have hs : MeasurableSet {p : W × (S × S) | p.2.1 ≠ p.2.2} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).compl
  have hae := OMA.x190w8_ae _ _ hs h0
  have hk : μ₁.condKernel =ᵐ[μ₁.fst] μ₂.condKernel := by
    filter_upwards [hae] with w hw
    rw [Kernel.prod_apply] at hw
    exact OMA.x190w8_prod_eq _ _ hw
  calc μ₁ = μ₁.fst ⊗ₘ μ₁.condKernel := (μ₁.disintegrate μ₁.condKernel).symm
    _ = μ₁.fst ⊗ₘ μ₂.condKernel := Measure.compProd_congr hk
    _ = μ₂.fst ⊗ₘ μ₂.condKernel := by rw [hf]
    _ = μ₂ := μ₂.disintegrate μ₂.condKernel

theorem OMA.x190w8_p2 {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    (μ : Measure (W × S)) [IsProbabilityMeasure μ]
    (h0 : (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
      ∃ F : W → S, Measurable F ∧
        μ {p : W × S | p.2 ≠ F p.1} = 0 ∧
        μ = μ.fst.map (fun w => (w, F w)) ∧
        (∀ F' : W → S, Measurable F' →
          μ = μ.fst.map (fun w => (w, F' w)) → F' =ᵐ[μ.fst] F) := by
  have hs : MeasurableSet {p : W × (S × S) | p.2.1 ≠ p.2.2} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).compl
  have hae := OMA.x190w8_ae _ _ hs h0
  have he := measurableEmbedding_embeddingReal S
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let T : S → ENNReal := fun s => ENNReal.ofReal (Real.exp (embeddingReal S s))
  have hT : Measurable T :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp he.measurable)
  let F : W → S := fun w => g (Real.log (∫⁻ y, T y ∂(μ.condKernel w)).toReal)
  have hF : Measurable F :=
    hg.comp (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hT.lintegral_kernel))
  have hval : ∀ w x, (∀ᵐ y ∂(μ.condKernel w), y = x) → F w = x := by
    intro w x hx
    have hl : ∫⁻ y, T y ∂(μ.condKernel w) = T x := by
      rw [lintegral_congr_ae (g := fun _ => T x) (hx.mono fun y hy => by simp only [hy]), lintegral_const, measure_univ,
        mul_one]
    simp only [F, hl, T]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    exact congrFun hge x
  have hgood : ∀ᵐ w ∂μ.fst, ∀ᵐ y ∂(μ.condKernel w), y = F w := by
    filter_upwards [hae] with w hw
    rw [Kernel.prod_apply] at hw
    obtain ⟨x, hx⟩ := OMA.x190w8_atom _ hw
    rw [hval w x hx]; exact hx
  have hmeas : MeasurableSet {p : W × S | p.2 ≠ F p.1} :=
    (measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)).compl
  have ha : μ {p : W × S | p.2 ≠ F p.1} = 0 := by
    have key : (μ.fst ⊗ₘ μ.condKernel) {p : W × S | p.2 ≠ F p.1} = 0 := by
      rw [Measure.compProd_apply hmeas]
      rw [lintegral_congr_ae (g := fun _ => 0)]
      · simp
      filter_upwards [hgood] with w hw
      exact ae_iff.1 hw
    rwa [μ.disintegrate μ.condKernel] at key
  have hb : μ = μ.fst.map (fun w => (w, F w)) := by
    rw [← Measure.compProd_deterministic hF]
    calc μ = μ.fst ⊗ₘ μ.condKernel := (μ.disintegrate μ.condKernel).symm
      _ = _ := by
        refine Measure.compProd_congr ?_
        filter_upwards [hgood] with w hw
        rw [Kernel.deterministic_apply]
        exact OMA.x190w8_dirac _ _ hw
  refine ⟨F, hF, ha, hb, fun F' hF' hμ' => ?_⟩
  rw [hμ', Measure.map_apply (by fun_prop) hmeas] at ha
  exact ae_iff.2 (by simpa using ha)

theorem OMA.solution : type_of% @OMA.S_mo_486561.main := by
  refine ⟨fun μ₁ μ₂ _ _ hf h0 => OMA.x190w8_p1 μ₁ μ₂ hf h0, fun μ _ h0 => OMA.x190w8_p2 μ h0, ?_⟩
  intro W E _ _ _ _ _ _ _ μ _ h0
  obtain ⟨F, hF, ha, hb, -⟩ := OMA.x190w8_p2 μ h0
  exact ⟨F, hF, ha, hb⟩
