import OMAStatements.S_mo_466697

open MeasureTheory Set
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  set ν := volume.restrict (Ioc (0:ℝ) T) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hu0 : u 0 = u₀ := by
    rw [hu 0 ⟨le_refl _, hT.le⟩]; simp
  have hI : ∫ s in Ioc 0 T, ‖v s‖ ^ 2 = 0 := by
    have h := energy 0 ⟨le_refl _, hT.le⟩
    rw [hu0] at h
    have : 0 ≤ ∫ s in Ioc 0 T, ‖v s‖ ^ 2 := integral_nonneg (fun _ => by positivity)
    linarith
  have hint : Integrable (fun s => ‖v s‖ ^ 2) ν := by
    have := hv.integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  have hvae : ∀ᵐ t ∂ν, v t = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint).mp hI
    filter_upwards [this] with t ht
    simpa using ht
  have hut : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t ht
    rw [hu t ht]
    have : ∫ s in Ioc 0 t, v s = 0 := by
      apply integral_eq_zero_of_ae
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hvae
    rw [this, add_zero]
  refine ⟨hvae, hut, ?_⟩
  intro F
  obtain ⟨C, hC⟩ := hb
  set g : M → ℝ := fun x => ∑ i, ‖G u₀ x i‖ ^ 2 with hgdef
  set H : ℝ → M → ℝ := fun t x => θ' t x * (-(1/2) * g x) with hH
  have hA : ∀ᵐ t ∂ν, t ∈ Ioc 0 T ∧ v t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hvae] with t h1 h2 using ⟨h1, h2⟩
  have hB : ∀ᵐ x ∂μ, (0 : Lp E 2 μ) x = 0 := Lp.coeFn_zero E 2 μ
  have hFt : ∀ t, t ∈ Ioc 0 T ∧ v t = 0 → ∀ x, (0 : Lp E 2 μ) x = 0 → F t x = H t x := by
    intro t ht x hx
    have h1 : u t = u₀ := hut t (Ioc_subset_Icc_self ht.1)
    simp only [F, H, g, h1, ht.2, hx, inner_zero_left, zero_mul, Finset.sum_const_zero, norm_zero]
    ring
  have hFH : ∀ᵐ p ∂ν.prod μ, Function.uncurry F p = Function.uncurry H p := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae hA
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hB
    filter_upwards [h1, h2] with p hp1 hp2
    exact hFt p.1 hp1 p.2 hp2
  have hHint : Integrable (Function.uncurry H) (ν.prod μ) := by
    have h1 : Integrable (fun p : ℝ × M => (1:ℝ) * (-(1/2) * g p.2)) (ν.prod μ) :=
      Integrable.mul_prod (integrable_const 1) (hg.const_mul _)
    have hb : ∀ᵐ p ∂ν.prod μ, ‖Function.uncurry θ' p‖ ≤ C := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h1] with p hp
      exact hC p.1 hp p.2
    have := h1.bdd_mul hm.aestronglyMeasurable hb
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    show Function.uncurry θ' p * (1 * (-(1/2) * g p.2)) = θ' p.1 p.2 * (-(1/2) * g p.2)
    rw [one_mul]; rfl
  refine ⟨hHint.congr (hFH.mono fun p hp => hp.symm), ?_⟩
  calc ∫ t in Ioc 0 T, ∫ x, F t x ∂μ = ∫ t, ∫ x, H t x ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hA] with t ht
        apply integral_congr_ae
        filter_upwards [hB] with x hx
        exact hFt t ht x hx
    _ = ∫ x, ∫ t, H t x ∂ν ∂μ := integral_integral_swap hHint
    _ = 0 := by
        have : ∀ x, ∫ t, H t x ∂ν = 0 := by
          intro x
          simp only [H]
          rw [integral_mul_const]
          have hii : IntervalIntegrable (fun t => θ' t x) volume 0 T := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
            refine Integrable.of_bound ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hC t ht x
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hd x t (by rwa [uIcc_of_le hT.le] at ht)) hii
          rw [intervalIntegral.integral_of_le hT.le] at this
          rw [this, (hz x).1, (hz x).2]; ring
        simp [this]
