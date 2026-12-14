import OMAStatements.S_mo_289317

open OMA.S_mo_289317

open Set Filter MeasureTheory ProbabilityTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  intro U Ω _ _ _ _ _ _ μ _ e ev _ S hS W hW
  have part2 : {i | 0 < ev i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ Set.range S := by
    intro hinf t ht
    classical
    let φ := hinf.natEmbedding
    let Y : ℕ → Ω → ℝ := fun n => normalizedCoordinate e ev W (φ n) t
    have hY : iIndepFun Y μ := (hW.independent_eval t).precomp φ.injective
    have hYm : ∀ n, Measurable (Y n) := by
      intro n
      have h1 : Measurable (fun ω => inner ℝ (e (φ n)) (W t ω)) :=
        (continuous_const.inner continuous_id).measurable.comp (hW.measurable_eval t)
      have h2 := h1.div_const (Real.sqrt (ev (φ n)))
      show Measurable (fun ω => e.repr (W t ω) (φ n) / Real.sqrt (ev (φ n)))
      simp_rw [HilbertBasis.repr_apply_apply]
      exact h2
    let A : Set ℝ := {x | 1 ≤ |x|}
    have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
    let s : ℕ → Set Ω := fun n => Y n ⁻¹' A
    have hsm : ∀ n, MeasurableSet (s n) := fun n => hYm n hA
    have hind : iIndepSet s μ := by
      rw [iIndepSet_iff]
      intro S' f H
      refine hY.meas_biInter fun i hi => ?_
      refine MeasurableSpace.generateFrom_le ?_ _ (H i hi)
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨A, hA, rfl⟩
    have hc : ∀ n, μ (s n) = gaussianReal 0 t A := by
      intro n
      have hB := (hW.coordinate_brownian (φ n) (φ n).2).hasLaw_eval t
      rw [← hB.map_eq, Measure.map_apply (hYm n) hA]
    have hpos : gaussianReal 0 t A ≠ 0 := by
      intro h
      have h1 := gaussianReal_absolutelyContinuous' 0 ht.ne' h
      have h2 : volume (Set.Ici (1:ℝ)) = 0 :=
        measure_mono_null (fun x hx => le_trans (Set.mem_Ici.mp hx) (le_abs_self x)) h1
      simp at h2
    have hsum' : ∑' n, μ (s n) = ⊤ := by
      simp_rw [hc]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
    have hlim := measure_limsup_eq_one hsm hind hsum'
    have hae : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop := by
      have hL : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
      rw [ae_iff]
      have : {a | ¬ a ∈ limsup s atTop} = (limsup s atTop)ᶜ := rfl
      rw [this, prob_compl_eq_zero_iff hL]
      exact hlim
    filter_upwards [hae] with ω hω
    rintro ⟨x, hx⟩
    rw [mem_limsup_iff_frequently_mem] at hω
    have hfreq : ∃ᶠ n in atTop, 1 ≤ |e.repr x (φ n)| := by
      refine hω.mono fun n hn => ?_
      have hn' : 1 ≤ |Y n ω| := hn
      have hne : Real.sqrt (ev (φ n)) ≠ 0 := by
        rw [Real.sqrt_ne_zero']
        exact_mod_cast (φ n).2
      have : Y n ω = e.repr x (φ n) := by
        simp only [Y, normalizedCoordinate, ← hx, hS]
        field_simp
      rwa [this] at hn'
    have hbessel : Summable fun i => ‖inner ℝ (e i) x‖ ^ 2 :=
      Orthonormal.inner_products_summable x e.orthonormal
    have ht0 : Tendsto (fun n => ‖inner ℝ (e (φ n)) x‖ ^ 2) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hbessel.tendsto_cofinite_zero.comp
        (Subtype.val_injective.comp φ.injective).tendsto_cofinite
    obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually (ht0.eventually (gt_mem_nhds one_pos))).exists
    rw [← HilbertBasis.repr_apply_apply, Real.norm_eq_abs] at h2
    nlinarith [h1, h2]
  refine ⟨⟨fun h => ?_, fun hfin => ?_⟩, part2⟩
  · by_contra hinf
    have h2 := part2 hinf 1 one_pos
    have h3 : ∀ᵐ ω ∂μ, False := by
      filter_upwards [h, h2] with ω h1 h2 using h2 (h1 1)
    obtain ⟨_, h4⟩ := h3.exists
    exact h4
  · filter_upwards [hW.zero_coordinates] with ω hω t
    classical
    refine ⟨∑ j ∈ hfin.toFinset, (e.repr (W t ω) j / Real.sqrt (ev j)) • e j, ?_⟩
    apply e.repr.injective
    apply lp.ext
    funext i
    rw [hS, HilbertBasis.repr_apply_apply e _ i, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    split_ifs with hi
    · have hne : Real.sqrt (ev i) ≠ 0 := by
        rw [Real.sqrt_ne_zero']
        exact_mod_cast hi
      field_simp
    · have h0 : ev i = 0 := by simpa [pos_iff_ne_zero] using hi
      rw [hω t i h0]
