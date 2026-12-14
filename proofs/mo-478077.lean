import OMAStatements.S_mo_478077
/-- In the chart the map is (y₁, ψ(y)) with ψ invertible in the fiber variable, so its differential is triangular with nonzero diagonal; the analytic inverse function theorem then gives an analytic local inverse, and composing with the chart yields the two-sided inverse germ of q. -/
theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  open Filter Topology ContDiff in
  intro J _ p q c hq hpq hsrc hfst hana hfib x
  set φ : ℂ × ℂ → ℂ × ℂ := (c x) ∘ q with hφdef
  set D := fderiv ℂ φ x with hD
  have hφd : HasFDerivAt φ D x := (hana x).differentiableAt.hasFDerivAt
  -- first component is the projection near x
  have hnear : ∀ᶠ y in 𝓝 x, q y ∈ (c x).source :=
    hq.continuousAt.preimage_mem_nhds ((c x).open_source.mem_nhds (hsrc x))
  have hfst' : (fun y => (φ y).1) =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [hnear] with y hy
    simp only [hφdef, Function.comp_apply]
    rw [hfst x (q y) hy, hpq]
  have hD1 : ∀ v, (D v).1 = v.1 := by
    have h1 : HasFDerivAt (fun y => (φ y).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp D) x :=
      hφd.fst
    have h2 : HasFDerivAt (fun y => (φ y).1) (ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
      (hasFDerivAt_fst).congr_of_eventuallyEq hfst'
    have := h1.unique h2
    intro v
    exact congrArg (fun L => L v) this
  -- the fiber derivative is nonzero
  have hD2 : (D ((0 : ℂ), (1 : ℂ))).2 ≠ 0 := by
    obtain ⟨b, hb, hbinv⟩ := hfib x
    have h1 : HasDerivAt (fun z : ℂ => ((x.1, z) : ℂ × ℂ)) ((0 : ℂ), (1 : ℂ)) x.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 : HasDerivAt (fun z : ℂ => φ (x.1, z)) (D ((0 : ℂ), (1 : ℂ))) x.2 :=
      hφd.comp_hasDerivAt (f := fun z : ℂ => ((x.1, z) : ℂ × ℂ)) x.2 h1
    have h3 : HasDerivAt (fun z : ℂ => (φ (x.1, z)).2) (D ((0 : ℂ), (1 : ℂ))).2 x.2 := h2.snd
    have h4 : HasDerivAt b (deriv b (φ x).2) (φ x).2 := hb.differentiableAt.hasDerivAt
    have h5 : HasDerivAt (fun z : ℂ => b (φ (x.1, z)).2)
        (deriv b (φ x).2 * (D ((0 : ℂ), (1 : ℂ))).2) x.2 := h4.comp x.2 h3
    have h6 : HasDerivAt (fun z : ℂ => b (φ (x.1, z)).2) 1 x.2 :=
      (hasDerivAt_id x.2).congr_of_eventuallyEq hbinv
    have := h5.unique h6
    intro h0
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hinj : Function.Injective D := by
    intro v w hvw
    have hz : ∀ u : ℂ × ℂ, D u = 0 → u = 0 := by
      intro u hu
      have hu1 : u.1 = 0 := by rw [← hD1 u, hu]; rfl
      have hu' : u = u.2 • ((0 : ℂ), (1 : ℂ)) := by
        ext
        · simp [hu1]
        · simp
      have h2 : u.2 * (D ((0 : ℂ), (1 : ℂ))).2 = 0 := by
        have := congrArg Prod.snd hu
        rw [hu', map_smul] at this
        simpa using this
      have hu2 : u.2 = 0 := (mul_eq_zero.1 h2).resolve_right hD2
      exact Prod.ext hu1 hu2
    have := hz (v - w) (by rw [map_sub, hvw, sub_self])
    exact sub_eq_zero.1 this
  have hbij : Function.Bijective D :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)))).mp hinj⟩
  refine ⟨hbij, ?_⟩
  let f' : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) hbij)
  have hf'D : (f' : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = D := by
    ext <;> rfl
  have hf' : HasFDerivAt φ (f' : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) x := by rw [hf'D]; exact hφd
  have hφc : ContDiffAt ℂ ω φ x := (hana x).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hφc.hasStrictFDerivAt' hf' hn
  have hL : AnalyticAt ℂ (hφc.localInverse hf' hn) (φ x) :=
    (hφc.to_localInverse hf' hn).analyticAt
  set L := hφc.localInverse hf' hn with hLdef
  have hLs : L = hs.localInverse φ f' x := rfl
  refine ⟨fun y => L (c x y), ?_, ?_, ?_⟩
  · have htgt : φ x ∈ (c x).target := (c x).map_source (hsrc x)
    refine hL.congr ?_
    filter_upwards [(c x).eventually_right_inverse htgt] with z hz
    simp only [Function.comp_apply, hz]
  · have := hs.eventually_left_inverse
    rw [← hLs] at this
    exact this
  · have hR := hs.eventually_right_inverse
    rw [← hLs] at hR
    have hT : Tendsto (fun z => q (L z)) (𝓝 (φ x)) (𝓝 (q x)) := by
      have h := hs.localInverse_tendsto
      rw [← hLs] at h
      exact (hq.tendsto x).comp h
    have hT' : ∀ᶠ z in 𝓝 (φ x), q (L z) ∈ (c x).source :=
      hT ((c x).open_source.mem_nhds (hsrc x))
    have hC : Tendsto (c x) (𝓝 (q x)) (𝓝 (φ x)) := ((c x).continuousAt (hsrc x)).tendsto
    filter_upwards [hC.eventually hR, hC.eventually hT',
      (c x).open_source.mem_nhds (hsrc x)] with y h1 h2 h3
    exact (c x).injOn h2 h3 h1
