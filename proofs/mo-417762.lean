import OMAStatements.S_mo_417762

/-
Crux.
For every subgroup H of Circle, every u : ℝ with Circle.exp u ∉ H,
every continuous c : ℝ → Circle with (∀ t : ℝ, c t ∈ H) and c 0 = 1,
and every t : ℝ, we have c t = 1.
-/

open Filter Set
open scoped Topology

private theorem circle_eq_or_inv_of_re_eq {z w : Circle}
    (h : (z : ℂ).re = (w : ℂ).re) : z = w ∨ z = w⁻¹ := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply, h] at hz
  rw [Complex.normSq_apply] at hw
  have him : ((z : ℂ).im - (w : ℂ).im) * ((z : ℂ).im + (w : ℂ).im) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp him with him | him
  · left
    exact Circle.ext (Complex.ext h (sub_eq_zero.mp him))
  · right
    apply Circle.ext
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext (by simpa using h) (by simp; linarith)

private theorem constant_circle_curve
    (H : Subgroup Circle) (u : ℝ) (hu : Circle.exp u ∉ H)
    (c : ℝ → Circle) (hc : Continuous c) (hcH : ∀ t : ℝ, c t ∈ H)
    (hc0 : c 0 = 1) (t : ℝ) : c t = 1 := by
  let re : Circle → ℝ := fun z => (z : ℂ).re
  have hre : Continuous re := Complex.continuous_re.comp continuous_subtype_val
  have hle (z : Circle) : re z ≤ 1 := by
    exact (le_abs_self _).trans (by simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ))
  have hOne : re 1 = 1 := by simp [re]
  by_contra hne
  have hlt : re (c t) < 1 := by
    refine lt_of_le_of_ne (hle _) ?_
    intro h
    rcases circle_eq_or_inv_of_re_eq (z := c t) (w := 1) (h.trans hOne.symm) with h' | h'
    · exact hne h'
    · exact hne (by simpa using h')
  have hlim : Tendsto (fun k : ℕ => re (Circle.exp (u / (k : ℝ)))) atTop (𝓝 1) := by
    have h := (hre.comp Circle.exp.continuous).continuousAt (x := 0)
    simpa only [Function.comp_def, Circle.exp_zero, hOne] using
      h.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat u)
  obtain ⟨k, hk, hroot⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hlim.eventually (lt_mem_nhds hlt))).exists
  have hzero : re (c 0) = 1 := by rw [hc0, hOne]
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 (hre.comp hc)
      (show re (Circle.exp (u / (k : ℝ))) ∈ Icc (re (c t)) (re (c 0)) from
        ⟨hroot.le, hzero.symm ▸ hle _⟩)
  have hkH : Circle.exp (u / (k : ℝ)) ∈ H := by
    rcases circle_eq_or_inv_of_re_eq hs with h | h
    · exact h ▸ hcH s
    · have := H.inv_mem (h ▸ hcH s)
      simpa using this
  have hmul : (k : ℝ) * (u / (k : ℝ)) = u := by
    field_simp
  have hp := H.pow_mem hkH k
  rw [← Circle.exp_natCast_mul, hmul] at hp
  exact hu hp

open OMA.S_mo_417762
open scoped Manifold ContDiff

private theorem exists_uncountable_rotation_subgroup :
    ∃ (H : Subgroup Circle) (u : ℝ), Uncountable H ∧ Circle.exp u ∉ H := by
  classical
  let p : Submodule ℚ ℝ := Submodule.span ℚ {2 * Real.pi}
  have hp : (p : Set ℝ).Countable := by
    apply (Set.countable_range fun q : ℚ => q • (2 * Real.pi)).mono
    intro x hx
    exact Submodule.mem_span_singleton.mp hx
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ∉ p := by
    by_contra! h
    exact Set.not_countable_univ (hp.mono fun x _ => h x)
  obtain ⟨f, hf, hfu⟩ :=
    LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) hu 1
  have hfperiod : f (2 * Real.pi) = 0 := by
    let w : p := ⟨2 * Real.pi, Submodule.mem_span_singleton_self _⟩
    exact DFunLike.congr_fun hf w
  have hfexp {x y : ℝ} (h : Circle.exp x = Circle.exp y) : f x = f y := by
    have he : Complex.exp ((x : ℂ) * Complex.I) =
        Complex.exp ((y : ℂ) * Complex.I) :=
      congrArg (fun z : Circle => (z : ℂ)) h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hxy : x = y + m • (2 * Real.pi) := by
      simpa [Complex.add_im, Complex.mul_im, Complex.mul_re, zsmul_eq_mul] using
        congrArg Complex.im hm
    rw [hxy, map_add, map_zsmul, hfperiod, smul_zero, add_zero]
  let H : Subgroup Circle :=
    { carrier := {z | ∃ x : ℝ, f x = 0 ∧ Circle.exp x = z}
      one_mem' := ⟨0, map_zero f, Circle.exp_zero⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, by simp [hx, hy], Circle.exp_add _ _⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, by simp [hx], Circle.exp_neg _⟩ }
  refine ⟨H, u, ?_, ?_⟩
  · have hKer : Uncountable (LinearMap.ker f) := by
      let encode (x : ℝ) : ℚ × LinearMap.ker f :=
        (f x, ⟨x - f x • u, by simp [hfu]⟩)
      have hinj : Function.Injective encode := by
        intro x y h
        have h1 : f x = f y := congrArg Prod.fst h
        have h2 : x - f x • u = y - f y • u :=
          congrArg (fun v : ℚ × LinearMap.ker f => (v.2 : ℝ)) h
        rw [h1] at h2
        exact sub_left_injective h2
      by_contra! h
      haveI : Countable (LinearMap.ker f) := h
      exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hinj.countable
    by_contra! h
    haveI : Countable H := h
    have hCount := Set.countable_range (fun z : H => ((z : Circle) : ℂ))
    have hinj : Function.Injective (fun x : ℝ => (x : ℂ) * Complex.I) := by
      intro x y e
      simpa [Complex.mul_im] using congrArg Complex.im e
    have hPre := hCount.preimage_cexp.preimage hinj
    apply (not_countable_iff.mpr hKer)
    apply Set.Countable.to_subtype
    apply hPre.mono
    intro x hx
    exact ⟨⟨Circle.exp x, ⟨x, hx, rfl⟩⟩, rfl⟩
  · rintro ⟨v, hv, huv⟩
    rw [← hfexp huv, hv] at hfu
    exact zero_ne_one hfu

private theorem circle_rotation_flow_trivial
    (H : Subgroup Circle) (u : ℝ) (hu : Circle.exp u ∉ H)
    {X : Field 1 Circle} (φ : FlowIn (H.map (MulAction.toPermHom Circle Circle)) X)
    (t : ℝ) : φ.timeMap t = 1 := by
  let c : ℝ → Circle := fun t => (φ.timeMap t).val 1
  have hcH (t : ℝ) : c t ∈ H := by
    obtain ⟨w, hw, he⟩ := (φ.timeMap t).property
    have hc : c t = w := by
      change (φ.timeMap t).val 1 = w
      rw [← he]
      change w * 1 = w
      exact mul_one w
    rwa [hc]
  have hc0 : c 0 = 1 := by
    change (φ.timeMap 0).val 1 = 1
    rw [φ.time_zero]
    rfl
  have hc : Continuous c := (φ.integral_curve 1).continuous
  have hct := constant_circle_curve H u hu c hc hcH hc0 t
  obtain ⟨w, _, he⟩ := (φ.timeMap t).property
  have hw : w = 1 := by
    change (φ.timeMap t).val 1 = 1 at hct
    rw [← he] at hct
    change w * 1 = 1 at hct
    simpa using hct
  apply Subtype.ext
  change (φ.timeMap t).val = 1
  rw [← he, hw, map_one]

theorem OMA.solution : type_of% @OMA.S_mo_417762.main := by
  classical
  obtain ⟨H, u, hH, hu⟩ := exists_uncountable_rotation_subgroup
  let G := H.map (MulAction.toPermHom Circle Circle)
  refine ⟨1, Circle, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, G, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨w, _, hw⟩ := g.property
    rw [← hw]
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x : Circle => w * x)
    exact contMDiff_const.mul contMDiff_id
  · have hzero : generatedLieAlgebra (n := 1) G = ⊥ := by
      apply le_antisymm _ bot_le
      apply sInf_le
      constructor
      · rintro X ⟨φ⟩
        change X ∈ (⊥ : Submodule ℝ (Field 1 Circle))
        rw [Submodule.mem_bot]
        funext x
        have hflow (t : ℝ) := circle_rotation_flow_trivial H u hu φ t
        have heq : (fun t => (φ.timeMap t).val x) = fun _ : ℝ => x := by
          funext t
          rw [hflow]
          rfl
        have hcurve := φ.integral_curve x
        rw [heq] at hcurve
        have hd := hasMFDerivAt_unique (hcurve 0)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) x 0)
        have hv := DFunLike.congr_fun hd (1 : ℝ)
        change (1 : ℝ) • X x = 0 at hv
        exact (one_smul ℝ (X x)).symm.trans hv
      · intro X hX Y _
        rw [Submodule.mem_bot] at hX ⊢
        rw [hX, VectorField.mlieBracket_zero_left]
    rw [hzero]
    infer_instance
  · have hbot : flowSubgroup (n := 1) G = ⊥ := by
      apply le_antisymm _ bot_le
      apply (Subgroup.closure_le (⊥ : Subgroup G)).2
      rintro g ⟨X, φ, t, h⟩
      rw [← h, circle_rotation_flow_trivial H u hu φ t]
      exact Subgroup.one_mem _
    rw [hbot]
    let f (z : H) : G :=
      ⟨MulAction.toPermHom Circle Circle z, ⟨z, z.property, rfl⟩⟩
    have hf : Function.Injective f := by
      intro a b h
      have hab := congrArg (fun g : G => g.val 1) h
      change (a : Circle) * 1 = (b : Circle) * 1 at hab
      exact Subtype.ext (by simpa using hab)
    exact (QuotientGroup.quotientEquivSelf G).uncountable_iff.mpr hf.uncountable
