import OMAStatements.S_arxiv_2504_17745

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_17745.main := by
  intro low high c t hc ht hl hh hlow hdiff hderiv
  have hexp : ∀ s:ℝ, Real.exp (c * (s - t)) = Real.exp (-(c*t)) * Real.exp (c * s) := by
    intro s; rw [← Real.exp_add]; congr 1; ring
  have hf : ContinuousOn (fun u => Real.exp (c * u) * low u) (Icc 0 t) :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (c * u)).continuousOn.mul hl
  have hint : ∀ s ∈ Icc 0 t, IntervalIntegrable (fun u => Real.exp (c * u) * low u) volume 0 s := by
    intro s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hf.mono (Icc_subset_Icc le_rfl hs.2)
  have hcont : ContinuousOn (fun s => ∫ u in (0:ℝ)..s, Real.exp (c * u) * low u) (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := fun u => Real.exp (c * u) * low u) (a := 0) (b₁ := 0) (b₂ := t)
      (hint t ⟨ht.le, le_rfl⟩) (by simp [ht.le])
    rwa [uIcc_of_le ht.le] at this
  have hgc : ContinuousOn (fun s => Real.exp (c * s) * (low s + high s) - c * ∫ u in (0:ℝ)..s, Real.exp (c * u) * low u) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => Real.exp (c * s) * (low s + high s)) (Icc 0 t) :=
      (by fun_prop : Continuous fun u : ℝ => Real.exp (c * u)).continuousOn.mul (hl.add hh)
    exact h1.sub (continuousOn_const.mul hcont)
  have hderivs : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => Real.exp (c * s) * (low s + high s) - c * ∫ u in (0:ℝ)..s, Real.exp (c * u) * low u)
      (c * Real.exp (c * s) * (low s + high s) + Real.exp (c * s) * deriv (fun u => low u + high u) s - c * (Real.exp (c * s) * low s)) s := by
    intro s hs
    have hlc : ContinuousAt low s := hl.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hfc : ContinuousAt (fun u => Real.exp (c * u) * low u) s :=
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (c * u)).continuousAt).mul hlc
    have hfo : ContinuousOn (fun u => Real.exp (c * u) * low u) (Ioo 0 t) := hf.mono Ioo_subset_Icc_self
    have hI := intervalIntegral.integral_hasDerivAt_right (hint s ⟨hs.1.le, hs.2.le⟩)
      (hfo.stronglyMeasurableAtFilter isOpen_Ioo s hs) hfc
    have hE := (hdiff s hs).hasDerivAt
    have hX : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    have := (hX.mul hE).sub (hI.const_mul c)
    refine this.congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun s => Real.exp (c * s) * (low s + high s) - c * ∫ u in (0:ℝ)..s, Real.exp (c * u) * low u) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hgc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderivs s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderivs s hs).deriv]
      have h1 := hderiv s hs
      have h2 := Real.exp_pos (c * s)
      nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hmain := hanti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hmain
  have hI : ∫ s in (0:ℝ)..t, Real.exp (c * (s - t)) * low s = Real.exp (-(c*t)) * ∫ u in (0:ℝ)..t, Real.exp (c * u) * low u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [hexp]; ring
  have hlt := hlow t ⟨ht.le, le_rfl⟩
  have hnt : Real.exp (-(c*t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
  have hep := Real.exp_pos (-(c*t))
  have step : low t + high t ≤ (low 0 + high 0) * Real.exp (-(c * t)) + c * (∫ s in (0:ℝ)..t, Real.exp (c * (s - t)) * low s) := by
    rw [hI]
    have h3 := mul_le_mul_of_nonneg_left hmain hep.le
    have e : Real.exp (-(c*t)) * (Real.exp (c * t) * (low t + high t) - c * ∫ u in (0:ℝ)..t, Real.exp (c * u) * low u) = (low t + high t) - c * (Real.exp (-(c*t)) * ∫ u in (0:ℝ)..t, Real.exp (c * u) * low u) := by
      linear_combination (low t + high t) * hnt
    linarith
  have hbdd : BddAbove (low '' Ioo 0 t) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hl).bddAbove
    exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM ⟨x, Ioo_subset_Icc_self hx, rfl⟩⟩
  set M := sSup (low '' Ioo 0 t) with hMdef
  have hle : ∀ s ∈ Ioo 0 t, low s ≤ M := fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩
  have hmid : t/2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := le_trans (hlow (t/2) (Ioo_subset_Icc_self hmid)) (hle (t/2) hmid)
  have hG : ∫ s in (0:ℝ)..t, Real.exp (c * (s - t)) = (1 - Real.exp (-(c*t)))/c := by
    simp only [hexp]
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (a := 0) (b := t) hc.ne'
    rw [mul_zero, integral_exp] at this
    rw [this]; simp; field_simp; rw [mul_sub, ← Real.exp_add]; simp
  have hcmp : ∫ s in (0:ℝ)..t, Real.exp (c * (s - t)) * low s ≤ ∫ s in (0:ℝ)..t, Real.exp (c * (s - t)) * M := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact (by fun_prop : Continuous fun u : ℝ => Real.exp (c * (u - t))).continuousOn.mul hl
    · apply Continuous.intervalIntegrable
      fun_prop
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hle s hs) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, hG] at hcmp
  have hc2 : c * ((1 - Real.exp (-(c*t)))/c * M) = (1 - Real.exp (-(c*t))) * M := by
    field_simp
  constructor
  · linarith
  · have := mul_le_mul_of_nonneg_left hcmp hc.le
    rw [hc2] at this
    nlinarith
