import OMAStatements.S_mo_396186
import Mathlib

open Filter Topology

noncomputable def OMA.F396 (z : ℂ) : ℂ :=
  2 * Real.pi * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) + 1 / (z + 1)

theorem OMA.F396_nebot (x : ℝ) : (𝓝[OMA.S_mo_396186.upper] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have : OMA.S_mo_396186.upper = {z : ℂ | 0 < z.im} := rfl
  rw [this, Complex.closure_setOfPred_lt_im]
  simp

theorem OMA.F396_upper_ne (x : ℝ) : OMA.S_mo_396186.upper ⊆ {(x : ℂ)}ᶜ := by
  intro z hz h
  have h2 : (0:ℝ) < z.im := hz
  rw [Set.mem_singleton_iff.mp h, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

theorem OMA.F396_ne (x : ℝ) : ∀ᶠ z : ℂ in 𝓝[OMA.S_mo_396186.upper] (x : ℂ), z - x ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp (OMA.F396_upper_ne x hz))

theorem OMA.F396_unique_aux (g : ℂ → ℂ) (x s1 s2 : ℝ) (h1 : OMA.S_mo_396186.hasOrder g x s1)
    (h2 : OMA.S_mo_396186.hasOrder g x s2) (hlt : s1 < s2) : False := by
  obtain ⟨b1, hb1, t1⟩ := h1
  obtain ⟨b2, hb2, t2⟩ := h2
  have := OMA.F396_nebot x
  have hw : Tendsto (fun z : ℂ => ‖z - x‖ ^ (s2 - s1)) (𝓝[OMA.S_mo_396186.upper] (x : ℂ)) (𝓝 0) := by
    have hc : Tendsto (fun z : ℂ => ‖z - x‖) (𝓝[OMA.S_mo_396186.upper] (x : ℂ)) (𝓝 0) := by
      have : Tendsto (fun z : ℂ => ‖z - x‖) (𝓝 (x : ℂ)) (𝓝 ‖(x:ℂ) - x‖) :=
        ((continuous_id.sub continuous_const).norm).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    have := (Real.continuousAt_rpow_const 0 (s2 - s1) (Or.inr (by linarith))).tendsto.comp hc
    rw [Real.zero_rpow (by linarith : s2 - s1 ≠ 0)] at this
    exact this
  have hprod := (t2.norm).mul hw
  rw [mul_zero] at hprod
  have heq : (fun z : ℂ => ‖g z / (z - x) ^ (s2 : ℂ)‖ * ‖z - x‖ ^ (s2 - s1))
      =ᶠ[𝓝[OMA.S_mo_396186.upper] (x : ℂ)] (fun z => ‖g z / (z - x) ^ (s1 : ℂ)‖) := by
    filter_upwards [OMA.F396_ne x] with z hz
    have hp : 0 < ‖z - x‖ := norm_pos_iff.mpr hz
    rw [norm_div, norm_div, Complex.norm_cpow_real, Complex.norm_cpow_real, Real.rpow_sub hp]
    have : 0 < ‖z - x‖ ^ s2 := Real.rpow_pos_of_pos hp _
    have : 0 < ‖z - x‖ ^ s1 := Real.rpow_pos_of_pos hp _
    field_simp
  have := tendsto_nhds_unique (hprod.congr' heq) t1.norm
  exact hb1 (norm_eq_zero.mp this.symm)

theorem OMA.F396_pole (n : ℤ) : Tendsto (fun z : ℂ => (z - ((n:ℝ):ℂ)) *
    (2 * Real.pi * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)))
    (𝓝[≠] ((n:ℝ):ℂ)) (𝓝 1) := by
  set c : ℂ := 2 * Real.pi * Complex.I with hcdef
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  have hE : Complex.exp (c * ((n:ℝ):ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨n, by rw [hcdef]; push_cast; ring⟩
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) c ((n:ℝ):ℂ) := by
    have := ((hasDerivAt_id' ((n:ℝ):ℂ)).const_mul c).cexp
    rw [hE, one_mul, mul_one] at this
    exact this
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have := (tendsto_const_nhds (x := c)).div hs hc
  rw [div_self hc] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Pi.div_apply, slope_def_field, hE, div_div_eq_mul_div]
  ring

theorem OMA.F396_lim (n : ℤ) (hn : n ≠ -1) : Tendsto (fun z : ℂ => (z - ((n:ℝ):ℂ)) * OMA.F396 z)
    (𝓝[OMA.S_mo_396186.upper] ((n:ℝ):ℂ)) (𝓝 1) := by
  have h1 := (OMA.F396_pole n).mono_left (nhdsWithin_mono _ (OMA.F396_upper_ne (n:ℝ)))
  have hne : ((n:ℝ):ℂ) + 1 ≠ 0 := by
    intro h
    have : ((n:ℝ):ℂ) = ((-1:ℤ):ℝ) := by push_cast; linear_combination h
    exact hn (by exact_mod_cast this)
  have h2 : Tendsto (fun z : ℂ => (z - ((n:ℝ):ℂ)) * (1 / (z + 1))) (𝓝[OMA.S_mo_396186.upper] ((n:ℝ):ℂ))
      (𝓝 ((((n:ℝ):ℂ) - ((n:ℝ):ℂ)) * (1 / (((n:ℝ):ℂ) + 1)))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ContinuousAt.tendsto
    exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div
      (continuousAt_id.add continuousAt_const) hne)
  rw [sub_self, zero_mul] at h2
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun z => ?_)
  simp only [OMA.F396]; ring

theorem OMA.F396_lim_neg : Tendsto (fun z : ℂ => (z - (((-1:ℤ):ℝ):ℂ)) * OMA.F396 z)
    (𝓝[OMA.S_mo_396186.upper] (((-1:ℤ):ℝ):ℂ)) (𝓝 2) := by
  have h1 := (OMA.F396_pole (-1)).mono_left (nhdsWithin_mono _ (OMA.F396_upper_ne _))
  have h2 : Tendsto (fun z : ℂ => (z - (((-1:ℤ):ℝ):ℂ)) * (1 / (z + 1)))
      (𝓝[OMA.S_mo_396186.upper] (((-1:ℤ):ℝ):ℂ)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [OMA.F396_ne (((-1:ℤ):ℝ))] with z hz
    have : z + 1 ≠ 0 := by push_cast at hz; simpa using hz
    field_simp
    push_cast; ring
  have := h1.add h2
  rw [show (1:ℂ) + 1 = 2 by norm_num] at this
  refine this.congr' (Eventually.of_forall fun z => ?_)
  simp only [OMA.F396]; push_cast; ring

theorem OMA.F396_expne (x : ℝ) (hx : ¬ ∃ n : ℤ, x = n) :
    Complex.exp (2 * Real.pi * Complex.I * (x:ℂ)) - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  apply hx; refine ⟨n, ?_⟩
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (x:ℂ) = (n:ℂ) := by
    apply mul_left_cancel₀ hc; rw [hn]; ring
  exact_mod_cast this

theorem OMA.F396_addne (x : ℝ) (hx : ¬ ∃ n : ℤ, x = n) : (x:ℂ) + 1 ≠ 0 := by
  intro h; apply hx; refine ⟨-1, ?_⟩
  have : (x:ℂ) = -1 := by linear_combination h
  exact_mod_cast this

theorem OMA.F396_val_ne (x : ℝ) (hx : ¬ ∃ n : ℤ, x = n) : OMA.F396 x ≠ 0 := by
  have h1 := OMA.F396_expne x hx
  have h2 := OMA.F396_addne x hx
  intro h
  simp only [OMA.F396] at h
  rw [div_add_div _ _ h1 h2, div_eq_zero_iff] at h
  rcases h with h | h
  · have hq : Complex.exp (2 * Real.pi * Complex.I * (x:ℂ)) =
        1 - 2 * Real.pi * Complex.I * ((x:ℂ) + 1) := by linear_combination h
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (x:ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hq] at hn
    have hre : (1 - 2 * Real.pi * Complex.I * ((x:ℂ) + 1)).re = 1 := by simp
    have him : (1 - 2 * Real.pi * Complex.I * ((x:ℂ) + 1)).im = -(2 * Real.pi * (x + 1)) := by
      simp
    have hsq := congrArg (· ^ 2) hn
    simp only [Complex.sq_norm, Complex.normSq_apply, hre, him] at hsq
    have hx1 : x + 1 = 0 := by
      have hp := Real.pi_pos
      have : (2 * Real.pi * (x + 1)) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rcases mul_eq_zero.mp this with h | h
      · nlinarith
      · exact h
    apply h2; exact_mod_cast hx1
  · exact mul_ne_zero h1 h2 h

theorem OMA.F396_cont (x : ℝ) (hx : ¬ ∃ n : ℤ, x = n) : ContinuousAt OMA.F396 (x:ℂ) := by
  have h1 := OMA.F396_expne x hx
  have h2 := OMA.F396_addne x hx
  have c1 : ContinuousAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z) - 1) (x:ℂ) := by
    fun_prop
  have c2 : ContinuousAt (fun z : ℂ => z + 1) (x:ℂ) := by fun_prop
  exact (continuousAt_const.div c1 h1).add (continuousAt_const.div c2 h2)

theorem OMA.F396_expnorm (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem OMA.F396_diff : DifferentiableOn ℂ OMA.F396 OMA.S_mo_396186.upper := by
  intro z hz
  have hz' : (0:ℝ) < z.im := hz
  have h1 : Complex.exp (2 * Real.pi * Complex.I * z) - 1 ≠ 0 := by
    intro h
    have := OMA.F396_expnorm z
    rw [sub_eq_zero.mp h, norm_one] at this
    have h3 : Real.exp (-(2 * Real.pi * z.im)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have h2 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  apply DifferentiableAt.differentiableWithinAt
  have c1 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z) - 1) z := by
    fun_prop
  have c2 : DifferentiableAt ℂ (fun z : ℂ => z + 1) z := by fun_prop
  exact (DifferentiableAt.div (differentiableAt_const _) c1 h1).add
    (DifferentiableAt.div (differentiableAt_const _) c2 h2)

theorem OMA.F396_bound (z : ℂ) (hz : 1 ≤ z.im) : ‖OMA.F396 z‖ ≤ 4 * Real.pi + 1 := by
  have hp := Real.pi_pos
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤ 1/2 := by
    rw [OMA.F396_expnorm]
    have h3 : Real.exp (-(2 * Real.pi * z.im)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h4 : Real.exp (-2) ≤ 1/2 := by
      have := Real.add_one_le_exp 2
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hd : 1/2 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
    have := norm_sub_norm_le (1:ℂ) (Complex.exp (2 * Real.pi * Complex.I * z))
    rw [norm_sub_rev, norm_one] at this
    linarith
  have hz1 : 1 ≤ ‖z + 1‖ := by
    have := Complex.abs_im_le_norm (z + 1)
    rw [Complex.add_im, Complex.one_im, add_zero, abs_of_pos (by linarith)] at this
    linarith
  unfold OMA.F396
  have hA : ‖2 * (Real.pi:ℂ) * Complex.I / (Complex.exp (2 * Real.pi * Complex.I * z) - 1)‖
      ≤ 4 * Real.pi := by
    rw [norm_div]
    have : ‖2 * (Real.pi:ℂ) * Complex.I‖ = 2 * Real.pi := by
      simp [abs_of_pos hp]
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hB : ‖1 / (z + 1)‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hA hB

theorem OMA.F396_growth : Tendsto (fun z : ℂ => OMA.F396 z / z ^ (((1:ℝ)) : ℂ))
    (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖)
      (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ Filter.principal {z : ℂ | 1 ≤ z.im}) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hK := (tendsto_const_nhds (x := 4 * Real.pi + 1)).div_atTop hn
  apply squeeze_zero_norm' _ hK
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  rw [Complex.ofReal_one, Complex.cpow_one, norm_div]
  exact div_le_div_of_nonneg_right (OMA.F396_bound z hz) (norm_nonneg _)

theorem OMA.F396_order (x : ℝ) : ∃ m : ℤ, OMA.S_mo_396186.hasOrder OMA.F396 x (m : ℝ) ∧
    ∀ t : ℝ, OMA.S_mo_396186.hasOrder OMA.F396 x t → t = (m : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, OMA.S_mo_396186.hasOrder OMA.F396 x (m : ℝ) := by
    have hinv : ∀ (n : ℤ) (z : ℂ), OMA.F396 z / (z - ((n:ℝ):ℂ)) ^ ((((-1:ℤ):ℝ)) : ℂ)
        = (z - ((n:ℝ):ℂ)) * OMA.F396 z := by
      intro n z
      have : ((((-1:ℤ):ℝ)) : ℂ) = -1 := by push_cast; ring
      rw [this, Complex.cpow_neg_one, div_inv_eq_mul, mul_comm]
    by_cases hx : ∃ n : ℤ, x = n
    · obtain ⟨n, rfl⟩ := hx
      refine ⟨-1, ?_⟩
      by_cases hn : n = -1
      · subst hn
        refine ⟨2, two_ne_zero, ?_⟩
        simp only [hinv]
        exact OMA.F396_lim_neg
      · refine ⟨1, one_ne_zero, ?_⟩
        simp only [hinv]
        exact OMA.F396_lim n hn
    · refine ⟨0, OMA.F396 x, ?_, ?_⟩
      · exact OMA.F396_val_ne x hx
      · simp only [Int.cast_zero, Complex.ofReal_zero, Complex.cpow_zero, div_one]
        exact (OMA.F396_cont x hx).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨m, hm, fun t ht => ?_⟩
  rcases lt_trichotomy t m with h | h | h
  · exact (OMA.F396_unique_aux _ x t m ht hm h).elim
  · exact h
  · exact (OMA.F396_unique_aux _ x m t hm ht h).elim

theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro H
  have hpole : ∀ n : ℕ, OMA.S_mo_396186.poleData OMA.F396 (n : ℝ) 0 1 := by
    intro n
    refine ⟨fun _ => 1, one_ne_zero, rfl, ?_⟩
    have := (OMA.F396_lim (n : ℤ) (by omega)).sub_const 1
    rw [sub_self] at this
    simpa using this
  have := H OMA.F396 OMA.F396_diff OMA.F396_order ⟨1, one_pos, OMA.F396_growth⟩ 0 1 hpole (-1)
    (by norm_num)
  obtain ⟨b, _, hb, ht⟩ := this
  have h2 := OMA.F396_lim_neg.sub_const 1
  have := OMA.F396_nebot (((-1:ℤ):ℝ))
  have ht' : Tendsto (fun z : ℂ => (z - (((-1:ℤ):ℝ):ℂ)) * OMA.F396 z - 1)
      (𝓝[OMA.S_mo_396186.upper] (((-1:ℤ):ℝ):ℂ)) (𝓝 0) := by
    refine ht.congr (fun z => ?_)
    simp [hb]
  have := tendsto_nhds_unique ht' h2
  norm_num at this
