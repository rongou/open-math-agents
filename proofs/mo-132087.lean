import OMAStatements.S_mo_132087

/- References:
Clement, Control of the Laplacian, MathOverflow (2013), https://mathoverflow.net/questions/132087
-/

open Set Function MeasureTheory
open scoped Topology ContDiff

namespace OMA.Laplacian132087

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def profile (x : ℝ) : ℝ := bump x * x ^ 2

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  bump.contDiff.mul (contDiff_id.pow 2)

theorem profile_support : tsupport profile ⊆ Metric.closedBall 0 (1 / 4) := by
  exact tsupport_mul_subset_left.trans (by rw [bump.tsupport_eq]; rfl)

theorem profile_curvature : deriv (deriv profile) 0 = 2 := by
  have h : profile =ᶠ[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) :=
    bump.eventuallyEq_one.mono fun x hx => by simp [profile, show bump x = 1 from hx]
  rw [h.deriv.deriv_eq]
  have hh : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  rw [hh, deriv_const_mul_id]

noncomputable def scaled (f : ℝ → ℝ) (a r : ℝ) (x : ℝ) : ℝ :=
  a * f (r * (x - 1 / 2))

theorem scaled_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a r : ℝ) :
    ContDiff ℝ ∞ (scaled f a r) := by
  unfold scaled
  exact contDiff_const.mul (hf.comp (by fun_prop))

theorem scaled_support {f : ℝ → ℝ} (hf : tsupport f ⊆ Metric.closedBall 0 (1 / 4))
    (a : ℝ) {r : ℝ} (hr : 1 ≤ r) : tsupport (scaled f a r) ⊆ Ioo 0 1 := by
  have hcomp : tsupport (fun x : ℝ => f (r * (x - 1 / 2))) ⊆
      (fun x : ℝ => r * (x - 1 / 2)) ⁻¹' Metric.closedBall 0 (1 / 4) :=
    (tsupport_comp_subset_preimage (f := fun x : ℝ => r * (x - 1 / 2)) f
      (by fun_prop)).trans (preimage_mono hf)
  intro x hx
  have h := hcomp (tsupport_mul_subset_right hx)
  change dist (r * (x - 1 / 2)) 0 ≤ 1 / 4 at h
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by linarith : 0 < r)] at h
  have habs : |x - 1 / 2| ≤ 1 / 4 :=
    le_trans (by simpa using mul_le_mul_of_nonneg_right hr (abs_nonneg (x - 1 / 2))) h
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

theorem scaled_deriv (f : ℝ → ℝ) (a r : ℝ) :
    deriv (scaled f a r) = scaled (deriv f) (a * r) r := by
  funext x
  unfold scaled
  rw [deriv_const_mul_field]
  have hd : deriv (fun y : ℝ => f (r * (y - 1 / 2))) x =
      r * deriv f (r * (x - 1 / 2)) := by
    calc
      _ = deriv (fun y : ℝ => f (r * y)) (x - 1 / 2) := deriv_comp_sub_const (fun y : ℝ => f (r * y)) (1 / 2) x
      _ = _ := deriv_comp_mul_left r f (x - 1 / 2)
  rw [hd, mul_assoc]

noncomputable def energy (f : ℝ → ℝ) : ℝ := ∫ x, f x ^ 2

theorem energy_nonneg (f : ℝ → ℝ) : 0 ≤ energy f :=
  integral_nonneg fun x => sq_nonneg (f x)

theorem scaled_energy (f : ℝ → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    energy (scaled f a r) = a ^ 2 / r * energy f := by
  unfold energy scaled
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have ht := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => f (r * x) ^ 2) (-(1 / 2 : ℝ))
  simp only [← sub_eq_add_neg] at ht
  rw [ht, Measure.integral_comp_mul_left (fun x : ℝ => f x ^ 2) r]
  rw [abs_of_pos (inv_pos.mpr hr), smul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem l2Sq_eq_energy {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo 0 1) :
    OMA.S_mo_132087.l2Sq f = energy f := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf h)), zero_pow (by decide : 2 ≠ 0)]


open OMA.S_mo_132087

theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using hf)

theorem integrable_sq {f : ℝ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  apply (hf.pow 2).integrable_of_hasCompactSupport
  exact hf'.of_isClosed_subset isClosed_closure (closure_mono (fun x hx => by
    rw [mem_support] at hx ⊢
    exact fun h => hx (by simp [h])))

theorem energy_curvature_pos : 0 < energy (deriv (deriv profile)) := by
  have hc := (smooth_deriv (smooth_deriv profile_smooth)).continuous
  have hs : HasCompactSupport profile :=
    (isCompact_closedBall (0 : ℝ) (1 / 4)).of_isClosed_subset isClosed_closure profile_support
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) (hc.pow 2)
    (integrable_sq hc hs.deriv.deriv) (fun x => sq_nonneg _)
  norm_num [profile_curvature]

theorem energy_add_bound {f g : ℝ → ℝ} (hf : Integrable (fun x => f x ^ 2))
    (hg : Integrable (fun x => g x ^ 2)) (hfg : Integrable (fun x => (f x + g x) ^ 2)) :
    energy f ≤ 2 * energy (fun x => f x + g x) + 2 * energy g := by
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hfg.const_mul 2) (hg.const_mul 2)]
  apply integral_mono hf ((hfg.const_mul 2).add (hg.const_mul 2))
  intro x
  dsimp
  nlinarith [sq_nonneg (f x + 2 * g x)]

theorem compact_of_subset {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo 0 1) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (hf.trans Ioo_subset_Icc_self)

theorem deriv_add_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x := by
  funext x
  exact deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)

theorem second_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

theorem perturb (W : ℝ → ℝ) (hW : IsSmoothCompactSupport W) (ε B : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ → ℝ, IsSmoothCompactSupport U ∧
      h1Sq (fun x => U x - W x) ≤ ε ^ 2 ∧ B < l2Sq (iteratedDeriv 2 U) := by
  let M := energy profile + energy (deriv profile)
  let a := Real.sqrt (ε ^ 2 / (M + 1))
  have hM : 0 ≤ M := add_nonneg (energy_nonneg _) (energy_nonneg _)
  have hM1 : 0 < M + 1 := by linarith
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos (sq_pos_of_pos hε) hM1)
  have ha_sq : a ^ 2 * (M + 1) = ε ^ 2 := by
    dsimp only [a]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hM1.ne']
  let c := a ^ 2 * energy (deriv (deriv profile))
  have hc : 0 < c := mul_pos (sq_pos_of_pos ha) energy_curvature_pos
  let D := energy (deriv (deriv W))
  obtain ⟨r, hr⟩ := exists_gt (max 1 ((2 * (B + D)) / c))
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr.le
  have hr0 : 0 < r := by linarith
  have hlarge : 2 * (B + D) < r * c :=
    (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hr)
  -- The factor 1 / r compensates for the first derivative under dilation.
  let v := scaled profile (a / r) r
  have hv : ContDiff ℝ ∞ v := scaled_smooth profile_smooth _ _
  have hvs : tsupport v ⊆ Ioo 0 1 := scaled_support profile_support _ hr1
  let U := fun x => v x + W x
  have hU : ContDiff ℝ ∞ U := hv.add hW.1
  have hUs : tsupport U ⊆ Ioo 0 1 :=
    (tsupport_add v W).trans (union_subset hvs hW.2)
  have hv1 : deriv v = scaled (deriv profile) a r := by
    dsimp only [v]
    rw [scaled_deriv, div_mul_cancel₀ _ hr0.ne']
  have hv2 : deriv (deriv v) = scaled (deriv (deriv profile)) (a * r) r := by
    rw [hv1, scaled_deriv]
  have herr : h1Sq v ≤ ε ^ 2 := by
    rw [h1Sq, l2Sq_eq_energy hvs, l2Sq_eq_energy (tsupport_deriv_subset.trans hvs), hv1]
    dsimp only [v]
    rw [scaled_energy _ _ hr0, scaled_energy _ _ hr0]
    have hdiv (b : ℝ) (hb : 0 ≤ b) : b / r ≤ b :=
      (div_le_iff₀ hr0).2 (by simpa using mul_le_mul_of_nonneg_left hr1 hb)
    have hcoef : (a / r) ^ 2 / r ≤ a ^ 2 :=
      (hdiv _ (sq_nonneg _)).trans
        (pow_le_pow_left₀ (by positivity) (hdiv _ ha.le) 2)
    calc
      _ ≤ a ^ 2 * energy profile + a ^ 2 * energy (deriv profile) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef (energy_nonneg _))
          (mul_le_mul_of_nonneg_right (hdiv _ (sq_nonneg _)) (energy_nonneg _))
      _ = a ^ 2 * M := by rw [mul_add]
      _ ≤ ε ^ 2 := by nlinarith [sq_nonneg a]
  have hvlarge : energy (deriv (deriv v)) = r * c := by
    rw [hv2, scaled_energy _ _ hr0]
    dsimp only [c]
    field_simp
  have hU2 : deriv (deriv U) = fun x => deriv (deriv v) x + deriv (deriv W) x := by
    dsimp only [U]
    rw [deriv_add_eq hv hW.1, deriv_add_eq (smooth_deriv hv) (smooth_deriv hW.1)]
  have hbound : energy (deriv (deriv v)) ≤ 2 * energy (deriv (deriv U)) + 2 * D := by
    rw [hU2]
    exact energy_add_bound
      (integrable_sq (smooth_deriv (smooth_deriv hv)).continuous (compact_of_subset hvs).deriv.deriv)
      (integrable_sq (smooth_deriv (smooth_deriv hW.1)).continuous
        (compact_of_subset hW.2).deriv.deriv)
      (by
        have hi := integrable_sq (smooth_deriv (smooth_deriv hU)).continuous
          (compact_of_subset hUs).deriv.deriv
        rwa [hU2] at hi)
  refine ⟨U, ⟨hU, hUs⟩, ?_, ?_⟩
  · simpa [U] using herr
  · rw [second_eq, l2Sq_eq_energy (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hUs))]
    rw [hvlarge] at hbound
    linarith

theorem schedules : ∀ (W : ℝ → ℝ), IsSmoothCompactSupport W →
    ∀ (ε : ℕ → ℝ), (∀ n : ℕ, 0 < ε n) →
    ∀ (B : ℕ → ℝ), ∃ (Wn : ℕ → ℝ → ℝ), ∀ n : ℕ,
      IsSmoothCompactSupport (Wn n) ∧
      h1Sq (fun x => Wn n x - W x) ≤ (ε n) ^ 2 ∧
      B n < l2Sq (iteratedDeriv 2 (Wn n)) := by
  intro W hW ε hε B
  choose Wn hWn using fun n => perturb W hW (ε n) (B n) (hε n)
  exact ⟨Wn, hWn⟩

end OMA.Laplacian132087

open OMA.S_mo_132087

theorem OMA.solution : type_of% @OMA.S_mo_132087.main := by
  refine ⟨Laplacian132087.schedules, ?_⟩
  rintro ⟨Φ, hΦ⟩
  let W : ℝ → ℝ := fun _ => 0
  have hW : IsSmoothCompactSupport W := by
    refine ⟨contDiff_const, ?_⟩
    simp [W]
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Wn, hWn⟩ :=
    Laplacian132087.schedules W hW ε hε (Φ (h1Sq W) (l2Sq (deriv W)) ε)
  exact (not_lt_of_ge (hΦ W hW ε hε hlim Wn (fun n => (hWn n).1)
    (fun n => (hWn n).2.1) 0)) (hWn 0).2.2
