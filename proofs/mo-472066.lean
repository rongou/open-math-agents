import OMAStatements.S_mo_472066

namespace OMA.MO472066

open OMA.S_mo_472066 Set Filter
open scoped ContDiff Interval Topology

/- The coefficients are the Poincaré coefficient times an oscillatory exponential. -/

noncomputable def gap (x : Plane) : ℝ := 1 - ‖x‖ ^ 2

noncomputable def radialLog (x : Plane) : ℝ := Real.log 4 - 2 * Real.log (gap x)

def frequency (n : ℕ) : ℝ := (n : ℝ) + 1

noncomputable def coordinate : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.basisFun (Fin 2) ℝ i

noncomputable def wiggle (n : ℕ) (x : Plane) : ℝ :=
  (Real.cos (frequency n * coordinate x) - 1) / frequency n ^ 2

noncomputable def base (x : Plane) : ℝ := Real.exp (radialLog x)

noncomputable def coefficient (n : ℕ) (x : Plane) : ℝ :=
  Real.exp (radialLog x + wiggle n x)

lemma disk_open : IsOpen disk := Metric.isOpen_ball

lemma disk_norm {x : Plane} (hx : x ∈ disk) : ‖x‖ < 1 := by
  simpa [disk, Metric.mem_ball, dist_zero_right] using hx

lemma gap_pos {x : Plane} (hx : x ∈ disk) : 0 < gap x := by
  unfold gap
  have hn := disk_norm hx
  nlinarith [norm_nonneg x]

lemma gap_le_one (x : Plane) : gap x ≤ 1 := by unfold gap; nlinarith

lemma gap_smooth {r : ℕ∞ω} : ContDiff ℝ r gap := by
  exact contDiff_const.sub (contDiff_id.norm_sq ℝ)

lemma radial_smooth {r : ℕ∞ω} : ContDiffOn ℝ r radialLog disk := by
  exact contDiffOn_const.sub (contDiffOn_const.mul
    (gap_smooth.contDiffOn.log fun x hx => (gap_pos hx).ne'))

lemma base_smooth {r : ℕ∞ω} : ContDiffOn ℝ r base disk := radial_smooth.exp

lemma wiggle_smooth {r : ℕ∞ω} (n : ℕ) : ContDiff ℝ r (wiggle n) := by
  unfold wiggle
  fun_prop

lemma coefficient_smooth {r : ℕ∞ω} (n : ℕ) : ContDiffOn ℝ r (coefficient n) disk :=
  (radial_smooth.add (wiggle_smooth n).contDiffOn).exp

lemma frequency_ge (n : ℕ) : 1 ≤ frequency n := by unfold frequency; linarith [Nat.cast_nonneg (α := ℝ) n]

lemma frequency_ne (n : ℕ) : frequency n ≠ 0 := by linarith [frequency_ge n]

lemma wiggle_bounds (n : ℕ) (x : Plane) :
    -2 / frequency n ^ 2 ≤ wiggle n x ∧ wiggle n x ≤ 0 := by
  constructor
  · exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (frequency n * coordinate x)]) (sq_nonneg _)
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) (sq_nonneg _)

lemma wiggle_ge (n : ℕ) (x : Plane) : -2 ≤ wiggle n x := by
  refine le_trans ?_ (wiggle_bounds n x).1
  apply (le_div_iff₀ (sq_pos_of_ne_zero (frequency_ne n))).2
  nlinarith [frequency_ge n, sq_nonneg (frequency n - 1)]

lemma base_eq {x : Plane} (hx : x ∈ disk) : base x = 4 / gap x ^ 2 := by
  unfold base radialLog
  have hg := gap_pos hx
  have hlog : Real.log (gap x ^ 2) = 2 * Real.log (gap x) := by
    simpa only [Nat.cast_ofNat] using Real.log_pow (gap x) 2
  rw [← hlog, ← Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
    (pow_ne_zero _ hg.ne'), Real.exp_log (by positivity)]

lemma coeff_eq (n : ℕ) (x : Plane) : coefficient n x = base x * Real.exp (wiggle n x) := by
  exact Real.exp_add _ _

lemma base_ge {x : Plane} (hx : x ∈ disk) : 4 ≤ base x := by
  rw [base_eq hx]
  apply (le_div_iff₀ (sq_pos_of_ne_zero (gap_pos hx).ne')).2
  nlinarith [gap_pos hx, gap_le_one x, mul_nonneg (gap_pos hx).le (sub_nonneg.mpr (gap_le_one x))]

lemma line_smooth {r : ℕ∞ω} (x v : Plane) : ContDiff ℝ r (fun t : ℝ => x + t • v) := by
  fun_prop

/- Compute the Laplacian by restricting the logarithm to coordinate lines. -/

lemma line_second {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f disk)
    {x : Plane} (hx : x ∈ disk) (v : Plane) :
    iteratedFDeriv ℝ 2 f x ![v, v] =
      iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 := by
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let s : Set Plane := (fun y => x + y) ⁻¹' disk
  have hs : IsOpen s := disk_open.preimage (by fun_prop)
  have hd : ContDiffOn ℝ 2 (fun y => f (x + y)) s :=
    hf.comp (by fun_prop) fun _ h => h
  have hL : L 0 ∈ s := by change x + L 0 ∈ disk; simpa using hx
  have hh := L.iteratedFDerivWithin_comp_right hd hs.uniqueDiffOn
    (hs.preimage L.continuous).uniqueDiffOn hL (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen 2 (hs.preimage L.continuous) hL,
    iteratedFDerivWithin_of_isOpen 2 hs hL, map_zero, iteratedFDeriv_comp_add_left,
    add_zero] at hh
  change _ = iteratedDeriv 2 ((fun y => f (x + y)) ∘ L) 0
  rw [iteratedDeriv_eq_iteratedFDeriv, hh, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp [L]

lemma gap_line (x : Plane) (i : Fin 2) (t : ℝ) :
    gap (x + t • axis i) = gap x - 2 * x i * t - t ^ 2 := by
  have hn : ‖axis i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i
  unfold gap
  rw [norm_add_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right, show inner ℝ x (axis i) = x i from EuclideanSpace.inner_basisFun_real (Fin 2) x i]
  ring

def radialDenom (r a t : ℝ) : ℝ := r - 2 * a * t - t ^ 2

noncomputable def radialLine (r a t : ℝ) : ℝ := Real.log 4 - 2 * Real.log (radialDenom r a t)

lemma deriv_radialDenom (r a t : ℝ) :
    HasDerivAt (radialDenom r a) (-2 * a - 2 * t) t := by
  have h := (((hasDerivAt_id t).const_mul (2 * a)).const_sub r).sub ((hasDerivAt_id t).pow 2)
  have h' : HasDerivAt (radialDenom r a) (-(2 * a * 1) - 2 * t * 1) t := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] using! h
  convert h' using 1
  ring

lemma deriv_radialLine (r a t : ℝ) (ht : radialDenom r a t ≠ 0) :
    HasDerivAt (radialLine r a) ((4 * a + 4 * t) / radialDenom r a t) t := by
  have h : HasDerivAt (radialLine r a) (-(2 * ((-2 * a - 2 * t) / radialDenom r a t))) t :=
    (((deriv_radialDenom r a t).log ht).const_mul 2).const_sub (Real.log 4)
  convert h using 1
  ring

lemma radialLine_deriv_zero (r a : ℝ) (hr : 0 < r) :
    deriv (radialLine r a) 0 = 4 * a / r := by
  simpa [radialDenom] using (deriv_radialLine r a 0 (by simpa [radialDenom] using hr.ne')).deriv

lemma radialLine_second (r a : ℝ) (hr : 0 < r) :
    iteratedDeriv 2 (radialLine r a) 0 = 4 / r + 8 * a ^ 2 / r ^ 2 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < radialDenom r a t := by
    have hc : Continuous (radialDenom r a) := by unfold radialDenom; fun_prop
    exact hc.continuousAt (eventually_gt_nhds (by simpa [radialDenom] using hr))
  have he : deriv (radialLine r a) =ᶠ[𝓝 0] fun t => (4 * a + 4 * t) / radialDenom r a t :=
    hpos.mono fun t ht => (deriv_radialLine r a t ht.ne').deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, he.deriv_eq]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).const_add (4 * a)).div
    (deriv_radialDenom r a 0) (by simpa [radialDenom] using hr.ne')
  have hh := hd.deriv
  change deriv (fun t => (4 * a + 4 * t) / radialDenom r a t) 0 = _ at hh
  rw [hh]
  simp [radialDenom]
  field_simp
  ring

lemma radial_axis_line (x : Plane) (i : Fin 2) :
    (fun t : ℝ => radialLog (x + t • axis i)) = radialLine (gap x) (x i) := by
  funext t
  simp [radialLog, radialLine, radialDenom, gap_line]

lemma coordinate_line (x : Plane) (v : Plane) (t : ℝ) :
    coordinate (x + t • v) = coordinate x + t * coordinate v := by
  simp [smul_eq_mul]

noncomputable def cosineLine (k a b t : ℝ) : ℝ := (Real.cos (k * (a + t * b)) - 1) / k ^ 2

lemma deriv_cosineLine (k a b t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (cosineLine k a b) (-(b / k) * Real.sin (k * (a + t * b))) t := by
  have h := (((((hasDerivAt_id t).mul_const b).const_add a).const_mul k).cos.sub_const 1).div_const (k ^ 2)
  have h' : HasDerivAt (cosineLine k a b)
      (-Real.sin (k * (a + t * b)) * (k * b) / k ^ 2) t := by
    simpa only [id_eq, one_mul] using! h
  convert h' using 1
  field_simp

lemma cosineLine_second (k a b t : ℝ) (hk : k ≠ 0) :
    iteratedDeriv 2 (cosineLine k a b) t = -b ^ 2 * Real.cos (k * (a + t * b)) := by
  have hd : deriv (cosineLine k a b) = fun z => -(b / k) * Real.sin (k * (a + z * b)) :=
    funext fun z => (deriv_cosineLine k a b z hk).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd]
  have h := (((((hasDerivAt_id t).mul_const b).const_add a).const_mul k).sin).const_mul (-(b / k))
  have hh := h.deriv
  simp only [id_eq] at hh
  rw [hh]
  simp
  field_simp

lemma wiggle_line (n : ℕ) (x v : Plane) :
    (fun t : ℝ => wiggle n (x + t • v)) =
      cosineLine (frequency n) (coordinate x) (coordinate v) := by
  funext t
  simp [wiggle, cosineLine, coordinate_line]

lemma axis_zero : coordinate (axis 0) = 1 := by
  simp [coordinate, axis, EuclideanSpace.basisFun_apply]

lemma axis_one : coordinate (axis 1) = 0 := by
  simp [coordinate, axis, EuclideanSpace.basisFun_apply]

lemma laplace_radial (x : Plane) (hx : x ∈ disk) :
    InnerProductSpace.laplacianWithin radialLog disk x = 2 * base x := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
    disk_open.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  simp only [iteratedFDerivWithin_of_isOpen 2 disk_open hx]
  change iteratedFDeriv ℝ 2 radialLog x ![axis 0, axis 0] +
    iteratedFDeriv ℝ 2 radialLog x ![axis 1, axis 1] = _
  rw [line_second radial_smooth hx, line_second radial_smooth hx, radial_axis_line, radial_axis_line,
    radialLine_second _ _ (gap_pos hx), radialLine_second _ _ (gap_pos hx), base_eq hx]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  field_simp [(gap_pos hx).ne']
  unfold gap
  rw [hn]
  ring

lemma laplace_wiggle (n : ℕ) (x : Plane) (hx : x ∈ disk) :
    InnerProductSpace.laplacianWithin (wiggle n) disk x =
      -Real.cos (frequency n * coordinate x) := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
    disk_open.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  simp only [iteratedFDerivWithin_of_isOpen 2 disk_open hx]
  change iteratedFDeriv ℝ 2 (wiggle n) x ![axis 0, axis 0] +
    iteratedFDeriv ℝ 2 (wiggle n) x ![axis 1, axis 1] = _
  rw [line_second (wiggle_smooth n).contDiffOn hx,
    line_second (wiggle_smooth n).contDiffOn hx, wiggle_line, wiggle_line, cosineLine_second _ _ _ _ (frequency_ne n),
    cosineLine_second _ _ _ _ (frequency_ne n), axis_zero, axis_one]
  simp

lemma curvature_eq (n : ℕ) (x : Plane) (hx : x ∈ disk) :
    curvature (coefficient n) x =
      -(2 * base x - Real.cos (frequency n * coordinate x)) / (2 * coefficient n x) := by
  have he : (fun y => Real.log (coefficient n y)) = radialLog + wiggle n := by
    funext y
    simp [coefficient]
  unfold curvature
  rw [he, (radial_smooth x hx).laplacianWithin_add
    ((wiggle_smooth n).contDiffOn x hx) disk_open.uniqueDiffOn hx,
    laplace_radial _ hx, laplace_wiggle _ _ hx]
  ring

lemma curvature_bounds (n : ℕ) (x : Plane) (hx : x ∈ disk) :
    -(2 * Real.exp 2) ≤ curvature (coefficient n) x ∧ curvature (coefficient n) x ≤ -(1 / 2) := by
  have hp := base_ge hx
  have hq : 0 < coefficient n x := Real.exp_pos _
  have h₁ := Real.neg_one_le_cos (frequency n * coordinate x)
  have h₂ := Real.cos_le_one (frequency n * coordinate x)
  have hexp : Real.exp (wiggle n x) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (wiggle_bounds n x).2
  have hexp' : 1 ≤ Real.exp 2 * Real.exp (wiggle n x) := by
    rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
    linarith [wiggle_ge n x]
  have hq₁ : coefficient n x ≤ base x := by
    rw [coeff_eq]
    nlinarith
  have hq₂ : base x ≤ Real.exp 2 * coefficient n x := by
    rw [coeff_eq]
    calc
      base x = base x * 1 := by ring
      _ ≤ base x * (Real.exp 2 * Real.exp (wiggle n x)) :=
        mul_le_mul_of_nonneg_left hexp' (by linarith)
      _ = _ := by ring
  rw [curvature_eq n x hx]
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith
  · apply (div_le_iff₀ (by positivity)).2
    linarith


/- Length controls both Euclidean distance and the change in the logarithmic boundary function. -/

noncomputable def scale : ℝ := Real.exp (-1)

lemma scale_pos : 0 < scale := Real.exp_pos _

lemma sqrt_coefficient (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    √(coefficient n x) = 2 * Real.exp (wiggle n x / 2) / gap x := by
  have hg := gap_pos hx
  have he : Real.exp (wiggle n x / 2) ^ 2 = Real.exp (wiggle n x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  have hc : 0 < coefficient n x := Real.exp_pos _
  rw [Real.sq_sqrt hc.le, coeff_eq, base_eq hx, div_pow, mul_pow, he]
  ring

lemma sqrt_lower (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    2 * scale / gap x ≤ √(coefficient n x) := by
  rw [sqrt_coefficient n hx]
  apply div_le_div_of_nonneg_right _ (gap_pos hx).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [wiggle_ge n x])

lemma sqrt_upper (n : ℕ) {x : Plane} (hx : x ∈ disk) :
    √(coefficient n x) ≤ 2 / gap x := by
  rw [sqrt_coefficient n hx]
  apply div_le_div_of_nonneg_right _ (gap_pos hx).le
  have he : Real.exp (wiggle n x / 2) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith [(wiggle_bounds n x).2]
  linarith

abbrev unitInterval : Set ℝ := Icc 0 1

noncomputable def velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t : ℝ) : E := derivWithin γ unitInterval t

noncomputable def speed (n : ℕ) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  √(coefficient n (γ t)) * ‖velocity γ t‖

def admissible (x y : Plane) (γ : ℝ → Plane) : Prop :=
  ContDiffOn ℝ 1 γ unitInterval ∧ MapsTo γ unitInterval disk ∧ γ 0 = x ∧ γ 1 = y

noncomputable def lengths (n : ℕ) (x y : Plane) : Set ℝ :=
  {L | ∃ γ : ℝ → Plane, admissible x y γ ∧ (∫ t in (0 : ℝ)..1, speed n γ t) = L}

lemma velocity_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ unitInterval) :
    ContinuousOn (velocity γ) unitInterval :=
  (hγ.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn

lemma speed_continuous {n : ℕ} {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ unitInterval)
    (hd : MapsTo γ unitInterval disk) : ContinuousOn (speed n γ) unitInterval :=
  ((((coefficient_smooth (r := 1) n).continuousOn.comp hγ.continuousOn hd).sqrt).mul
    (velocity_continuous hγ).norm)

lemma endpoint_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ : ℝ → E} {F : ℝ → ℝ} {c : ℝ} (hγ : ContDiffOn ℝ 1 γ unitInterval)
    (hF : ContinuousOn F unitInterval) (hc : 0 ≤ c)
    (h : ∀ t ∈ unitInterval, c * ‖velocity γ t‖ ≤ F t) :
    c * ‖γ 1 - γ 0‖ ≤ ∫ t in (0 : ℝ)..1, F t := by
  have h₀ : (∫ t in (0 : ℝ)..1, velocity γ t) = γ 1 - γ 0 :=
    intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hγ zero_le_one
  calc
    c * ‖γ 1 - γ 0‖ ≤ c * (∫ t in (0 : ℝ)..1, ‖velocity γ t‖) := by
      rw [← h₀]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one) hc
    _ ≤ ∫ t in (0 : ℝ)..1, F t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (velocity_continuous hγ).norm).intervalIntegrable_of_Icc zero_le_one)
        (hF.intervalIntegrable_of_Icc zero_le_one) h

lemma path_dist_lower {n : ℕ} {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ unitInterval)
    (hd : MapsTo γ unitInterval disk) :
    scale * dist (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, speed n γ t := by
  rw [dist_comm, dist_eq_norm]
  apply endpoint_bound hγ (speed_continuous hγ hd) scale_pos.le
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (sqrt_lower n (hd ht))
  apply (le_div_iff₀ (gap_pos (hd ht))).2
  nlinarith [mul_le_mul_of_nonneg_left (gap_le_one (γ t)) scale_pos.le, scale_pos]

lemma log_gap_smooth : ContDiffOn ℝ 1 (fun x => Real.log (gap x)) disk :=
  gap_smooth.contDiffOn.log fun _ hx => (gap_pos hx).ne'

lemma path_log_lower {n : ℕ} {γ : ℝ → Plane} (hγ : ContDiffOn ℝ 1 γ unitInterval)
    (hd : MapsTo γ unitInterval disk) :
    scale * |Real.log (gap (γ 1)) - Real.log (gap (γ 0))| ≤
      ∫ t in (0 : ℝ)..1, speed n γ t := by
  change scale * ‖(fun t => Real.log (gap (γ t))) 1 -
    (fun t => Real.log (gap (γ t))) 0‖ ≤ _
  apply endpoint_bound (log_gap_smooth.comp hγ hd) (speed_continuous hγ hd) scale_pos.le
  intro t ht
  have hv : HasDerivWithinAt γ (velocity γ t) unitInterval t :=
    ((hγ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hg := gap_pos (hd ht)
  have h := (hv.norm_sq.const_sub 1).log hg.ne'
  have hvel : velocity (fun t => Real.log (gap (γ t))) t =
      -(2 * inner ℝ (γ t) (velocity γ t)) / gap (γ t) :=
    h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hi : |inner ℝ (γ t) (velocity γ t)| ≤ ‖velocity γ t‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right (disk_norm (hd ht)).le (norm_nonneg (velocity γ t)))
  change scale * ‖velocity (fun t => Real.log (gap (γ t))) t‖ ≤ _
  rw [hvel, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    scale * (2 * |inner ℝ (γ t) (velocity γ t)| / gap (γ t)) ≤
        scale * (2 * ‖velocity γ t‖ / gap (γ t)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by norm_num)) hg.le) scale_pos.le
    _ = (2 * scale / gap (γ t)) * ‖velocity γ t‖ := by ring
    _ ≤ speed n γ t := mul_le_mul_of_nonneg_right (sqrt_lower n (hd ht)) (norm_nonneg _)

lemma segment_admissible {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    admissible x y (fun t : ℝ => x + t • (y - x)) := by
  refine ⟨(line_smooth x (y - x)).contDiffOn, ?_, by simp, by simp⟩
  intro t ht
  exact (convex_ball (0 : Plane) 1).add_smul_sub_mem hx hy ht

lemma lengths_nonempty (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    (lengths n x y).Nonempty :=
  ⟨_, _, segment_admissible hx hy, rfl⟩

lemma lengths_bddBelow (n : ℕ) (x y : Plane) : BddBelow (lengths n x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, ⟨hγ, hd, _, _⟩, rfl⟩
  exact le_trans (mul_nonneg scale_pos.le dist_nonneg) (path_dist_lower hγ hd)

lemma length_eq (n : ℕ) (x y : Plane) :
    lengthDistance (coefficient n) x y = sInf (lengths n x y) := by
  simp only [lengthDistance, lengths, admissible, speed, velocity, and_assoc, eq_comm]

lemma length_lower (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) :
    scale * dist x y ≤ lengthDistance (coefficient n) x y ∧
    scale * |Real.log (gap y) - Real.log (gap x)| ≤ lengthDistance (coefficient n) x y := by
  rw [length_eq]
  constructor <;> apply le_csInf (lengths_nonempty n hx hy)
  · rintro _ ⟨γ, ⟨hγ, hd, hxγ, hyγ⟩, rfl⟩
    simpa only [hxγ, hyγ] using path_dist_lower (n := n) hγ hd
  · rintro _ ⟨γ, ⟨hγ, hd, hxγ, hyγ⟩, rfl⟩
    simpa only [hxγ, hyγ] using path_log_lower (n := n) hγ hd

lemma length_upper (n : ℕ) {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk)
    {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) (hRx : ‖x‖ ≤ R) (hRy : ‖y‖ ≤ R) :
    lengthDistance (coefficient n) x y ≤ (2 / (1 - R ^ 2)) * dist x y := by
  let γ : ℝ → Plane := fun t => x + t • (y - x)
  have had : admissible x y γ := segment_admissible hx hy
  have hg : 0 < 1 - R ^ 2 := by nlinarith
  rw [length_eq]
  refine (csInf_le (lengths_bddBelow n x y) (show (∫ t in (0 : ℝ)..1, speed n γ t) ∈ lengths n x y
    from ⟨γ, had, rfl⟩)).trans ?_
  rw [← show (∫ _t in (0 : ℝ)..1, (2 / (1 - R ^ 2)) * dist x y) =
      (2 / (1 - R ^ 2)) * dist x y by simp]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((speed_continuous had.1 had.2.1).intervalIntegrable_of_Icc zero_le_one)
    (continuousOn_const.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have hder : velocity γ t = y - x := by
    have h := (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
      (s := unitInterval)
    simpa [velocity, γ] using h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hnt : ‖γ t‖ ≤ R := by
    have hxt : x ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right] using hRx
    have hyt : y ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall, dist_zero_right] using hRy
    have h := (convex_closedBall (0 : Plane) R).add_smul_sub_mem hxt hyt ht
    simpa [γ, Metric.mem_closedBall, dist_zero_right] using h
  have hgap : 1 - R ^ 2 ≤ gap (γ t) := by
    unfold gap
    nlinarith [norm_nonneg (γ t)]
  rw [speed, hder, dist_comm, dist_eq_norm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (sqrt_upper n (had.2.1 ht)).trans (div_le_div_of_nonneg_left (by norm_num) hg hgap)

lemma coefficient_complete (n : ℕ) : completeOnDisk (coefficient n) := by
  intro u hu hc
  have hcu : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc (scale * ε) (mul_pos scale_pos hε)
    refine ⟨N, fun i hi j hj => (mul_lt_mul_iff_right₀ scale_pos).mp ?_⟩
    exact (length_lower n (hu i) (hu j)).1.trans_lt (hN i hi j hj)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcu
  obtain ⟨N, hN⟩ := hc scale scale_pos
  have hgap : ∀ᶠ i in atTop, Real.exp (Real.log (gap (u N)) - 1) ≤ gap (u i) := by
    filter_upwards [eventually_ge_atTop N] with i hi
    have hs := (length_lower n (hu i) (hu N)).2.trans_lt (hN i hi N le_rfl)
    have hs' : |Real.log (gap (u N)) - Real.log (gap (u i))| < 1 :=
      (mul_lt_mul_iff_right₀ scale_pos).mp (by simpa using hs)
    apply (Real.le_log_iff_exp_le (gap_pos (hu i))).mp
    linarith [le_abs_self (Real.log (gap (u N)) - Real.log (gap (u i)))]
  have hclosed : IsClosed {z : Plane | Real.exp (Real.log (gap (u N)) - 1) ≤ gap z} :=
    isClosed_le continuous_const (gap_smooth (r := 1)).continuous
  have hpos := hclosed.mem_of_tendsto hx hgap
  have hxg : 0 < gap x := (Real.exp_pos _).trans_le hpos
  have hxnorm : ‖x‖ < 1 := by unfold gap at hxg; nlinarith [norm_nonneg x]
  have hxd : x ∈ disk := by simpa [disk, Metric.mem_ball, dist_zero_right] using hxnorm
  refine ⟨x, hxd, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let R := (‖x‖ + 1) / 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : R < 1 := by dsimp [R]; linarith
  have hRx : ‖x‖ < R := by dsimp [R]; linarith
  let C := 2 / (1 - R ^ 2)
  have hC : 0 < C := by
    have : 0 < 1 - R ^ 2 := by nlinarith
    dsimp [C]
    positivity
  have hnear : ∀ᶠ i in atTop, ‖u i‖ < R :=
    (continuous_norm.continuousAt.tendsto.comp hx) (eventually_lt_nhds hRx)
  have hdist := Metric.tendsto_nhds.mp hx (ε / C) (div_pos hε hC)
  filter_upwards [hnear, hdist] with i hi hei
  have hlo := (length_lower n (hu i) hxd).1
  have hup := length_upper n (hu i) hxd hR hR' hi.le hRx.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((mul_nonneg scale_pos.le dist_nonneg).trans hlo)]
  exact hup.trans_lt (by simpa [C, mul_comm] using (lt_div_iff₀ hC).mp hei)

lemma coefficient_metric (n : ℕ) : smoothMetric (coefficient n) :=
  ⟨coefficient_smooth n, fun _ _ => Real.exp_pos _, coefficient_complete n⟩


/- Pointwise convergence fixes the limit on the disk. Its second derivative at the origin
   differs from the second derivative of every member of the sequence. -/

lemma disk_zero : (0 : Plane) ∈ disk := by simp [disk]

lemma coefficient_limit (x : Plane) :
    Tendsto (fun n => coefficient n x) atTop (𝓝 (base x)) := by
  have hfreq : Tendsto frequency atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold frequency; linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsq : Tendsto (fun n => frequency n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hfreq
  have hlow : Tendsto (fun n => -2 / frequency n ^ 2) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hi.const_mul (-2)
  have hw : Tendsto (fun n => wiggle n x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (wiggle_bounds n x).1) (fun n => (wiggle_bounds n x).2)
  have h := (Real.continuous_exp.tendsto (radialLog x + 0)).comp (hw.const_add (radialLog x))
  change Tendsto (fun n => coefficient n x) atTop (𝓝 (Real.exp (radialLog x + 0))) at h
  simpa only [add_zero, base] using h

lemma second_exp {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    iteratedDeriv 2 (fun s => Real.exp (f s)) t =
      Real.exp (f t) * (iteratedDeriv 2 f t + (deriv f t) ^ 2) := by
  simp only [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have he : deriv (fun s => Real.exp (f s)) =ᶠ[𝓝 t] fun s => Real.exp (f s) * deriv f s :=
    (hf.eventually (by simp)).mono fun y hy =>
      (hy.differentiableAt (by norm_num)).hasDerivAt.exp.deriv
  have h₁ := (hf.differentiableAt (by norm_num)).hasDerivAt.exp
  have h₂ := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd := (h₁.mul h₂).deriv
  change deriv (fun s => Real.exp (f s) * deriv f s) t = _ at hd
  rw [he.deriv_eq, hd]
  ring

lemma origin_radial_line :
    (fun t : ℝ => radialLog (0 + t • axis 0)) = radialLine 1 0 := by
  simpa [gap] using radial_axis_line (0 : Plane) 0

lemma origin_radial_smooth : ContDiffAt ℝ 2 (radialLine 1 0) 0 := by
  have h : ContDiffAt ℝ 2 radialLog ((fun t : ℝ => (0 : Plane) + t • axis 0) 0) := by
    simpa using ((radial_smooth (r := 2)) 0 disk_zero).contDiffAt (disk_open.mem_nhds disk_zero)
  have h' := h.comp 0 (line_smooth (r := 2) (0 : Plane) (axis 0)).contDiffAt
  change ContDiffAt ℝ 2 (fun t : ℝ => radialLog (0 + t • axis 0)) 0 at h'
  rwa [origin_radial_line] at h'

lemma origin_cosine_smooth (n : ℕ) :
    ContDiffAt ℝ 2 (cosineLine (frequency n) 0 1) 0 := by
  unfold cosineLine
  fun_prop

lemma base_hessian :
    iteratedFDerivWithin ℝ 2 base disk 0 ![axis 0, axis 0] = 16 := by
  rw [iteratedFDerivWithin_of_isOpen 2 disk_open disk_zero,
    line_second base_smooth disk_zero]
  change iteratedDeriv 2 (fun t : ℝ => Real.exp (radialLog (0 + t • axis 0))) 0 = _
  have he : (fun t : ℝ => Real.exp (radialLog (0 + t • axis 0))) =
      fun t => Real.exp (radialLine 1 0 t) := by
    exact congrArg (fun f : ℝ → ℝ => fun t => Real.exp (f t)) origin_radial_line
  rw [he, second_exp origin_radial_smooth, radialLine_second _ _ (by norm_num),
    radialLine_deriv_zero _ _ (by norm_num)]
  norm_num [radialLine, radialDenom, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

lemma coefficient_hessian (n : ℕ) :
    iteratedFDerivWithin ℝ 2 (coefficient n) disk 0 ![axis 0, axis 0] = 12 := by
  rw [iteratedFDerivWithin_of_isOpen 2 disk_open disk_zero,
    line_second (coefficient_smooth n) disk_zero]
  change iteratedDeriv 2 (fun t : ℝ =>
    Real.exp (radialLog (0 + t • axis 0) + wiggle n (0 + t • axis 0))) 0 = _
  have hw : (fun t : ℝ => wiggle n (0 + t • axis 0)) = cosineLine (frequency n) 0 1 := by
    simpa only [map_zero, axis_zero] using wiggle_line n (0 : Plane) (axis 0)
  have he : (fun t : ℝ => Real.exp (radialLog (0 + t • axis 0) + wiggle n (0 + t • axis 0))) =
      fun t => Real.exp (radialLine 1 0 t + cosineLine (frequency n) 0 1 t) := by
    funext t
    exact congrArg₂ (fun a b => Real.exp (a + b)) (congrFun origin_radial_line t) (congrFun hw t)
  have hd := deriv_add (origin_radial_smooth.differentiableAt (by norm_num))
    ((origin_cosine_smooth n).differentiableAt (by norm_num))
  change deriv (fun t => radialLine 1 0 t + cosineLine (frequency n) 0 1 t) 0 = _ at hd
  rw [he, second_exp (origin_radial_smooth.add (origin_cosine_smooth n)),
    iteratedDeriv_fun_add origin_radial_smooth (origin_cosine_smooth n), hd,
    radialLine_second _ _ (by norm_num), cosineLine_second _ _ _ _ (frequency_ne n),
    radialLine_deriv_zero _ _ (by norm_num), (deriv_cosineLine _ _ _ _ (frequency_ne n)).deriv]
  norm_num [radialLine, radialDenom, cosineLine, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

lemma smooth_limit_apply {q : ℕ → Plane → ℝ} {f : Plane → ℝ} (h : smoothLocalLimit q f)
    (k : ℕ) {x : Plane} (hx : x ∈ disk) (v : Fin k → Plane) :
    Tendsto (fun n => iteratedFDerivWithin ℝ k (q n) disk x v) atTop
      (𝓝 (iteratedFDerivWithin ℝ k f disk x v)) := by
  have ht := (h k {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
    (mem_singleton x)
  exact ((continuous_eval_const v).tendsto _).comp ht

lemma no_smooth_limit {φ : ℕ → ℕ} {f : Plane → ℝ} (hφ : StrictMono φ) :
    ¬ smoothLocalLimit (fun n => coefficient (φ n)) f := by
  intro h
  have hef : EqOn f base disk := by
    intro x hx
    have hv := smooth_limit_apply h 0 hx (fun _ => (0 : Plane))
    simp only [iteratedFDerivWithin_zero_apply] at hv
    exact tendsto_nhds_unique hv ((coefficient_limit x).comp hφ.tendsto_atTop)
  have hv := smooth_limit_apply h 2 disk_zero ![axis 0, axis 0]
  rw [iteratedFDerivWithin_congr hef disk_zero 2, base_hessian] at hv
  simp only [coefficient_hessian] at hv
  have hbad : (12 : ℝ) = 16 := tendsto_nhds_unique tendsto_const_nhds hv
  norm_num at hbad

end OMA.MO472066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472066.main) := by
  intro h
  have hM : (1 / 2 : ℝ) ≤ 2 * Real.exp 2 := by
    have hx : (1 : ℝ) ≤ Real.exp 2 := by rw [← Real.exp_zero, Real.exp_le_exp]; norm_num
    linarith
  obtain ⟨φ, f, hφ, _, hf⟩ := h (1 / 2) (2 * Real.exp 2) (by norm_num) hM
    OMA.MO472066.coefficient OMA.MO472066.coefficient_metric OMA.MO472066.curvature_bounds
  exact OMA.MO472066.no_smooth_limit hφ hf
