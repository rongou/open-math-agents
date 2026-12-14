import OMAStatements.S_mo_142232
import Mathlib

-- Credit: @agi2029

/-!
Proof for mo-142232. The counterexample is `u = Re Φ(x + iy)` with
`Φ(z) = (1 - z) log (1 - z)`, harmonic in the half plane `Re z < 1`, which contains the open
disk. Its gradient is `Φ'(z) = -log (1 - z) - 1`, square integrable on the disk, and
`∂²u/∂x² = Re (1 - z)⁻¹`, whose square is not integrable near the boundary point `(1, 0)`.
On the circle `u` is Lipschitz in the angle, so its Gagliardo integrand is bounded.
-/

open Complex MeasureTheory Set Filter Topology

private noncomputable def Φ (z : ℂ) : ℂ := (1 - z) * Complex.log (1 - z)

private noncomputable def Φ1 (z : ℂ) : ℂ := -Complex.log (1 - z) - 1

private noncomputable def Φ2 (z : ℂ) : ℂ := (1 - z)⁻¹

private def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

private noncomputable def uu (p : ℝ × ℝ) : ℝ := (Φ (toC p)).re

private noncomputable def gg (θ : ℝ) : ℝ := uu (Real.cos θ, Real.sin θ)

/-! ### Complex derivatives -/

private lemma slit_of_re_lt {z : ℂ} (hz : z.re < 1) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by simp; linarith))

private lemma hasDerivAt_one_sub (z : ℂ) : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
  simpa using (hasDerivAt_id z).const_sub (1 : ℂ)

private lemma hasDerivAt_log_one_sub {z : ℂ} (hz : z.re < 1) :
    HasDerivAt (fun w : ℂ => Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
  (Complex.hasStrictDerivAt_log (slit_of_re_lt hz)).hasDerivAt.comp z (hasDerivAt_one_sub z)

private lemma hasDerivAt_Φ {z : ℂ} (hz : z.re < 1) : HasDerivAt Φ (Φ1 z) z := by
  have hne : (1 - z) ≠ 0 := slitPlane_ne_zero (slit_of_re_lt hz)
  have h3 := (hasDerivAt_one_sub z).mul (hasDerivAt_log_one_sub hz)
  have e1 : Φ = (fun w : ℂ => 1 - w) * fun w => Complex.log (1 - w) := by
    funext w
    simp [Φ]
  have e2 : Φ1 z = -1 * Complex.log (1 - z) + (1 - z) * ((1 - z)⁻¹ * -1) := by
    simp only [Φ1]
    rw [mul_inv_cancel_left₀ hne]
    ring
  rw [e1, e2]
  exact h3

private lemma hasDerivAt_Φ1 {z : ℂ} (hz : z.re < 1) : HasDerivAt Φ1 (Φ2 z) z := by
  have h3 := (hasDerivAt_log_one_sub hz).neg.sub_const 1
  have e : Φ2 z = -((1 - z)⁻¹ * -1) := by simp [Φ2]
  rw [e]
  exact h3

private lemma contDiffAt_Φ {z : ℂ} (hz : z.re < 1) {n : WithTop ℕ∞} : ContDiffAt ℂ n Φ z := by
  have h1 : ContDiffAt ℂ n (fun w : ℂ => 1 - w) z := contDiffAt_const.sub contDiffAt_id
  have h2 : ContDiffAt ℂ n (fun w : ℂ => Complex.log (1 - w)) z :=
    (Complex.contDiffAt_log (slit_of_re_lt hz)).comp z h1
  exact h1.mul h2

/-! ### Real partial derivatives of the real part of a holomorphic function -/

private lemma hasDerivAt_re_x {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (f ((t : ℂ) + (y : ℂ) * I)).re) f'.re x := by
  have hg : HasDerivAt (fun w : ℂ => w + (y : ℂ) * I) 1 (x : ℂ) :=
    (hasDerivAt_id _).add_const _
  have he : HasDerivAt (fun w : ℂ => f (w + (y : ℂ) * I)) f' (x : ℂ) := by
    have := HasDerivAt.comp (h := fun w : ℂ => w + (y : ℂ) * I) (x : ℂ) hf hg
    simpa [Function.comp_def] using this
  exact he.real_of_complex

private lemma hasDerivAt_re_y {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (f ((x : ℂ) + (t : ℂ) * I)).re) (f' * I).re y := by
  have hg : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
  have he : HasDerivAt (fun w : ℂ => f ((x : ℂ) + w * I)) (f' * I) (y : ℂ) := by
    have := HasDerivAt.comp (h := fun w : ℂ => (x : ℂ) + w * I) (y : ℂ) hf hg
    simpa [Function.comp_def] using this
  exact he.real_of_complex

private lemma toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by simp [toC]

private lemma toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by simp [toC]

private lemma dx_eq {p : ℝ × ℝ} (hp : p.1 < 1) :
    OMA.S_mo_142232.dx uu p = (Φ1 (toC p)).re := by
  have hz : (toC p).re < 1 := by rw [toC_re]; exact hp
  exact (hasDerivAt_re_x (f := Φ) (x := p.1) (y := p.2) (hasDerivAt_Φ hz)).deriv

private lemma dy_eq {p : ℝ × ℝ} (hp : p.1 < 1) :
    OMA.S_mo_142232.dy uu p = (Φ1 (toC p) * I).re := by
  have hz : (toC p).re < 1 := by rw [toC_re]; exact hp
  exact (hasDerivAt_re_y (f := Φ) (x := p.1) (y := p.2) (hasDerivAt_Φ hz)).deriv

private lemma dxx_eq {p : ℝ × ℝ} (hp : p.1 < 1) :
    OMA.S_mo_142232.dxx uu p = (Φ2 (toC p)).re := by
  have hev : (fun x => OMA.S_mo_142232.dx uu (x, p.2)) =ᶠ[𝓝 p.1]
      (fun t : ℝ => (Φ1 ((t : ℂ) + (p.2 : ℂ) * I)).re) := by
    filter_upwards [Iio_mem_nhds hp] with t ht
    exact dx_eq (p := (t, p.2)) ht
  have hz : ((p.1 : ℂ) + (p.2 : ℂ) * I).re < 1 := by simpa using hp
  show deriv (fun x => OMA.S_mo_142232.dx uu (x, p.2)) p.1 = _
  rw [hev.deriv_eq]
  exact (hasDerivAt_re_x (f := Φ1) (hasDerivAt_Φ1 hz)).deriv

private lemma dyy_eq {p : ℝ × ℝ} (hp : p.1 < 1) :
    OMA.S_mo_142232.dyy uu p = (Φ2 (toC p) * I * I).re := by
  have hev : (fun y => OMA.S_mo_142232.dy uu (p.1, y)) =ᶠ[𝓝 p.2]
      (fun t : ℝ => (Φ1 ((p.1 : ℂ) + (t : ℂ) * I) * I).re) :=
    Filter.Eventually.of_forall (fun t => dy_eq (p := (p.1, t)) hp)
  have hz : ((p.1 : ℂ) + (p.2 : ℂ) * I).re < 1 := by simpa using hp
  show deriv (fun y => OMA.S_mo_142232.dy uu (p.1, y)) p.2 = _
  rw [hev.deriv_eq]
  exact (hasDerivAt_re_y (f := fun w => Φ1 w * I) ((hasDerivAt_Φ1 hz).mul_const I)).deriv

/-! ### Continuity and smoothness -/

private lemma continuous_toC : Continuous toC := by
  unfold toC
  fun_prop

private lemma norm_wlog_le (w : ℂ) :
    ‖w * Complex.log w‖ ≤ |‖w‖ * Real.log ‖w‖| + Real.pi * ‖w‖ := by
  have h1 : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ |Real.log ‖w‖| + Real.pi := by gcongr; exact Complex.abs_arg_le_pi w
  rw [norm_mul, abs_mul, abs_norm]
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
  nlinarith [this]

private lemma tendsto_Φ_one : Tendsto Φ (𝓝 1) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ => |s * Real.log s| + Real.pi * s) :=
    (Real.continuous_mul_log.abs).add (continuous_const.mul continuous_id)
  have h1 : Tendsto (fun z : ℂ => ‖1 - z‖) (𝓝 1) (𝓝 0) := by
    have : Continuous (fun z : ℂ => ‖1 - z‖) := by fun_prop
    simpa using this.tendsto 1
  have hlim : Tendsto (fun z : ℂ => |‖1 - z‖ * Real.log ‖1 - z‖| + Real.pi * ‖1 - z‖)
      (𝓝 1) (𝓝 0) := by
    have := (hc.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  exact squeeze_zero_norm (fun z => norm_wlog_le (1 - z)) hlim

private lemma continuousAt_uu {p : ℝ × ℝ} (hp : p.1 < 1 ∨ (p.1 = 1 ∧ p.2 = 0)) :
    ContinuousAt uu p := by
  have hΦc : ContinuousAt Φ (toC p) := by
    rcases hp with hp | ⟨h1, h2⟩
    · have hz : (toC p).re < 1 := by rw [toC_re]; exact hp
      exact (hasDerivAt_Φ hz).continuousAt
    · have hz : toC p = 1 := by simp [toC, h1, h2]
      have hΦ1 : Φ 1 = 0 := by simp [Φ]
      rw [ContinuousAt, hz, hΦ1]
      exact tendsto_Φ_one
  have h2 : ContinuousAt (fun q => Φ (toC q)) p := hΦc.comp continuous_toC.continuousAt
  exact Complex.continuous_re.continuousAt.comp h2

private lemma continuousOn_uu : ContinuousOn uu OMA.S_mo_142232.closedDisk := by
  intro p hp
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_uu
  rcases lt_or_ge p.1 1 with h | h
  · exact Or.inl h
  · right
    have h1 : p.1 = 1 := by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]
    refine ⟨h1, ?_⟩
    rw [h1] at hp'
    nlinarith [sq_nonneg p.2]

private lemma contDiff_toC {n : WithTop ℕ∞} : ContDiff ℝ n toC := by
  have h : toC = (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) := by
    funext p
    simp [toC, Complex.equivRealProdCLM_symm_apply]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff

private lemma contDiffAt_uu {p : ℝ × ℝ} (hp : p.1 < 1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n uu p := by
  have hz : (toC p).re < 1 := by rw [toC_re]; exact hp
  have h1 : ContDiffAt ℝ n Φ (toC p) := (contDiffAt_Φ hz).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ n (fun q => Φ (toC q)) p := h1.comp p contDiff_toC.contDiffAt
  have h4 := Complex.reCLM.contDiff.contDiffAt.comp p h3
  convert h4 using 1
  funext q
  simp [uu]

private lemma fst_lt_of_mem {p : ℝ × ℝ} (hp : p ∈ OMA.S_mo_142232.openDisk) : p.1 < 1 := by
  have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  nlinarith [sq_nonneg p.2]

/-! ### Elementary bounds -/

private lemma slog_bound {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : |s * Real.log s| ≤ 2 := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  rcases le_or_gt s 1 with h1 | h1
  · have := Real.abs_log_mul_self_lt s h h1
    rw [mul_comm]
    linarith
  · have hl0 : 0 ≤ Real.log s := Real.log_nonneg h1.le
    have hl1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos h
    rw [abs_of_nonneg (mul_nonneg h0 hl0)]
    nlinarith

private lemma norm_Φ_le {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖w * Complex.log w‖ ≤ 2 + 2 * Real.pi := by
  have h1 := norm_wlog_le w
  have h2 := slog_bound (norm_nonneg w) hw
  have h3 : Real.pi * ‖w‖ ≤ Real.pi * 2 := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
  linarith

private lemma log_sq_bound {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (hs2 : s ≤ 2) :
    Real.log s ^ 2 ≤ 16 * a ^ (-(1 / 2 : ℝ)) + 1 := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hneg : 0 ≤ a ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos ha _).le
  rcases le_or_gt s 1 with hs1 | hs1
  · have ha1 : a ≤ 1 := le_trans has hs1
    have hlog : |Real.log s| ≤ |Real.log a| := by
      rw [abs_of_nonpos (Real.log_nonpos hs.le hs1), abs_of_nonpos (Real.log_nonpos ha.le ha1)]
      have := Real.log_le_log ha has
      linarith
    have key : |Real.log a * a ^ (1 / 4 : ℝ)| < 4 := by
      have := Real.abs_log_mul_self_rpow_lt a (1 / 4) ha ha1 (by norm_num)
      calc |Real.log a * a ^ (1 / 4 : ℝ)| < 1 / (1 / 4) := this
        _ = 4 := by norm_num
    have hb : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
    rw [abs_mul, abs_of_pos hb] at key
    have hsq : (a ^ (1 / 4 : ℝ)) ^ 2 = a ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      norm_num
    have hinv : a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha]
      norm_num
    have h0 : 0 ≤ |Real.log a| * a ^ (1 / 4 : ℝ) := by positivity
    have h2 : (|Real.log a| * a ^ (1 / 4 : ℝ)) ^ 2 ≤ 16 := by nlinarith
    rw [mul_pow, hsq] at h2
    have h3 : |Real.log a| ^ 2 ≤ 16 * a ^ (-(1 / 2 : ℝ)) := by
      have e : |Real.log a| ^ 2 = |Real.log a| ^ 2 * a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ)) := by
        rw [mul_assoc, hinv, mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right h2 hneg
    have h4 : Real.log s ^ 2 ≤ |Real.log a| ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlog 2
    linarith
  · have h0 : 0 < Real.log s := Real.log_pos hs1
    have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
    have : Real.log s ^ 2 ≤ 1 := by nlinarith
    linarith

/-! ### H¹ integrability -/

private lemma integrableOn_rpow_square :
    IntegrableOn (fun p : ℝ × ℝ => (200 : ℝ) + 32 * (1 - p.1) ^ (-(1 / 2 : ℝ)))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  have hg : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) (Ioo (-1 : ℝ) 1) := by
    have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 2 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 := (h0.comp_sub_left 1).symm
    have h2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      norm_num at h1 ⊢
      exact h1
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 h2)
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1 : ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hprod := hg.mul_prod hone
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
  have hprod' : IntegrableOn (fun p : ℝ × ℝ => (1 - p.1) ^ (-(1 / 2 : ℝ)))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    simp only [mul_one] at hprod
    exact hprod
  have hc : IntegrableOn (fun _ : ℝ × ℝ => (200 : ℝ)) (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    refine integrableOn_const ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [ENNReal.mul_eq_top]
  exact hc.add (hprod'.const_mul 32)

private lemma measurableSet_openDisk : MeasurableSet OMA.S_mo_142232.openDisk :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

private lemma openDisk_sub_square :
    OMA.S_mo_142232.openDisk ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  intro p hp
  have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma measurable_Φ : Measurable Φ := by
  unfold Φ
  exact (measurable_const.sub measurable_id).mul
    (Complex.measurable_log.comp (measurable_const.sub measurable_id))

private lemma measurable_Φ1 : Measurable Φ1 := by
  unfold Φ1
  exact ((Complex.measurable_log.comp (measurable_const.sub measurable_id)).neg).sub
    measurable_const

private lemma H1_bound {p : ℝ × ℝ} (hp : p ∈ OMA.S_mo_142232.openDisk) :
    (Φ (toC p)).re ^ 2 + (Φ1 (toC p)).re ^ 2 + (Φ1 (toC p) * I).re ^ 2 ≤
      200 + 32 * (1 - p.1) ^ (-(1 / 2 : ℝ)) := by
  have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  have hx : p.1 < 1 := fst_lt_of_mem hp
  set z := toC p with hzdef
  set w := 1 - z with hwdef
  have hnz : ‖z‖ ≤ 1 := by
    have h : ‖z‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, hzdef]
      exact Complex.normSq_add_mul_I p.1 p.2
    nlinarith [norm_nonneg z]
  have hw2 : ‖w‖ ≤ 2 := by
    calc ‖w‖ = ‖1 - z‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hwre : w.re = 1 - p.1 := by rw [hwdef, Complex.sub_re, Complex.one_re, hzdef, toC_re]
  have hwlo : 1 - p.1 ≤ ‖w‖ := by rw [← hwre]; exact Complex.re_le_norm w
  have ha : 0 < 1 - p.1 := by linarith
  -- the Φ term
  have hΦ : (Φ z).re ^ 2 ≤ 100 := by
    have h1 : ‖Φ z‖ ≤ 2 + 2 * Real.pi := norm_Φ_le hw2
    have h2 : |(Φ z).re| ≤ 10 := by
      have := Complex.abs_re_le_norm (Φ z)
      linarith [Real.pi_le_four]
    have := sq_abs (Φ z).re
    nlinarith [abs_nonneg (Φ z).re]
  -- the gradient term
  have hgrad : (Φ1 z).re ^ 2 + (Φ1 z * I).re ^ 2 = ‖Φ1 z‖ ^ 2 := by
    rw [Complex.mul_I_re, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlogw : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ |Real.log ‖w‖| + Real.pi := by gcongr; exact Complex.abs_arg_le_pi w
  have hΦ1 : ‖Φ1 z‖ ≤ |Real.log ‖w‖| + Real.pi + 1 := by
    have e : Φ1 z = -Complex.log w - 1 := rfl
    rw [e]
    calc ‖-Complex.log w - 1‖ ≤ ‖-Complex.log w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.log w‖ + 1 := by rw [norm_neg, norm_one]
      _ ≤ |Real.log ‖w‖| + Real.pi + 1 := by linarith
  have hL := log_sq_bound ha hwlo hw2
  have hLabs : |Real.log ‖w‖| ^ 2 ≤ 16 * (1 - p.1) ^ (-(1 / 2 : ℝ)) + 1 := by
    rw [sq_abs]; exact hL
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hΦ1sq : ‖Φ1 z‖ ^ 2 ≤ 32 * (1 - p.1) ^ (-(1 / 2 : ℝ)) + 52 := by
    have h0 : 0 ≤ ‖Φ1 z‖ := norm_nonneg _
    have hA : 0 ≤ |Real.log ‖w‖| := abs_nonneg _
    have h1 : ‖Φ1 z‖ ^ 2 ≤ (|Real.log ‖w‖| + Real.pi + 1) ^ 2 := pow_le_pow_left₀ h0 hΦ1 2
    nlinarith [sq_nonneg (|Real.log ‖w‖| - (Real.pi + 1))]
  rw [add_assoc, hgrad]
  linarith

private lemma integrableOn_H1 :
    IntegrableOn (fun p : ℝ × ℝ => (uu p) ^ 2 + (OMA.S_mo_142232.dx uu p) ^ 2 +
      (OMA.S_mo_142232.dy uu p) ^ 2) OMA.S_mo_142232.openDisk := by
  have hdom : IntegrableOn (fun p : ℝ × ℝ => (200 : ℝ) + 32 * (1 - p.1) ^ (-(1 / 2 : ℝ)))
      OMA.S_mo_142232.openDisk := integrableOn_rpow_square.mono_set openDisk_sub_square
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (Φ (toC p)).re ^ 2 + (Φ1 (toC p)).re ^ 2 + (Φ1 (toC p) * I).re ^ 2) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => Φ (toC p)) :=
      measurable_Φ.comp continuous_toC.measurable
    have hm2 : Measurable (fun p : ℝ × ℝ => Φ1 (toC p)) :=
      measurable_Φ1.comp continuous_toC.measurable
    exact ((Complex.measurable_re.comp hm1).pow_const 2).add
      ((Complex.measurable_re.comp hm2).pow_const 2) |>.add
      ((Complex.measurable_re.comp (hm2.mul_const I)).pow_const 2)
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      (Φ (toC p)).re ^ 2 + (Φ1 (toC p)).re ^ 2 + (Φ1 (toC p) * I).re ^ 2)
      OMA.S_mo_142232.openDisk := by
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_openDisk (fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact H1_bound hp
  refine hint.congr_fun (fun p hp => ?_) measurableSet_openDisk
  have hx := fst_lt_of_mem hp
  simp only
  rw [dx_eq hx, dy_eq hx]
  rfl

/-! ### Boundary values -/

private lemma continuous_gg : Continuous gg := by
  have h : Continuous (fun θ : ℝ => (Real.cos θ, Real.sin θ)) := by fun_prop
  refine continuousOn_uu.comp_continuous h (fun θ => ?_)
  show Real.cos θ ^ 2 + Real.sin θ ^ 2 ≤ 1
  rw [Real.cos_sq_add_sin_sq]

private lemma gg_eq (θ : ℝ) : gg θ = (Φ (Complex.exp (θ * I))).re := by
  simp only [gg, uu, toC]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma gg_zero : gg 0 = 0 := by
  simp [gg, uu, toC, Φ]

private lemma gg_two_pi : gg (2 * Real.pi) = 0 := by
  simp [gg, uu, toC, Φ]

private lemma hasDerivAt_g {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    HasDerivAt gg ((Φ1 (Complex.exp (θ * I)) * (Complex.exp (θ * I) * I)).re) θ := by
  have hcos : Real.cos θ < 1 := by
    have hne : Real.cos θ ≠ 1 := by
      intro h
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1] at h
      linarith
    exact lt_of_le_of_ne (Real.cos_le_one θ) hne
  have hz : (Complex.exp (θ * I)).re < 1 := by rwa [Complex.exp_ofReal_mul_I_re]
  have he : HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (Complex.exp (θ * I) * I) θ := by
    have : HasDerivAt (fun w : ℂ => Complex.exp (w * I)) (Complex.exp (θ * I) * I) (θ : ℂ) := by
      simpa using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
    exact this.comp_ofReal
  have hc : HasDerivAt (fun t : ℝ => Φ (Complex.exp (t * I)))
      (Φ1 (Complex.exp (θ * I)) * (Complex.exp (θ * I) * I)) θ := by
    have := (hasDerivAt_Φ hz).comp θ he
    exact this
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hc
  have hfun : gg = fun t : ℝ => (Φ (Complex.exp (t * I))).re := funext gg_eq
  rw [hfun]
  simpa [Function.comp_def] using hr

private lemma deriv_bound (z : ℂ) (hz : ‖z‖ = 1) : |(Φ1 z * (z * I)).re| ≤ 16 := by
  set w := 1 - z with hw
  have hzw : z = 1 - w := by rw [hw]; ring
  have hΦ1 : Φ1 z = -Complex.log w - 1 := rfl
  have key : (Φ1 z * (z * I)).re = Complex.arg w - (w * Complex.log w).im - w.im := by
    have e : Φ1 z * (z * I) = (-Complex.log w - 1 + w * Complex.log w + w) * I := by
      rw [hΦ1]
      rw [hzw]
      ring
    rw [e, Complex.mul_I_re]
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.log_im]
    ring
  have hw2 : ‖w‖ ≤ 2 := by
    calc ‖w‖ = ‖1 - z‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  have h1 := abs_le.1 (Complex.abs_arg_le_pi w)
  have h2 := abs_le.1 (le_trans (Complex.abs_im_le_norm (w * Complex.log w)) (norm_Φ_le hw2))
  have h3 := abs_le.1 (le_trans (Complex.abs_im_le_norm w) hw2)
  have hpi := Real.pi_le_four
  rw [key, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private lemma gg_lip {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    |gg b - gg a| ≤ 16 * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope gg
    (fun θ => (Φ1 (Complex.exp (θ * I)) * (Complex.exp (θ * I) * I)).re) h
    continuous_gg.continuousOn
    (fun x hx => hasDerivAt_g (by linarith [hx.1]) (by linarith [hx.2]))
  have hbd := deriv_bound (Complex.exp (c * I)) (Complex.norm_exp_ofReal_mul_I c)
  rw [hc', abs_div, abs_of_pos (sub_pos.2 h), div_le_iff₀ (sub_pos.2 h)] at hbd
  exact hbd

private lemma sin_lower {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) : d ≤ Real.pi * Real.sin (d / 2) := by
  have hπ := Real.pi_pos
  have hs := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
  have e : 2 / Real.pi * (d / 2) = d / Real.pi := by field_simp
  rw [e, div_le_iff₀ hπ] at hs
  linarith

private lemma gg_chord {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
    (gg b - gg a) ^ 2 ≤ (16 * Real.pi) ^ 2 * Real.sin ((b - a) / 2) ^ 2 := by
  have h1 := gg_lip ha hab hb
  have h2 : |gg b - gg a| ≤ 16 * (2 * Real.pi - (b - a)) := by
    have e1 := gg_lip (le_trans ha hab) hb le_rfl
    have e2 := gg_lip le_rfl ha (le_trans hab hb)
    rw [gg_two_pi, zero_sub, abs_neg] at e1
    rw [gg_zero, sub_zero, sub_zero] at e2
    have f1 := abs_le.1 e1
    have f2 := abs_le.1 e2
    rw [abs_le]
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  have hX : |gg b - gg a| ≤ 16 * Real.pi * Real.sin ((b - a) / 2) := by
    rcases le_or_gt (b - a) Real.pi with hd | hd
    · have := sin_lower (sub_nonneg.2 hab) hd
      nlinarith
    · have hd2 : 2 * Real.pi - (b - a) ≤ Real.pi := by linarith
      have hd0 : 0 ≤ 2 * Real.pi - (b - a) := by linarith
      have := sin_lower hd0 hd2
      have e : Real.sin ((2 * Real.pi - (b - a)) / 2) = Real.sin ((b - a) / 2) := by
        have : (2 * Real.pi - (b - a)) / 2 = Real.pi - (b - a) / 2 := by ring
        rw [this, Real.sin_pi_sub]
      rw [e] at this
      nlinarith
  have hsq : (gg b - gg a) ^ 2 ≤ (16 * Real.pi * Real.sin ((b - a) / 2)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  calc (gg b - gg a) ^ 2 ≤ (16 * Real.pi * Real.sin ((b - a) / 2)) ^ 2 := hsq
    _ = (16 * Real.pi) ^ 2 * Real.sin ((b - a) / 2) ^ 2 := by ring

private lemma gagliardo_bound {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :
    (gg q.1 - gg q.2) ^ 2 / (4 * Real.sin ((q.1 - q.2) / 2) ^ 2) ≤ 1024 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
  have N : (gg q.1 - gg q.2) ^ 2 ≤ (16 * Real.pi) ^ 2 * Real.sin ((q.1 - q.2) / 2) ^ 2 := by
    rcases le_total q.2 q.1 with h | h
    · exact gg_chord h3 h h2
    · have := gg_chord h1 h h4
      have e1 : (gg q.1 - gg q.2) ^ 2 = (gg q.2 - gg q.1) ^ 2 := by ring
      have e2 : Real.sin ((q.1 - q.2) / 2) ^ 2 = Real.sin ((q.2 - q.1) / 2) ^ 2 := by
        have : (q.1 - q.2) / 2 = -((q.2 - q.1) / 2) := by ring
        rw [this, Real.sin_neg, neg_sq]
      rw [e1, e2]
      exact this
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  set S := Real.sin ((q.1 - q.2) / 2) ^ 2 with hS
  have hS0 : 0 ≤ S := sq_nonneg _
  rcases eq_or_lt_of_le hS0 with h | h
  · rw [← h, mul_zero, div_zero]
    norm_num
  · rw [div_le_iff₀ (by positivity)]
    have : (16 * Real.pi) ^ 2 * S ≤ 4096 * S := by
      have e : (16 * Real.pi) ^ 2 = 256 * Real.pi ^ 2 := by ring
      rw [e]
      nlinarith
    linarith

private lemma integrableOn_gagliardo :
    IntegrableOn (fun q : ℝ × ℝ => (gg q.1 - gg q.2) ^ 2 / (4 * Real.sin ((q.1 - q.2) / 2) ^ 2))
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have hfin : volume (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hmeas : Measurable (fun q : ℝ × ℝ =>
      (gg q.1 - gg q.2) ^ 2 / (4 * Real.sin ((q.1 - q.2) / 2) ^ 2)) := by
    have hc1 : Continuous (fun q : ℝ × ℝ => (gg q.1 - gg q.2) ^ 2) := by
      have := continuous_gg
      fun_prop
    have hc2 : Continuous (fun q : ℝ × ℝ => 4 * Real.sin ((q.1 - q.2) / 2) ^ 2) := by
      fun_prop
    exact hc1.measurable.div hc2.measurable
  refine Measure.integrableOn_of_bounded hfin hmeas.aestronglyMeasurable (M := 1024) ?_
  refine ae_restrict_of_forall_mem
    (measurableSet_Icc.prod measurableSet_Icc) (fun q hq => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact gagliardo_bound hq

/-! ### `∂²u/∂x²` is not square integrable -/

private lemma not_integrable_dxx :
    ¬ IntegrableOn (fun p : ℝ × ℝ => (OMA.S_mo_142232.dxx uu p) ^ 2)
      OMA.S_mo_142232.openDisk := by
  intro hI
  set T : Set (ℝ × ℝ) := {p | 1 / 2 < p.1 ∧ p.1 < 1 ∧ |p.2| < 1 - p.1} with hTdef
  have hTo : IsOpen T := by
    have h1 : IsOpen {p : ℝ × ℝ | 1 / 2 < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | |p.2| < 1 - p.1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.sub continuous_fst)
    exact h1.inter (h2.inter h3)
  have hTm : MeasurableSet T := hTo.measurableSet
  have hTsub : T ⊆ OMA.S_mo_142232.openDisk := by
    rintro p ⟨h1, h2, h3⟩
    show p.1 ^ 2 + p.2 ^ 2 < 1
    have : p.2 ^ 2 < (1 - p.1) ^ 2 := by
      have := abs_lt.1 h3
      nlinarith [this.1, this.2]
    nlinarith
  set h : ℝ × ℝ → ℝ := fun p => 1 / (4 * (1 - p.1) ^ 2) with hhdef
  have hbound : ∀ p ∈ T, h p ≤ (OMA.S_mo_142232.dxx uu p) ^ 2 := by
    rintro p ⟨h1, h2, h3⟩
    rw [dxx_eq h2]
    have hre : (Φ2 (toC p)).re = (1 - p.1) / ((1 - p.1) ^ 2 + p.2 ^ 2) := by
      simp only [Φ2]
      rw [Complex.inv_re, Complex.normSq_apply]
      simp [toC]
      ring
    rw [hre]
    have ha : 0 < 1 - p.1 := by linarith
    have hb : p.2 ^ 2 < (1 - p.1) ^ 2 := by
      have := abs_lt.1 h3
      nlinarith [this.1, this.2]
    have hden : 0 < (1 - p.1) ^ 2 + p.2 ^ 2 := by positivity
    have hk : 1 / (2 * (1 - p.1)) ≤ (1 - p.1) / ((1 - p.1) ^ 2 + p.2 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      nlinarith
    have hk2 := pow_le_pow_left₀ (by positivity) hk 2
    calc h p = (1 / (2 * (1 - p.1))) ^ 2 := by
          simp only [hhdef]
          field_simp
          ring
      _ ≤ _ := hk2
  have hhm : Measurable h := by
    simp only [hhdef]
    fun_prop
  have hIT : IntegrableOn h T := by
    refine Integrable.mono' (hI.mono_set hTsub) hhm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hTm (fun p hp => ?_)
    have h0 : 0 ≤ h p := by simp only [hhdef]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hbound p hp
  have hF : Integrable (T.indicator h) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hTm).2 hIT
  have hG := ((integrable_prod_iff hF.aestronglyMeasurable).1 hF).2
  have hGx : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      (∫ y, ‖T.indicator h (x, y)‖) = 1 / (2 * (1 - x)) := by
    intro x hx
    have hfun : (fun y => ‖T.indicator h (x, y)‖) =
        (Ioo (-(1 - x)) (1 - x)).indicator (fun _ => 1 / (4 * (1 - x) ^ 2)) := by
      funext y
      by_cases hy : y ∈ Ioo (-(1 - x)) (1 - x)
      · have hT : (x, y) ∈ T := ⟨hx.1, hx.2, abs_lt.2 hy⟩
        rw [indicator_of_mem hT, indicator_of_mem hy]
        have h0 : 0 ≤ 1 / (4 * (1 - x) ^ 2) := by positivity
        simp only [hhdef]
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
      · have hT : (x, y) ∉ T := fun hT => hy (abs_lt.1 hT.2.2)
        rw [indicator_of_notMem hT, indicator_of_notMem hy, norm_zero]
    rw [hfun, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]
    have ha : 0 < 1 - x := by linarith [hx.2]
    rw [max_eq_left (by linarith), smul_eq_mul]
    field_simp
    ring
  have hIoo : IntegrableOn (fun x : ℝ => 1 / (2 * (1 - x))) (Ioo (1 / 2 : ℝ) 1) :=
    hG.integrableOn.congr_fun (fun x hx => hGx x hx) measurableSet_Ioo
  have hII : IntervalIntegrable (fun x : ℝ => 1 / (2 * (1 - x))) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hIoo
  have hII2 : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) volume (1 / 2) 1 := by
    have := hII.const_mul (-2)
    refine this.congr ?_
    intro x _
    show -2 * (1 / (2 * (1 - x))) = (x - 1)⁻¹
    rcases eq_or_ne x 1 with hx | hx
    · subst hx; simp
    · have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      have h2 : x - 1 ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  rcases intervalIntegrable_sub_inv_iff.1 hII2 with h | h
  · norm_num at h
  · exact h Set.right_mem_uIcc

/-! ### The theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_142232.main := by
  refine ⟨uu, continuousOn_uu, ?_, ?_, integrableOn_H1, ?_, ?_, not_integrable_dxx⟩
  · intro p hp
    exact (contDiffAt_uu (fst_lt_of_mem hp)).contDiffWithinAt
  · intro p hp
    have hx := fst_lt_of_mem hp
    rw [dxx_eq hx, dyy_eq hx, mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.neg_re]
    ring
  · exact (continuous_gg.pow 2).integrableOn_Icc
  · exact integrableOn_gagliardo
