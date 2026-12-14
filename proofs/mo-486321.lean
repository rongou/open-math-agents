import OMAStatements.S_mo_486321

noncomputable section

open Filter Set HurwitzZeta MeasureTheory Asymptotics
open scoped Topology
open OMA.S_mo_486321

/-- The positive shift is implemented by deleting the first finitely many terms
of a Hurwitz zeta series whose parameter is in the fundamental interval. -/
private def shifted (a : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  hurwitzZeta a z - ∑ j ∈ Finset.range d, 1 / ((j : ℂ) + (a : ℂ)) ^ z

private theorem shifted_hasSum {a : ℝ} (ha : a ∈ Icc 0 1) (d : ℕ)
    {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (d : ℂ) + (a : ℂ)) ^ z)
      (shifted a d z) := by
  simpa [shifted, Nat.cast_add] using
    (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / ((n : ℂ) + (a : ℂ)) ^ z)
      d).2 (hasSum_hurwitzZeta_of_one_lt_re ha hz)

private theorem finitePart_diff {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range d, 1 / ((j : ℂ) + (a : ℂ)) ^ z) := by
  apply Differentiable.fun_sum
  intro j _
  have hj : (j : ℂ) + (a : ℂ) ≠ 0 := by
    intro h
    have eq := congrArg Complex.re h
    simp at eq
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith
  simp_rw [one_div, ← Complex.cpow_neg]
  have hn : Differentiable ℂ (fun z : ℂ ↦ -z) := differentiable_id.neg
  exact hn.const_cpow (Or.inl hj)

private theorem shifted_diff {a : ℝ} (ha : 0 < a) (d : ℕ) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (shifted a d) z :=
  (differentiableAt_hurwitzZeta a hz).sub ((finitePart_diff ha d) z)

private theorem zero_mul_tendsto {f : ℂ → ℂ} (h : ContinuousAt f 1) :
    Tendsto (fun s ↦ (s - 1) * f s) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have hsub : ContinuousAt (fun s : ℂ ↦ s - 1) 1 :=
    (continuousAt_id (x := (1 : ℂ))).sub continuousAt_const
  have hh : ContinuousAt (fun s ↦ (s - 1) * f s) 1 := hsub.mul h
  simpa using (hh.continuousWithinAt (s := {1}ᶜ)).tendsto

private theorem shifted_residue {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Tendsto (fun z ↦ (z - 1) * shifted a d z) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
  have hz := zero_mul_tendsto ((finitePart_diff ha d).continuous.continuousAt (x := 1))
  simpa only [sub_zero, shifted, mul_sub] using (hurwitzZeta_residue_one a).sub hz

private theorem double_diff : Differentiable ℂ (fun s : ℂ ↦ 2*s) :=
  differentiable_id.const_mul 2

private theorem shiftDouble_diff : Differentiable ℂ (fun s : ℂ ↦ 2*s-1) :=
  double_diff.sub_const 1

private def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

private theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem halfPlane_one : (1 : ℂ) ∈ halfPlane := by
  norm_num [halfPlane]

private theorem double_ne_one {s : ℂ} (hs : s ∈ halfPlane) : 2*s ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr
  change 1/2 < s.re at hs
  linarith

private theorem shiftDouble_ne_one {s : ℂ} (hs : s ≠ 1) : 2*s-1 ≠ 1 := by
  intro hh
  apply hs
  linear_combination hh / 2

private theorem scale_diff {ε : ℝ} (hε : 0 < ε) : Differentiable ℂ (scale ε) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  exact ((differentiable_id.const_mul (-2 : ℂ)).const_cpow (Or.inl hp)).mul
    (differentiable_id.neg.const_cpow (Or.inl he))

private theorem scale_one (ε : ℝ) :
    scale ε 1 = 1 / ((Real.pi : ℂ)^2 * (ε : ℂ)) := by
  rw [scale, mul_one, Complex.cpow_neg_one]
  rw [show (-2 : ℂ) = -(2 : ℕ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  rw [one_div, mul_inv]

private theorem base_hasSum {s : ℂ} (hs : 1 < s.re) :
    partialWave (3 / 4) s = shifted (3 / 4) 0 (2*s) := by
  have hz : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  simpa [partialWave] using
    (shifted_hasSum (a := 3 / 4) (by norm_num [mem_Icc]) 0 hz).tsum_eq

private theorem expansion_of_residue {f g : ℂ → ℂ} {c : ℂ}
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s)
    (hd : ∀ s ∈ halfPlane, s ≠ 1 → DifferentiableAt ℂ g s)
    (hc : Tendsto (fun s ↦ (s-1) * g s) (𝓝[≠] (1 : ℂ)) (𝓝 c)) :
    Expansion f c := by
  let G : ℂ → ℂ := Function.update (fun s ↦ (s-1) * g s) 1 c
  have hb : halfPlane ∈ 𝓝 (1 : ℂ) := halfPlane_open.mem_nhds halfPlane_one
  have hdG : DifferentiableOn ℂ G halfPlane := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb).mp
    refine ⟨?_, continuousAt_update_same.mpr hc⟩
    intro s hs
    have hne : s ≠ 1 := hs.2
    have hh := (differentiableAt_id.sub_const (1 : ℂ)).mul (hd s hs.1 hne)
    apply hh.differentiableWithinAt.congr
    · intro t ht
      exact Function.update_of_ne (show t ≠ 1 from ht.2) _ _
    · exact Function.update_of_ne hne _ _
  refine ⟨dslope G 1, (Complex.differentiableOn_dslope hb).mpr hdG, ?_⟩
  intro s hs
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [hfg s hs, dslope_of_ne _ hne, slope_def_field]
  simp only [G, Function.update_self, Function.update_of_ne hne]
  field_simp
  ring

private theorem expansion_mul {f A : ℂ → ℂ} {c : ℂ} (hf : Expansion f c)
    (hA : Differentiable ℂ A) : Expansion (fun s ↦ A s * f s) (A 1 * c) := by
  obtain ⟨F, hF, heq⟩ := hf
  have hb : halfPlane ∈ 𝓝 (1 : ℂ) := halfPlane_open.mem_nhds halfPlane_one
  have hsl := (Complex.differentiableOn_dslope hb).2 hA.differentiableOn
  refine ⟨fun s ↦ A s * F s + dslope A 1 s * c,
    (hA.differentiableOn.mul hF).add (hsl.mul_const c), ?_⟩
  intro s hs
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  simp only [heq s hs, dslope_of_ne _ hne, slope_def_field]
  ring

private theorem affine_hasSum {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun l : ℕ ↦ ((h * ((l : ℝ) + 5 / 2) : ℝ) : ℂ) ^ (-z))
      ((h : ℂ)^(-z) * shifted (1 / 2) 2 z) := by
  have H := (shifted_hasSum (a := 1/2) (by norm_num [mem_Icc]) 2 hz).mul_left ((h : ℂ)^(-z))
  apply H.congr_fun
  intro l
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hh.le (by positivity)]
  simp only [one_div, Complex.cpow_neg, Complex.ofReal_add, Complex.ofReal_natCast]
  norm_num
  ring_nf
  all_goals simp

private theorem affine_real_summable {h b : ℝ} (hh : 0 < h) (hb : 1 < b) :
    Summable (fun l : ℕ ↦ 1 / (h * ((l : ℝ) + 5 / 2)) ^ b) := by
  have H := (affine_hasSum hh (z := (b : ℂ)) (by simpa using hb)).summable.norm
  convert H using 1
  ext l
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp [Real.rpow_neg (by positivity : 0 ≤ h * ((l : ℝ) + 5 / 2)), one_div]

/-- Two elementary exponential inequalities bound the bracket uniformly. -/
private theorem kernel_bound {t : ℝ} (ht : 0 < t) : |kernel t| ≤ 1 / 2 := by
  have h₁ : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have h₂ : 0 < Real.exp t - 1 := ht.trans_le h₁
  have h₃ : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have h₄ : 0 < 1 - Real.exp (-t) := by
    have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    simpa using sub_pos.mpr this
  have he : 1 / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) + 1 := by
    rw [Real.exp_neg]
    field_simp [h₂.ne', (Real.exp_pos t).ne']
    ring
  have htop := one_div_le_one_div_of_le ht h₁
  have hbot := one_div_le_one_div_of_le h₄ h₃
  rw [he] at hbot
  rw [abs_le]
  unfold kernel
  constructor <;> linarith

private theorem angular_kernel_bound {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    |kernel t / (1 - Real.exp (-h * t))| ≤ (1 + 1 / (h * t)) / 2 := by
  have hp : 0 < h * t := mul_pos hh ht
  have hd : 0 < 1 - Real.exp (-h * t) := by
    have := Real.exp_lt_exp.mpr (show -h * t < 0 by linarith)
    simpa using sub_pos.mpr this
  have hexp : Real.exp (h * t) - 1 ≥ h * t := by linarith [Real.add_one_le_exp (h * t)]
  have he : 1 / (1 - Real.exp (-h * t)) = 1 + 1 / (Real.exp (h * t) - 1) := by
    rw [neg_mul, Real.exp_neg]
    field_simp [(hp.trans_le hexp).ne', (Real.exp_pos _).ne']
    ring
  calc
    _ = |kernel t| * (1 / (1 - Real.exp (-h * t))) := by
      rw [abs_div, abs_of_pos hd, div_eq_mul_one_div]
    _ ≤ (1 / 2) * (1 + 1 / (h * t)) := by
      apply mul_le_mul (kernel_bound ht) _ (by positivity) (by norm_num)
      rw [he]
      gcongr
    _ = _ := by ring

private theorem kernel_cont : ContinuousOn kernel (Ioi (0 : ℝ)) := by
  have he : ContinuousOn (fun t : ℝ ↦ 1 / (Real.exp t - 1)) (Ioi 0) := by
    apply continuousOn_const.div (by fun_prop)
    intro t ht
    exact sub_ne_zero.mpr (by simpa using (Real.exp_lt_exp.mpr (show 0 < t from ht)).ne')
  have hx : ContinuousOn (fun t : ℝ ↦ 1 / t) (Ioi 0) := by
    apply continuousOn_const.div continuousOn_id
    exact fun t ht ↦ (show 0 < t from ht).ne'
  exact (he.sub hx).add continuousOn_const

/-- The geometric denominator costs one power of the integration variable
at zero. The numerator gives exponential decay at infinity. -/
private theorem angularIntegral_diff {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    DifferentiableOn ℂ (angularIntegral a h) halfPlane := by
  let f : ℝ → ℂ := fun t ↦ ((Real.exp (-a * t) * kernel t / (1 - Real.exp (-h * t)) : ℝ) : ℂ)
  have hf : ContinuousOn f (Ioi 0) := by
    unfold f
    apply Complex.continuous_ofReal.comp_continuousOn
    refine ContinuousOn.div ((by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (-a * t)) _).mul kernel_cont)
      (by fun_prop) ?_
    intro t ht
    have he := Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) (show 0 < t from ht))
    exact sub_ne_zero.mpr (by simpa using he.ne')
  have hnorm (t : ℝ) (ht : 0 < t) : ‖f t‖ ≤
      Real.exp (-a * t) * ((1 + 1 / (h * t)) / 2) := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (angular_kernel_bound hh ht) (Real.exp_nonneg _)
  have htop : f =O[atTop] (fun t ↦ Real.exp (-a * t)) := by
    refine IsBigO.of_bound ((1 + 1 / h) / 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht' : 0 < t := by linarith
    calc
      _ ≤ Real.exp (-a * t) * ((1 + 1 / (h * t)) / 2) := hnorm t ht'
      _ ≤ _ := by
        rw [Real.norm_eq_abs, Real.abs_exp, mul_comm ((1 + 1 / h) / 2)]
        gcongr; nlinarith
  have hbot : f =O[𝓝[>] 0] (fun t ↦ t ^ (-(1 : ℝ))) := by
    refine IsBigO.of_bound ((1 + 1 / h) / 2) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht₁
    have ht' : 0 < t := ht
    have hexp : Real.exp (-a * t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ Real.exp (-a * t) * ((1 + 1 / (h * t)) / 2) := hnorm t ht'
      _ ≤ 1 * ((1 + 1 / (h * t)) / 2) := by gcongr
      _ ≤ _ := by
        rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht')]
        field_simp
        nlinarith [mul_nonneg hh.le (sub_nonneg.mpr (show t < 1 from ht₁).le)]
  intro s hs
  have hz : 1 < (2 * s).re := by
    change 1 / 2 < s.re at hs
    simp [Complex.mul_re]; linarith
  have hm := mellin_differentiableAt_of_isBigO_rpow_exp ha (hf.locallyIntegrableOn measurableSet_Ioi) htop hbot hz
  apply DifferentiableAt.differentiableWithinAt
  exact (hm.comp s (double_diff s)).mul
    ((Complex.differentiable_one_div_Gamma (2 * s)).comp s (double_diff s)) |>.congr_of_eventuallyEq
      (by filter_upwards [] with t; simp [angularIntegral, f, div_eq_mul_inv])

/-- Summing the exponential factors at fixed positive integration variable. -/
private theorem exp_geometric {a h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    HasSum (fun l : ℕ ↦ (Real.exp (-(a + h * l) * t) : ℂ))
      (Real.exp (-a * t) / (1 - Real.exp (-h * t)) : ℝ) := by
  have hlt : Real.exp (-h * t) < 1 := by
    simpa using Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) ht)
  have H := (hasSum_geometric_of_abs_lt_one
    (r := Real.exp (-h * t)) (by rwa [Real.abs_exp])).mul_left (Real.exp (-a * t))
  have HH : HasSum (fun l : ℕ ↦ Real.exp (-(a + h * l) * t))
      (Real.exp (-a * t) / (1 - Real.exp (-h * t))) := by
    apply H.congr_fun
    intro l
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  exact Complex.ofRealCLM.hasSum HH

private theorem translate_real_summable {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    Summable (fun l : ℕ ↦ 1 / ((l : ℝ) + a) ^ b) := by
  rw [← summable_nat_add_iff 1]
  have H := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr hb)
  refine H.of_nonneg_of_le (fun _ ↦ by positivity) ?_
  intro n
  gcongr
  linarith

private theorem mellin_exp {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t ↦ (Real.exp (-a * t) : ℂ)) z
      (Complex.Gamma z / (a : ℂ)^z) := by
  constructor
  · exact mellinConvergent_of_isBigO_rpow_exp (b := 0) ha
      ((by fun_prop : Continuous (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ))).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (IsBigO.of_bound 1 (Filter.Eventually.of_forall (by
        intro t
        simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, one_mul, le_refl])) ) (by
        simp only [neg_zero, Real.rpow_zero]
        apply IsBigO.of_bound 1
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, norm_one, mul_one]
        simpa using Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (show 0 < t from ht).le)) hz
  · rw [mellin]
    simp_rw [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    have E := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz ha
    have ee (t : ℝ) : -(↑a * (t : ℂ)) = (- (a : ℂ)) * (t : ℂ) := by ring
    simp_rw [ee] at E
    rw [E, one_div,
      Complex.inv_cpow _ _ (Complex.arg_ofReal_of_nonneg ha.le ▸ Real.pi_pos.ne)]
    ring

private theorem hurwitz_integral {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 1 < z.re) :
    mellin (fun t ↦ ((Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ)) z =
      Complex.Gamma z * (∑' l : ℕ, 1 / ((l : ℂ) + (a : ℂ)) ^ z) := by
  have H := hasSum_mellin (a := fun _ : ℕ ↦ (1 : ℂ)) (p := fun l ↦ a + l)
    (fun l ↦ Or.inr (by positivity)) (by linarith)
    (fun t ht ↦ by simpa [one_mul, neg_one_mul] using exp_geometric (a := a) one_pos ht)
    (by simpa [add_comm] using translate_real_summable ha hz)
  have H' : HasSum (fun i : ℕ ↦ Complex.Gamma z * 1 / ((a : ℂ) + i) ^ z)
      (mellin (fun t ↦ ((Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ)) z) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast, neg_mul]
      using H
  rw [← H'.tsum_eq, ← tsum_mul_left]
  congr 1
  ext l
  simp [add_comm, div_eq_mul_inv]

private theorem mellin_quotient_split {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 1 < z.re) :
    HasMellin (fun t ↦ ((Real.exp (-a * t) * (1 / t + 1 / 2) : ℝ) : ℂ)) z
      (Complex.Gamma (z - 1) / (a : ℂ)^(z - 1) +
        (Complex.Gamma z / (a : ℂ)^z) / 2) := by
  have h₁ := mellin_exp ha (z := z - 1) (by simp; linarith)
  have h₂ := mellin_exp ha (z := z) (by linarith)
  have hd := h₂.1.div_const 2
  have hn : MellinConvergent (fun t : ℝ ↦ (t : ℂ)^(-1 : ℂ) •
      (Real.exp (-a * t) : ℂ)) z := MellinConvergent.cpow_smul.mpr
        (by simpa [sub_eq_add_neg] using h₁.1)
  have h := hasMellin_add hn hd
  rw [mellin_cpow_smul, mellin_div_const, ← sub_eq_add_neg, h₁.2, h₂.2] at h
  convert h using 1
  ext t
  simp [Complex.cpow_neg_one, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem kernel_integrable {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun t ↦ ((Real.exp (-a * t) * kernel t : ℝ) : ℂ)) z := by
  apply mellinConvergent_of_isBigO_rpow_exp (b := 0) ha
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.exp (-a * t)) _).mul kernel_cont
  · refine IsBigO.of_bound (1 / 2) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    rw [mul_comm (1 / 2)]
    gcongr
    exact kernel_bound ht
  · simp only [neg_zero, Real.rpow_zero]
    refine IsBigO.of_bound (1 / 2) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_one, mul_one]
    calc
      Real.exp (-a * t) * |kernel t| ≤ 1 * (1 / 2) := by
        apply mul_le_mul _ (kernel_bound ht) (abs_nonneg _) (by norm_num)
        simpa using Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (show 0 < t from ht).le)
      _ = _ := one_mul _
  · exact hz

/-- Equation (5.23) on the half-plane where the partial-wave series converges. -/
private theorem individual_identity {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 / 2 < s.re) :
    partialWave a s = powerTerm a s + endpointTerm a s + individualIntegral a s := by
  let z := 2 * s
  have hz : 1 < z.re := by simp [z, Complex.mul_re]; linarith
  let q : ℝ → ℂ := fun t ↦ ((Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ)
  have hsub := mellin_quotient_split ha hz
  have hi := kernel_integrable ha (z := z) (by linarith)
  have hn := hasMellin_add hsub.1 hi
  have heq : mellin q z =
      Complex.Gamma z * partialWave a s := hurwitz_integral ha hz
  have hsplit : mellin q z =
      (Complex.Gamma (z - 1) / (a : ℂ) ^ (z - 1) +
        (Complex.Gamma z / (a : ℂ) ^ z) / 2) +
      mellin (fun t ↦ ((Real.exp (-a * t) * kernel t : ℝ) : ℂ)) z := by
    rw [← hsub.2, ← hn.2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    congr 1
    change 0 < t at ht
    have he : 1 / (1 - Real.exp (-t)) = 1 + 1 / (Real.exp t - 1) := by
      have h := (show 0 < Real.exp t - 1 by linarith [Real.add_one_le_exp t]).ne'
      rw [Real.exp_neg]
      field_simp [h, (Real.exp_pos t).ne']
      ring
    simp only [q, ← Complex.ofReal_add, Complex.ofReal_inj]
    rw [div_eq_mul_one_div (Real.exp (-a * t)), he]
    unfold kernel
    ring
  rw [heq] at hsplit
  have hzne : z - 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hg := Complex.Gamma_add_one (z - 1) hzne
  rw [sub_add_cancel] at hg
  have hg0 := Complex.Gamma_ne_zero_of_re_pos (show 0 < z.re by linarith)
  unfold powerTerm endpointTerm individualIntegral
  rw [show -2 * s = -z by dsimp [z]; ring]
  change _ = (a : ℂ)^(1-z)/(z-1) + (a : ℂ)^(-z)/2 +
    mellin _ z / Complex.Gamma z
  have hG : Complex.Gamma z ≠ 0 := hg0
  apply (mul_left_cancel₀ hG)
  rw [hsplit, mul_add, mul_add, mul_div_cancel₀ _ hG, show 1-z = -(z-1) by ring,
    Complex.cpow_neg, Complex.cpow_neg]
  rw [hg]
  field_simp

/-- Absolute summability of the integrals justifies the geometric sum
inside the Mellin transform. -/
private theorem angular_integral_hasSum {h : ℝ} (hh : 0 < h) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    HasSum (fun l : ℕ ↦ individualIntegral (h * ((l : ℝ) + 5 / 2)) s)
      (angularIntegral (h * (5 / 2)) h s) := by
  let z := 2 * s
  let a := h * (5 / 2)
  let p := fun l : ℕ ↦ h * ((l : ℝ) + 5 / 2)
  let F := fun (l : ℕ) (t : ℝ) ↦
    (t : ℂ) ^ (z - 1) * (Real.exp (-(p l) * t) * kernel t : ℝ)
  have hz : 1 < z.re := by simp [z, Complex.mul_re]; linarith
  have hz₀ : 0 < z.re := by linarith
  have hp (l : ℕ) : 0 < p l := by dsimp [p]; positivity
  have hF (l : ℕ) : IntegrableOn (F l) (Ioi 0) := by
    have H := kernel_integrable (hp l) (z := z) hz₀
    simpa only [MellinConvergent, smul_eq_mul] using H
  have hsum : Summable (fun l ↦ ∫ t : ℝ in Ioi 0, ‖F l t‖) := by
    refine ((affine_real_summable hh hz).mul_left (Real.Gamma z.re / 2)).of_nonneg_of_le
      (fun l ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) ?_
    intro l
    let g := fun t : ℝ ↦ t ^ (z.re - 1) * Real.exp (-(p l * t)) / 2
    have hg : IntegrableOn g (Ioi 0) := by
      convert (((mellin_exp (hp l) (z := z) hz₀).1.norm).div_const (2 : ℝ)) using 1
      apply integrableOn_congr_fun _ measurableSet_Ioi
      intro t ht
      simp [g, smul_eq_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have hm : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖F l t‖ ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.one_re, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, g,
        neg_mul, div_eq_mul_inv]
      have H := mul_le_mul_of_nonneg_left (kernel_bound ht)
        (mul_nonneg (Real.rpow_nonneg (show 0 < t from ht).le (z.re - 1))
          (Real.exp_nonneg (-(p l * t))))
      simpa only [mul_assoc, one_div] using H
    calc
      _ ≤ ∫ t : ℝ in Ioi 0, g t := integral_mono_ae (hF l).norm hg hm
      _ = _ := by
        rw [show (∫ t : ℝ in Ioi 0, g t) =
          (∫ t : ℝ in Ioi 0, t ^ (z.re - 1) * Real.exp (-(p l * t))) / 2 from integral_div _ _,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hz₀ (hp l),
          one_div, Real.inv_rpow (hp l).le]
        unfold p
        ring
  have H := (hasSum_integral_of_summable_integral_norm hF hsum).div_const (Complex.Gamma z)
  change HasSum (fun l ↦ (∫ t : ℝ in Ioi 0, F l t) / Complex.Gamma z) _ at H
  have he : (∫ t : ℝ in Ioi 0, ∑' l, F l t) =
      mellin (fun t ↦ ((Real.exp (-a * t) * kernel t / (1 - Real.exp (-h * t)) : ℝ) : ℂ)) z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have G := ((exp_geometric (a := a) hh ht).mul_left
      ((t : ℂ)^(z-1) * (kernel t : ℂ))).tsum_eq
    have hEq (l : ℕ) : F l t = (t : ℂ) ^ (z-1) * (kernel t : ℂ) *
        (Real.exp (-(a + h * l) * t) : ℂ) := by
      have e : p l = a + h * l := by dsimp [p, a]; ring
      dsimp only [F]
      rw [e, Complex.ofReal_mul]
      ring
    simp_rw [hEq]
    rw [G]
    simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul]
    ring
  rw [he] at H
  simpa only [individualIntegral, angularIntegral, mellin, smul_eq_mul, F, p, a] using H

private theorem power_hasSum {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun l : ℕ ↦ powerTerm (h * ((l : ℝ) + 5 / 2)) s)
      (((h : ℂ)^(1 - 2*s) * shifted (1/2) 2 (2*s-1)) / (2*s-1)) := by
  have hz : 1 < (2*s-1).re := by simp [Complex.mul_re]; linarith
  simpa only [powerTerm, neg_sub] using (affine_hasSum hh hz).div_const (2*s-1)

private theorem endpoint_hasSum {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun l : ℕ ↦ endpointTerm (h * ((l : ℝ) + 5 / 2)) s)
      (((h : ℂ)^(-2*s) * shifted (1/2) 2 (2*s)) / 2) := by
  have hz : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  simpa only [endpointTerm, neg_mul] using (affine_hasSum hh hz).div_const 2

private theorem affine_eq (h : ℝ) (l : ℕ) :
    h * ((l : ℝ) + 5/2) = h * (5/2) + h * l := by ring

private theorem angular_identity {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun l : ℕ ↦ partialWave (h * ((l : ℝ) + 5/2)) s)
      (powerSum (h * (5/2)) h s + endpointSum (h * (5/2)) h s +
        angularIntegral (h * (5/2)) h s) := by
  have hs' : 1/2 < s.re := by linarith
  have hp := power_hasSum hh hs
  have he := endpoint_hasSum hh hs'
  have hi := angular_integral_hasSum hh hs'
  have ep := hp.tsum_eq
  have ee := he.tsum_eq
  simp_rw [affine_eq h] at ep ee
  rw [powerSum, endpointSum, ep, ee]
  apply ((hp.add he).add hi).congr_fun
  intro l
  exact individual_identity (a := h * ((l : ℝ) + 5 / 2)) (by positivity) hs'

private theorem endpoint_diff {h : ℝ} (hh : 0 < h) :
    DifferentiableOn ℂ (endpointSum (h * (5/2)) h) halfPlane := by
  have h₁ : Differentiable ℂ (fun s : ℂ ↦ (h : ℂ)^(-2*s)) :=
    (differentiable_id.const_mul (-2 : ℂ)).const_cpow (Or.inl (by exact_mod_cast hh.ne'))
  intro s hs
  refine (((h₁ s).mul ((shifted_diff (a := 1/2) (by norm_num) 2 (double_ne_one hs)).comp s
    (double_diff s))).div_const 2).differentiableWithinAt.congr ?_ ?_
  · intro t ht
    unfold endpointSum
    simp_rw [← affine_eq]
    exact (endpoint_hasSum hh ht).tsum_eq
  · unfold endpointSum
    simp_rw [← affine_eq]
    exact (endpoint_hasSum hh hs).tsum_eq

private theorem shifted_double_residue :
    Tendsto (fun s ↦ (s-1) * shifted (1/2) 2 (2*s-1)) (𝓝[≠] (1 : ℂ)) (𝓝 (1/2)) := by
  have hc : ContinuousAt (fun s : ℂ ↦ 2*s-1) 1 := (shiftDouble_diff 1).continuousAt
  have ht : Tendsto (fun s : ℂ ↦ 2*s-1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · have H := (hc.continuousWithinAt (s := {1}ᶜ)).tendsto
      norm_num at H ⊢
      exact H
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact shiftDouble_ne_one hs
  convert ((shifted_residue (a := 1/2) (by norm_num) 2).comp ht).const_mul (1/2 : ℂ) using 1
  · ext s; simp; ring
  · simp

private theorem power_expansion {h : ℝ} (hh : 0 < h) :
    Expansion (powerSum (h * (5/2)) h) (1 / (2 * (h : ℂ))) := by
  let A := fun s : ℂ ↦ (h : ℂ)^(1 - 2*s) / (2*s-1)
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (h : ℂ)^(1 - 2*s)) :=
    (double_diff.const_sub 1).const_cpow (Or.inl (by exact_mod_cast hh.ne'))
  have hA (s : ℂ) (hs : s ∈ halfPlane) : DifferentiableAt ℂ A s :=
    (hpow s).div (shiftDouble_diff s) (sub_ne_zero.mpr (double_ne_one hs))
  apply expansion_of_residue (g := fun s ↦ A s * shifted (1/2) 2 (2*s-1))
  · intro s hs
    unfold powerSum
    simp_rw [← affine_eq]
    rw [(power_hasSum hh hs).tsum_eq]
    dsimp [A]
    ring
  · intro s hs hne
    have H : DifferentiableAt ℂ (shifted (1/2) 2) ((fun t : ℂ ↦ 2*t-1) s) :=
      shifted_diff (a := 1/2) (by norm_num) 2 (shiftDouble_ne_one hne)
    have H' : DifferentiableAt ℂ (fun t ↦ shifted (1/2) 2 (2*t-1)) s := by
      simpa only [Function.comp_def] using H.comp s (shiftDouble_diff s)
    exact (hA s hs).mul H'
  · have H := ((hA 1 halfPlane_one).continuousAt.continuousWithinAt
      (s := {1}ᶜ)).tendsto.mul shifted_double_residue
    convert H using 1
    · ext s; ring
    · norm_num [A, Complex.cpow_neg_one, div_eq_mul_inv]

private theorem exp_add_reg {f r : ℂ → ℂ} {c : ℂ} (hf : Expansion f c)
    (hr : DifferentiableOn ℂ r halfPlane) : Expansion (fun s ↦ f s + r s) c := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨fun s ↦ F s + r s, hF.add hr, fun s hs ↦ by dsimp only; rw [h s hs, add_assoc]⟩

private theorem exp_sub {f g : ℂ → ℂ} {c d : ℂ} (hf : Expansion f c)
    (hg : Expansion g d) : Expansion (fun s ↦ f s - g s) (c - d) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  exact ⟨fun s ↦ F s - G s, hF.sub hG, fun s hs ↦ by dsimp only; rw [hf s hs, hg s hs, sub_div]; ring⟩

private theorem expansion_agrees {f g : ℂ → ℂ} {c : ℂ}
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) (hg : Expansion g c) : Expansion f c := by
  obtain ⟨F, hF, he⟩ := hg
  exact ⟨F, hF, fun s hs ↦ (h s hs).trans (he s hs)⟩

private theorem assembled_expansion {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {f : ℂ → ℂ} (hf : ∀ s : ℂ, 1 < s.re →
      f s = scale ε s * (partialWave (3 / 4) s +
        2 * ∑' l : ℕ, partialWave (h * ((l : ℝ) + 5 / 2)) s)) :
    Expansion f (scale ε 1 * (1 / (h : ℂ))) := by
  let a : ℝ := h * (5 / 2)
  let P := powerSum a h
  let E := endpointSum a h
  let I := angularIntegral a h
  let B := fun s : ℂ ↦ shifted (3/4) 0 (2*s)
  have hbase : DifferentiableOn ℂ B halfPlane := by
    intro s hs
    exact (((shifted_diff (a := 3/4) (by norm_num) 0 (double_ne_one hs)).comp s
      (double_diff s))).differentiableWithinAt
  have hreg : DifferentiableOn ℂ (fun s ↦ B s + 2 * (E s + I s)) halfPlane :=
    hbase.add (((endpoint_diff hh).add (angularIntegral_diff
      (a := a) (by unfold a; positivity) hh)).const_mul 2)
  have hP := expansion_mul (power_expansion hh) (differentiable_const (c := (2 : ℂ)))
  have H := expansion_mul (exp_add_reg hP hreg) (scale_diff hε)
  apply expansion_agrees (g := fun s ↦ scale ε s * (2 * P s + (B s + 2 * (E s + I s))))
  · intro s hs
    rw [hf s hs, (angular_identity hh hs).tsum_eq, base_hasSum hs]
    dsimp [P, E, I, B, a]
    ring
  · have hh₀ : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    convert H using 1
    field_simp

private def cutoffPole (t : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun x : ℝ ↦ (x : ℂ)^(-1 : ℂ)) t

private theorem cutoffPole_local : LocallyIntegrableOn cutoffPole (Ioi 0) := by
  unfold cutoffPole
  have h : ContinuousOn (fun x : ℝ ↦ (x : ℂ)^(-1 : ℂ)) (Ioi 0) := by
    simp_rw [Complex.cpow_neg_one]
    exact Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦
      Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
  intro x hx
  obtain ⟨u, hu, hi⟩ := h.locallyIntegrableOn (μ := volume) measurableSet_Ioi x hx
  exact ⟨u, hu, hi.indicator measurableSet_Ioc⟩

/-- The exact leading heat coefficient yields the pole of (5.9) at one.
The cutoff term can be integrated explicitly, and its subtraction leaves
a holomorphic Mellin transform for real part greater than one half. -/
private theorem exact_expansion (htrace : DiskTraceInput) :
    Expansion (fun s ↦ mellin diskTrace s / Complex.Gamma s) (1 / 4) := by
  obtain ⟨b, hb, htail⟩ := htrace.tail
  have hlocal := htrace.locallyIntegrable
  have hsmall := htrace.small
  let R := fun t : ℝ ↦ diskTrace t - (1 / 4 : ℂ) * cutoffPole t
  have hC : LocallyIntegrableOn (fun t ↦ (1 / 4 : ℂ) * cutoffPole t) (Ioi 0) := by
    intro x hx
    obtain ⟨u, hu, hi⟩ := cutoffPole_local x hx
    exact ⟨u, hu, hi.const_mul (1 / 4)⟩
  have hR : LocallyIntegrableOn R (Ioi 0) := hlocal.sub hC
  have hRtop : R =O[atTop] (fun t ↦ Real.exp (-b * t)) := by
    apply htail.congr'
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht' : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ (not_le_of_gt ht) h.2
      simp [R, cutoffPole, indicator_of_notMem ht']
    · rfl
  have hRbot : R =O[𝓝[>] 0] (fun t ↦ t ^ (-(1 / 2 : ℝ))) := by
    apply hsmall.congr'
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
      have hin : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, (show t < 1 from ht').le⟩
      simp [R, cutoffPole, indicator_of_mem hin, Complex.cpow_neg_one, div_eq_mul_inv]
    · rfl
  have hm (s : ℂ) (hs : s ∈ halfPlane) :
      DifferentiableAt ℂ (mellin R) s :=
    mellin_differentiableAt_of_isBigO_rpow_exp hb hR hRtop hRbot hs
  have hG : Differentiable ℂ (fun s ↦ 1 / Complex.Gamma s) :=
    by simpa only [one_div] using Complex.differentiable_one_div_Gamma
  have hreg : DifferentiableOn ℂ (fun s ↦ mellin R s / Complex.Gamma s) halfPlane := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    exact ((hm s hs).mul (Complex.differentiable_one_div_Gamma s)).congr_of_eventuallyEq
      (by filter_upwards [] with t; simp [div_eq_mul_inv])
  have hsimple : Expansion (fun s : ℂ ↦ (1 / 4) / (s-1)) (1 / 4) :=
    ⟨fun _ ↦ 0, differentiableOn_const 0, fun s hs ↦ by simp⟩
  have H := exp_add_reg (expansion_mul hsimple hG) hreg
  rw [show (1 / Complex.Gamma (1 : ℂ)) * (1 / 4) = 1 / 4 by simp] at H
  apply expansion_agrees _ H
  intro s hs
  have hsp : 0 < s.re + (-1 : ℂ).re := by simp; linarith
  have hp := hasMellin_cpow_Ioc (-1 : ℂ) hsp
  have hpconv : MellinConvergent cutoffPole s := by
    simpa only [MellinConvergent, smul_eq_mul, cutoffPole] using hp.1
  have hpeq : mellin cutoffPole s = 1 / (s-1) := by
    simpa only [mellin, smul_eq_mul, cutoffPole, sub_eq_add_neg] using hp.2
  have hconv := mellinConvergent_of_isBigO_rpow_exp hb hR hRtop hRbot
    (show 1/2 < s.re by linarith)
  have hn := hasMellin_add (hpconv.const_smul (1 / 4 : ℂ)) hconv
  have he : (fun t ↦ (1 / 4 : ℂ) • cutoffPole t + R t) = diskTrace := by
    ext t
    simp [R, smul_eq_mul]
  change HasMellin (fun t ↦ (1 / 4 : ℂ) • cutoffPole t + R t) s _ at hn
  have hme := hn.2
  rw [he, mellin_const_smul, hpeq] at hme
  rw [hme]
  simp only [smul_eq_mul, sub_eq_add_neg]
  ring

/-- The concrete Bessel series and its heat trace Mellin transform agree
by termwise integration in the domain of absolute convergence. -/
private theorem disk_mellin_eq (input : DiskTraceInput) {s : ℂ} (hs : 1 < s.re) :
    (∑' i : ℤ × ℕ, 1 / (diskEnergy i : ℂ)^s) =
      mellin diskTrace s / Complex.Gamma s := by
  have hs₀ : 0 < s.re := by linarith
  have ht (t : ℝ) (ht : t ∈ Ioi 0) :
      HasSum (fun i ↦ (1 : ℂ) * (Real.exp (-(diskEnergy i) * t) : ℂ)) (diskTrace t) := by
    simpa only [one_mul, diskTrace] using (input.heatSummable t ht).hasSum
  have H := hasSum_mellin (a := fun _ : ℤ × ℕ ↦ (1 : ℂ))
    (p := diskEnergy) (fun i ↦ Or.inr (input.positive i)) hs₀ ht
    (by simpa using input.zetaSummable s.re hs)
  have hg := Complex.Gamma_ne_zero_of_re_pos hs₀
  have H' := H.div_const (Complex.Gamma s)
  rw [← H'.tsum_eq]
  congr 1
  ext i
  simp only [mul_one]
  rw [div_right_comm, div_self hg, one_div]

theorem OMA.solution : type_of% @OMA.S_mo_486321.main := by
  refine ⟨fun a ha s hs ↦ individual_identity ha hs, ?_, ?_⟩
  · intro h hi
    have hh : 0 < h := by
      simp only [mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> norm_num
    exact ⟨fun s hs ↦ angular_identity hh hs, fun s hs ↦ angular_integral_hasSum hh hs,
      power_expansion hh, endpoint_diff hh, angularIntegral_diff (by positivity) hh⟩
  · intro ε hε
    have hw : Expansion (wkb ε) (2 / ((Real.pi : ℂ)^2 * (ε : ℂ))) := by
      have h := assembled_expansion hε (h := 1/2) (by norm_num) (f := wkb ε) (fun s hs ↦ by
        have harg (l : ℕ) : (2 * (l : ℝ) + 5) / 4 = (1 / 2) * ((l : ℝ) + 5 / 2) := by ring
        simp_rw [wkb, harg])
      rw [scale_one] at h
      convert h using 1
      push_cast
      ring
    have hp : Expansion (printed ε) (1 / ((Real.pi : ℂ)^2 * (ε : ℂ))) := by
      have h := assembled_expansion hε (h := 1) (by norm_num) (f := printed ε) (fun s hs ↦ by
        have harg (l : ℕ) : (2 * (l : ℝ) + 5) / 2 = 1 * ((l : ℝ) + 5 / 2) := by ring
        simp_rw [printed, harg])
      rw [scale_one] at h
      simpa using h
    refine ⟨hw, hp, fun ht ↦ ?_, ?_⟩
    · have hA : Differentiable ℂ (fun s : ℂ ↦ (ε : ℂ)^(-s)) :=
        differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast hε.ne'))
      have h := expansion_mul (exact_expansion ht) hA
      have hc : (ε : ℂ)^(-(1 : ℂ)) * (1 / 4) = 1 / (4 * (ε : ℂ)) := by
        rw [Complex.cpow_neg_one]
        ring
      rw [hc] at h
      have he : Expansion (exactDisk ε) (1 / (4 * (ε : ℂ))) :=
        expansion_agrees (fun s hs ↦ by rw [exactDisk, disk_mellin_eq ht hs]) h
      exact ⟨he, exp_sub he hw⟩
    · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      have hpi := Real.pi_gt_three
      have hsq : 8 < Real.pi ^ 2 := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hsq) hε]
