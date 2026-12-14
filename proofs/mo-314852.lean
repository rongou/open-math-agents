import OMAStatements.S_mo_314852

open OMA.S_mo_314852
open Set MeasureTheory Filter
open scoped Topology

namespace OMA.P_mo_314852

lemma diff2 {f : ℝ → ℝ} (h : ContDiffOn ℝ 2 f (Ioo 0 1)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
  intro x hx
  exact ⟨(h.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx),
    ((h.deriv_of_isOpen isOpen_Ioo (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableOn
      (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)⟩

lemma boundDeriv {k l : ℝ} (hk : 0 < k) {w u : ℝ → ℝ}
    (hw : Dirichlet w) (hu : IntegrableOn u (Ioo 0 1))
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, -k * deriv (deriv w) x - deriv w x = l * u x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo (0 : ℝ) (1/2), |deriv w x| ≤ C := by
  let G := fun x => k * deriv w x + w x
  let a : ℝ := 1/2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.1
  have hG : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-l * u x) x := by
    intro x hx
    have hdv := (((diff2 hw.2.1 x hx).2.hasDerivAt.const_mul k).add
      (diff2 hw.2.1 x hx).1.hasDerivAt)
    have hval : k * deriv (deriv w) x + deriv w x = -l * u x := by linarith [he x hx]
    change HasDerivAt G (k * deriv (deriv w) x + deriv w x) x at hdv
    rwa [hval] at hdv
  let M := ∫ x in Ioo (0 : ℝ) 1, ‖-l * u x‖
  have hI : IntegrableOn (fun x => -l * u x) (Ioo 0 1) := hu.const_mul _
  have hM : 0 ≤ M := integral_nonneg (fun x => norm_nonneg _)
  refine ⟨(|G a| + M + |B| + 1) / k, by positivity, ?_⟩
  intro x hx
  have hs : Ioc x a ⊆ Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hx.1, hy.1], by dsimp [a] at hy; linarith [hy.2]⟩
  have hab : x ≤ a := hx.2.le
  have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hI.mono_set hs)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := a)
    (fun y hy => hG y (by rw [uIcc_of_le hab] at hy; exact ⟨by linarith [hx.1, hy.1], by dsimp [a] at hy; linarith [hy.2]⟩)) hInt
  have hN : |G a - G x| ≤ M := by
    rw [← hFTC, ← Real.norm_eq_abs, intervalIntegral.integral_of_le hab]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set hI.norm (Eventually.of_forall fun _ => norm_nonneg _) hs.eventuallyLE)
  have hW : |w x| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (hB x ⟨hx.1.le, by linarith [hx.2]⟩).trans (le_abs_self B)
  have ht : |k * deriv w x| ≤ |G a| + M + |B| := by
    have h1 : |G x| ≤ |G a| + M := by
      calc
        |G x| = |G a - (G a - G x)| := by ring_nf
        _ ≤ |G a| + |G a - G x| := abs_sub _ _
        _ ≤ _ := by linarith
    calc
      |k * deriv w x| = |G x - w x| := by dsimp [G]; ring_nf
      _ ≤ |G x| + |w x| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_pos hk] at ht
  exact (le_div_iff₀ hk).2 (by linarith)

lemma smallAtZero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0)
    {e : ℝ} (he : 0 < e) : ∃ d > 0, ∀ x ∈ Icc (0 : ℝ) 1, x < d → |f x| < e := by
  obtain ⟨d, hd, h⟩ := Metric.continuousWithinAt_iff.mp (hf 0 (by norm_num)) e he
  refine ⟨d, hd, fun x hx hxd => ?_⟩
  simpa [Real.dist_eq, h0] using h hx (by simpa [Real.dist_eq, abs_of_nonneg hx.1] using hxd)

lemma reflectSymm {k l : ℝ} (hk : 0 < k) {u v : ℝ → ℝ} (h : eigenpair k l u v) :
    ∀ x ∈ Ioo (0 : ℝ) 1, u x * v x = u (1-x) * v (1-x) := by
  let w := fun x => weight x * u x
  let z := fun x => v (1-x)
  rcases h with ⟨hw, hv, hp, he, hi, _, _, _⟩
  have href : ∀ x ∈ Ioo (0 : ℝ) 1, 1-x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hrw (x : ℝ) : weight (1-x) = weight x := by unfold weight; ring
  have hwp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < weight x := fun x hx => mul_pos hx.1 (sub_pos.mpr hx.2)
  have hz : Dirichlet z := by
    refine ⟨hv.1.comp (by fun_prop) ?_, hv.2.1.comp (by fun_prop) href, ?_, ?_⟩
    · intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · simpa [z] using hv.2.2.2
    · simpa [z] using hv.2.2.1
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : deriv z x = -deriv v (1-x) := by
    have hh := (diff2 hv.2.1 _ (href x hx)).1.hasDerivAt.comp x
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    simpa [z, Function.comp_def] using hh.deriv
  have hdd (x : ℝ) (hx : x ∈ Ioo 0 1) : deriv (deriv z) x = deriv (deriv v) (1-x) := by
    have heq : deriv z =ᶠ[𝓝 x] fun y => -deriv v (1-y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hd y hy
    rw [heq.deriv_eq]
    have hh := ((diff2 hv.2.1 _ (href x hx)).2.hasDerivAt.comp x
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).neg
    simpa [Function.comp_def] using hh.deriv
  have hze (x : ℝ) (hx : x ∈ Ioo 0 1) :
      -k * deriv (deriv z) x - deriv z x = l * z x / weight x := by
    have hh := (he _ (href x hx)).2
    rw [hrw] at hh
    rw [hd x hx, hdd x hx, eq_div_iff (hwp x hx).ne']
    dsimp [z]
    linear_combination hh
  have hwe (x : ℝ) (hx : x ∈ Ioo 0 1) :
      -k * deriv (deriv w) x - deriv w x = l * w x / weight x := by
    rw [eq_div_iff (hwp x hx).ne']
    dsimp [w]
    linear_combination weight x * (he x hx).1
  obtain ⟨C,hC,hD⟩ := boundDeriv hk hw hi (fun x hx => (he x hx).1)
  have hL (x : ℝ) (hx : x ∈ Ioo 0 (1/2)) : |w x| ≤ C * x := by
    obtain ⟨y,hy,hdy⟩ := exists_deriv_eq_slope w hx.1
      (hw.1.mono (Icc_subset_Icc_right (show x ≤ 1 by linarith [hx.2])))
      (fun y hy => (diff2 hw.2.1 y ⟨hy.1, by linarith [hy.2,hx.2]⟩).1.differentiableWithinAt)
    rw [show w 0 = 0 from hw.2.2.1, sub_zero, sub_zero] at hdy
    have hb : |deriv w y| ≤ C := hD y ⟨hy.1, hy.2.trans hx.2⟩
    rw [hdy, abs_div, abs_of_pos hx.1] at hb
    exact (div_le_iff₀ hx.1).1 hb
  let W := fun x => w x * deriv z x - deriv w x * z x
  let F := fun x => Real.exp (x/k) * W x
  have hF (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt F 0 x := by
    have hwD := diff2 hw.2.1 x hx
    have hzD := diff2 hz.2.1 x hx
    have hW := (hwD.1.hasDerivAt.mul hzD.2.hasDerivAt).sub (hwD.2.hasDerivAt.mul hzD.1.hasDerivAt)
    have hh := (((hasDerivAt_id x).div_const k).exp).mul hW
    convert hh using 1 <;> try rfl
    simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
    field_simp [hk.ne']
    linear_combination -Real.exp (x/k) * (z x * hwe x hx - w x * hze x hx)
  obtain ⟨A,hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hF x hx).deriv)
  have hAz : A = 0 := by
    by_contra hn
    let E := Real.exp (1/k)
    let e := |A| / (4 * E * C)
    have hE : 0 < E := Real.exp_pos _
    have hep : 0 < e := by dsimp [e]; positivity
    obtain ⟨d,hdpos,hdsmall⟩ := smallAtZero hz.1 hz.2.2.1 hep
    let t := min (d/2) (1/4)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have htd : t < d := (min_le_left _ _).trans_lt (by linarith)
    have ht2 : t < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨y,hy,hdy⟩ := exists_deriv_eq_slope z ht
      (hz.1.mono (Icc_subset_Icc_right (show t ≤ 1 by linarith)))
      (fun y hy => (diff2 hz.2.1 y ⟨hy.1, by linarith [hy.2,ht2]⟩).1.differentiableWithinAt)
    rw [hz.2.2.1, sub_zero, sub_zero] at hdy
    have hy2 : y ∈ Ioo (0 : ℝ) (1/2) := ⟨hy.1, hy.2.trans ht2⟩
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, by linarith [hy2.2]⟩
    have hzT := hdsmall t ⟨ht.le, by linarith⟩ htd
    have hzY := hdsmall y ⟨hy.1.le, hy1.2.le⟩ (hy.2.trans htd)
    have h1 : |w y| * |deriv z y| ≤ C * e := by
      rw [hdy, abs_div, abs_of_pos ht, ← mul_div_assoc, div_le_iff₀ ht]
      calc
        |w y| * |z t| ≤ (C * y) * e := mul_le_mul (hL y hy2) hzT.le (abs_nonneg _) (mul_nonneg hC.le hy.1.le)
        _ ≤ C * e * t := by nlinarith [mul_nonneg hC.le (mul_nonneg hep.le (sub_nonneg.mpr hy.2.le))]
    have h2 : |deriv w y| * |z y| ≤ C * e := mul_le_mul (hD y hy2) hzY.le (abs_nonneg _) hC.le
    have h3 : |W y| ≤ 2 * C * e := by
      calc
        |W y| ≤ |w y * deriv z y| + |deriv w y * z y| := abs_sub _ _
        _ = |w y| * |deriv z y| + |deriv w y| * |z y| := by
          rw [abs_mul (w y) (deriv z y), abs_mul (deriv w y) (z y)]
        _ ≤ _ := by linarith
    have hexp : Real.exp (y/k) ≤ E := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy1.2.le hk.le)
    have h4 : |A| ≤ E * (2 * C * e) := by
      rw [← hA y hy1]
      dsimp [F]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp h3 (abs_nonneg _) hE.le
    dsimp [e] at h4
    have heq : E * (2 * C * (|A| / (4 * E * C))) = |A| / 2 := by field_simp; ring
    rw [heq] at h4
    exact (abs_pos.mpr hn).not_ge (by linarith)
  have hWz (x : ℝ) (hx : x ∈ Ioo 0 1) : W x = 0 := by
    have hh := hA x hx
    rw [hAz] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero _)
  have hzp (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < z x := (hp _ (href x hx)).2
  have hratio (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (fun y => w y / z y) 0 x := by
    have hh := hWz x hx
    dsimp [W] at hh
    have hq : deriv w x * z x - w x * deriv z x = 0 := by linarith
    have hdv := ((diff2 hw.2.1 x hx).1.hasDerivAt.fun_div
      (diff2 hz.2.1 x hx).1.hasDerivAt (hzp x hx).ne')
    change HasDerivAt (fun y => w y / z y) ((deriv w x * z x - w x * deriv z x) / z x ^ 2) x at hdv
    rwa [hq, zero_div] at hdv
  obtain ⟨r,hr⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun x hx => (hratio x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hratio x hx).deriv)
  have hwr (x : ℝ) (hx : x ∈ Ioo 0 1) : w x = r * z x := (div_eq_iff (hzp x hx).ne').1 (hr x hx)
  intro x hx
  have h1 := hwr x hx
  have h2 := hwr (1-x) (href x hx)
  dsimp [w,z] at h1 h2
  rw [hrw, show 1 - (1-x) = x by ring] at h2
  apply (mul_right_inj' (hwp x hx).ne').mp
  linear_combination v x * h1 - v (1-x) * h2

end OMA.P_mo_314852

open OMA.P_mo_314852

theorem OMA.solution : type_of% @OMA.S_mo_314852.main := by
  intro lam u v h hldp
  let s := Ioo (1/8 : ℝ) (1/4)
  let t := Icc (3/4 : ℝ) (7/8)
  have hs : s ∩ Ioo 0 1 = s := inter_eq_left.mpr (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have ht : t ∩ Ioo 0 1 = t := inter_eq_left.mpr (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have heq : ∀ᶠ k in 𝓝[>] (0 : ℝ), logMass k (u k) (v k) s = logMass k (u k) (v k) t := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    unfold logMass
    rw [hs,ht]
    have hm : (∫ x in s, u k x * v k x) = ∫ x in t, u k x * v k x := by
      dsimp [s,t]
      rw [← integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1/8 : ℝ) ≤ 1/4),
        ← intervalIntegral.integral_of_le (by norm_num : (3/4 : ℝ) ≤ 7/8)]
      calc
        (∫ x in (1/8 : ℝ)..1/4, u k x * v k x) =
            ∫ x in (1/8 : ℝ)..1/4, u k (1-x) * v k (1-x) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (by norm_num : (1/8 : ℝ) ≤ 1/4)] at hx
          exact reflectSymm hk (h k hk) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        _ = _ := by
          convert intervalIntegral.integral_comp_sub_left (fun x => u k x * v k x) 1 using 1 <;> norm_num
    rw [hm]
  have hsmall : rateInf s ≤ ((1/4 : ℝ) : EReal) := by
    unfold rateInf
    exact (iInf_le _ ⟨(3/16 : ℝ), by rw [hs]; norm_num [s]⟩).trans (by norm_num)
  have hlarge : ((3/4 : ℝ) : EReal) ≤ rateInf t := by
    unfold rateInf
    apply le_iInf
    intro x
    exact EReal.coe_le_coe_iff.mpr x.property.1.1
  have hlo := hldp.1 s isOpen_Ioo
  have hup := hldp.2 t isClosed_Icc
  rw [← limsup_congr heq] at hup
  have hlim : Filter.liminf (fun k => logMass k (u k) (v k) s) (𝓝[>] 0) ≤
      Filter.limsup (fun k => logMass k (u k) (v k) s) (𝓝[>] 0) := liminf_le_limsup
  have hc := (EReal.neg_le_neg_iff.mpr hsmall).trans (hlo.trans (hlim.trans (hup.trans (EReal.neg_le_neg_iff.mpr hlarge))))
  norm_num at hc
