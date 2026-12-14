import OMAStatements.S_mo_277201

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace OMA.S_mo_277201

abbrev ST := SpaceTime 2
noncomputable abbrev mu : Measure ST := volume.prod volume
noncomputable def xc (i : Fin 2) : ST →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).comp (ContinuousLinearMap.fst ℝ (Space 2) ℝ)
noncomputable def tc : ST →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Space 2) ℝ
noncomputable def dd (i j : Fin 2) : ℝ := if i = j then 1 else 0
@[simp] lemma xc_sp (i j : Fin 2) : xc j (spatialDirection i) = dd i j := by
  by_cases h : i=j
  · subst j; simp [xc, spatialDirection, dd]
  · simp [xc, spatialDirection, dd, h, Ne.symm h, EuclideanSpace.single]
@[simp] lemma xc_t (i : Fin 2) : xc i (0,1) = 0 := by simp [xc]
@[simp] lemma tc_sp (i : Fin 2) : tc (spatialDirection i) = 0 := rfl
@[simp] lemma tc_t : tc (0,1) = 1 := rfl

noncomputable def coords : Space 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ => ℝ))
lemma coord_pres : MeasurePreserving coords volume ((volume : Measure ℝ).prod volume) :=
  (measurePreserving_piFinTwo (fun _ => (volume : Measure ℝ))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
noncomputable def coordsT : ST ≃ᵐ (ℝ × ℝ) × ℝ := coords.prodCongr (MeasurableEquiv.refl ℝ)
lemma coordT_pres : MeasurePreserving coordsT mu (((volume : Measure ℝ).prod volume).prod volume) :=
  coord_pres.prod (MeasurePreserving.id volume)
lemma xc_le (z : ST) (i : Fin 2) : |xc i z| ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 i

def box (a b c : ℝ) : Set ST := coordsT ⁻¹' ((Ioc (-a) a ×ˢ Ioc (-a) a) ×ˢ Ioc b c)
lemma box_mem {a b c : ℝ} {z : ST} (h1 : ‖z.1‖ < a) (h2 : z.2 ∈ Ioc b c) : z ∈ box a b c :=
  ⟨⟨⟨(abs_lt.mp ((xc_le z 0).trans_lt h1)).1,(abs_lt.mp ((xc_le z 0).trans_lt h1)).2.le⟩,
      ⟨(abs_lt.mp ((xc_le z 1).trans_lt h1)).1,(abs_lt.mp ((xc_le z 1).trans_lt h1)).2.le⟩⟩, h2⟩
lemma loc_box {f : ST → ℝ} (hf : ∀ m : ℝ, 0 < m → IntegrableOn f (box m (-m) m) mu) :
    LocallyIntegrable f mu := by
  intro z
  let m := ‖z‖ + 1
  refine ⟨box m (-m) m, ?_, hf m (by dsimp [m]; positivity)⟩
  refine mem_of_superset (Metric.ball_mem_nhds z zero_lt_one) ?_
  intro y hy
  have hny : ‖y‖ < m := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc
      ‖y‖ = ‖y-z+z‖ := by rw [sub_add_cancel]
      _ ≤ ‖y-z‖ + ‖z‖ := norm_add_le _ _
      _ < m := by dsimp [m]; linarith
  have h1 : ‖y.1‖ < m := (norm_fst_le y).trans_lt hny
  have h2 : |y.2| < m := (norm_snd_le y).trans_lt hny
  exact box_mem h1 ⟨(abs_lt.mp h2).1,(abs_lt.mp h2).2.le⟩
lemma ae_sin {L : ℝ} (hL : L ≠ 0) : ∀ᵐ z ∂mu,
    Real.sin (L*xc 0 z) ≠ 0 ∧ Real.sin (L*xc 1 z) ≠ 0 := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), Real.sin (L*x) ≠ 0 := by
    apply ae_iff.mpr
    refine measure_mono_null (t := range (fun n : ℤ => (n:ℝ)*Real.pi / L)) ?_ ((countable_range _).measure_zero _)
    intro x hx
    rcases Real.sin_eq_zero_iff.mp (not_not.mp hx) with ⟨n, hn⟩
    exact ⟨n, (div_eq_iff hL).2 (by linarith only [hn, mul_comm x L])⟩
  have hm {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
      MeasurableSet {x | f x ≠ 0} := (measurableSet_eq_fun hf measurable_const).compl
  have hp : ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      Real.sin (L*z.1) ≠ 0 ∧ Real.sin (L*z.2) ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae (by exact (hm (by fun_prop)).inter (hm (by fun_prop)))]
    filter_upwards [h] with x hx
    filter_upwards [h] with y hy
    exact ⟨hx, hy⟩
  have hpt : ∀ᵐ z ∂(((volume : Measure ℝ).prod volume).prod (volume : Measure ℝ)),
      Real.sin (L*z.1.1) ≠ 0 ∧ Real.sin (L*z.1.2) ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae (by exact (hm (by fun_prop)).inter (hm (by fun_prop)))]
    exact hp.mono fun x hx => ae_of_all _ fun _ => hx
  exact coordT_pres.quasiMeasurePreserving.ae hpt

noncomputable def wt (x : ℝ) : ℝ := |Real.sin (Real.pi * x)| ^ (-(3/4 : ℝ))
lemma wt_pos (x : ℝ) : 0 ≤ wt x := Real.rpow_nonneg (abs_nonneg _) _
lemma wt_meas : Measurable wt := by unfold wt; fun_prop
lemma wt_per : Function.Periodic wt 1 := by
  intro x
  simp [wt, mul_add, Real.sin_add_pi]
lemma wt_int (a b : ℝ) : IntervalIntegrable wt volume a b := by
  apply wt_per.intervalIntegrable₀ one_ne_zero _ a b
  have hp : IntervalIntegrable wt volume 0 (1/2 : ℝ) := by
    have hb : IntervalIntegrable (fun x : ℝ => (2*x) ^ (-(3/4 : ℝ))) volume 0 (1/2 : ℝ) := by
      simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(3/4 : ℝ)) (by norm_num)).comp_mul_left (c := 2)
    apply hb.mono_fun wt_meas.aestronglyMeasurable
    change ∀ᵐ x ∂volume.restrict (uIoc (0:ℝ) (1/2)), ‖wt x‖ ≤ ‖(2*x) ^ (-(3/4:ℝ))‖
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ae_of_all _ fun x hx => by
      have hx2 : 0 < 2*x := by have := hx.1; positivity
      have h := Real.mul_le_sin (x := Real.pi*x) (by have := hx.1; positivity) (by
        nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le])
      have hh : 2*x ≤ Real.sin (Real.pi*x) := by
        convert h using 1
        field_simp [Real.pi_ne_zero]
      rw [Real.norm_eq_abs, abs_of_nonneg (wt_pos x), Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx2.le _)]
      exact Real.rpow_le_rpow_of_nonpos hx2 (hh.trans (le_abs_self _)) (by norm_num)
  refine hp.trans ?_
  have hfun : (fun x => wt (1-x)) = wt := by
    funext x
    simp [wt, mul_sub, Real.sin_pi_sub]
  have h := hp.comp_sub_left 1
  rw [hfun] at h
  norm_num at h ⊢
  exact h.symm
lemma wt_rescale {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun x => wt (k*x)) volume a b := by
  simpa [mul_div_cancel_left₀, hk, mul_comm] using (wt_int (a*k) (b*k)).comp_mul_left (c := k)
lemma wt_rescale_int (k : ℕ) (hk : k ≠ 0) :
    (∫ x in (-1:ℝ)..1, wt ((k:ℝ)*x)) = ∫ x in (-1:ℝ)..1, wt x := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left wt hn]
  have h₁ := wt_per.intervalIntegral_add_zsmul_eq (2*(k:ℤ)) (-(k:ℝ)) wt_int
  have h₂ := wt_per.intervalIntegral_add_eq (-(k:ℝ)) (-1)
  have h₃ := wt_per.intervalIntegral_add_zsmul_eq (2:ℤ) (-1) wt_int
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_one] at h₁ h₃
  norm_num at h₃ h₂
  rw [show -(k:ℝ) + 2 * (k:ℝ) = k by ring, h₂] at h₁
  rw [mul_neg, mul_one, h₁, h₃, smul_eq_mul]
  field_simp
noncomputable def W (k : ℝ) (z : ST) := wt (k*xc 0 z) * wt (k*xc 1 z)
lemma W_nonneg (k : ℝ) (z : ST) : 0 ≤ W k z := mul_nonneg (wt_pos _) (wt_pos _)
lemma W_intBox {k : ℝ} (hk : k ≠ 0) (a b c : ℝ) : IntegrableOn (W k) (box a b c) mu := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-a) a)
  have H : Integrable (fun x => wt (k*x)) ν := (wt_rescale hk (-a) a).1
  refine (coordT_pres.integrableOn_comp_preimage coordsT.measurableEmbedding
    (f := fun z => wt (k*z.1.1)*wt (k*z.1.2)) (s := (Ioc (-a) a ×ˢ Ioc (-a) a) ×ˢ Ioc b c)).2 ?_
  unfold IntegrableOn
  simp only [← Measure.prod_restrict]
  exact (H.mul_prod H).comp_fst (volume.restrict (Ioc b c))
lemma W_local {k : ℝ} (hk : k ≠ 0) : LocallyIntegrable (W k) mu :=
  loc_box fun m _ => W_intBox hk m (-m) m
lemma W_int {k : ℕ} (hk : k ≠ 0) :
    (∫ z in box 1 (-1) 0, W (k:ℝ) z ∂mu) = (∫ x in (-1:ℝ)..1, wt x)^2 := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-1) 1)
  let νt := (volume : Measure ℝ).restrict (Ioc (-1) 0)
  have hp := coordT_pres.restrict_preimage (s := ((Ioc (-1) 1 ×ˢ Ioc (-1) 1) ×ˢ Ioc (-1) 0))
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
  have he := hp.integral_comp coordsT.measurableEmbedding
    (fun z : (ℝ × ℝ) × ℝ => wt ((k:ℝ)*z.1.1)*wt ((k:ℝ)*z.1.2))
  change (∫ z in box 1 (-1) 0, W (k:ℝ) z ∂mu) = _ at he
  rw [he]
  simp only [← Measure.prod_restrict]
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have H : Integrable (fun x => wt ((k:ℝ)*x)) ν := (wt_rescale hn (-1) 1).1
  rw [integral_prod _ ((H.mul_prod H).comp_fst νt)]
  have ht : νt Set.univ = 1 := by simp [νt, Real.volume_Ioc]
  have hec (x : ℝ × ℝ) : (∫ _ : ℝ, wt ((k:ℝ)*x.1)*wt ((k:ℝ)*x.2) ∂νt) =
      wt ((k:ℝ)*x.1)*wt ((k:ℝ)*x.2) := by
    rw [integral_const, Measure.real, ht]; simp
  simp_rw [hec]
  have hW : (∫ x, wt ((k:ℝ)*x) ∂ν) = ∫ x in (-1:ℝ)..1, wt x :=
    (intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)).symm.trans (wt_rescale_int k hk)
  rw [integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ => wt ((k:ℝ)*x)) (fun x : ℝ => wt ((k:ℝ)*x)), hW, pow_two]

noncomputable def sn (L : ℝ) (i : Fin 2) (z : ST) := Real.sin (L*xc i z)
noncomputable def cs (L : ℝ) (i : Fin 2) (z : ST) := Real.cos (L*xc i z)
noncomputable def pp (L : ℝ) (z : ST) (i : Fin 2) := (sn L i z)^2
noncomputable def ww (L : ℝ) (z : ST) (i : Fin 2) := sn L i z * cs L i z
noncomputable def ss (L : ℝ) (z : ST) := pp L z 0 + pp L z 1
noncomputable def uu (L e : ℝ) (z : ST) := tc z - L⁻¹^2 * (ss L z+e)^(1/4:ℝ)
noncomputable def gx (L e : ℝ) (i : Fin 2) (z : ST) := -(1/2 : ℝ) * L⁻¹ * ww L z i * (ss L z+e)^(-(3/4:ℝ))
noncomputable def hx (L e : ℝ) (i j : Fin 2) (z : ST) :=
  (ss L z+e)^(-(3/4:ℝ)) *
  ( (3/4)*ww L z i*ww L z j/(ss L z+e) - (1/2)*dd i j*(1-2*pp L z j))
lemma pp_bound (L : ℝ) (z : ST) (i : Fin 2) : 0 ≤ pp L z i ∧ pp L z i ≤ 1 := by
  unfold pp sn
  exact ⟨sq_nonneg _, by nlinarith [Real.sin_le_one (L*xc i z),Real.neg_one_le_sin (L*xc i z)]⟩
lemma ww_sq (L : ℝ) (z : ST) (i : Fin 2) : (ww L z i)^2 = pp L z i * (1-pp L z i) := by
  unfold ww pp sn cs
  rw [mul_pow, Real.cos_sq']
lemma ss_bound (L : ℝ) (z : ST) : 0 ≤ ss L z ∧ ss L z ≤ 2 := by
  have a := pp_bound L z 0; have b := pp_bound L z 1
  unfold ss; constructor <;> linarith
lemma ss_diff (L : ℝ) (z : ST) : HasFDerivAt (ss L)
    (∑ i : Fin 2, (2*L*ww L z i) • xc i) z := by
  have hp (i : Fin 2) : HasFDerivAt (fun z => pp L z i) ((2*L*ww L z i) • xc i) z := by
    have h := ((((xc i).hasFDerivAt (x := z)).const_mul L).sin).pow 2
    have he : (2*L*ww L z i) • xc i = ((2:ℕ) • Real.sin (L*xc i z)^(2-1:ℕ)) • Real.cos (L*xc i z) • L • xc i := by
      apply ContinuousLinearMap.ext; intro v
      simp [ww,sn,cs]; ring
    rw [he]
    exact h
  rw [Fin.sum_univ_two]
  exact (hp 0).add (hp 1)
lemma ww_diff (L : ℝ) (z : ST) (j : Fin 2) : HasFDerivAt (fun z => ww L z j)
    ((L*(1-2*pp L z j)) • xc j) z := by
  have h := ((xc j).hasFDerivAt (x := z)).const_mul L
  have he : (L*(1-2*pp L z j)) • xc j =
       Real.sin (L*xc j z) • (-Real.sin (L*xc j z)) • L • xc j +
       Real.cos (L*xc j z) • Real.cos (L*xc j z) • L • xc j := by
    apply ContinuousLinearMap.ext; intro v
    simp [pp,sn]
    linear_combination -L * xc j v * (Real.sin_sq_add_cos_sq (L*xc j z))
  rw [he]
  exact h.sin.mul h.cos
lemma ss_eval (L : ℝ) (z : ST) (i : Fin 2) :
    (∑ j : Fin 2, (2*L*ww L z j) • xc j) (spatialDirection i) = 2*L*ww L z i := by
  fin_cases i <;> simp [dd, Fin.sum_univ_two]
lemma drp (L e a : ℝ) (z : ST) (he : 0 < ss L z + e) :
    HasFDerivAt (fun z => (ss L z+e)^a)
      ((a*(ss L z+e)^(a-1)) • (∑ i : Fin 2, (2*L*ww L z i) • xc i)) z :=
  ((ss_diff L z).add_const e).rpow_const (Or.inl he.ne')
lemma uu_diff (L e : ℝ) (z : ST) (hL : L ≠ 0) (he : 0 < ss L z + e) :
    ∃ D : ST →L[ℝ] ℝ, HasFDerivAt (uu L e) D z ∧
      (∀ i, D (spatialDirection i) = gx L e i z) ∧ D (0,1) = 1 := by
  refine ⟨_, (tc.hasFDerivAt).sub ((drp L e (1/4) z he).const_mul (L⁻¹^2)), ?_, ?_⟩
  · intro i
    simp only [sub_apply, smul_apply, smul_eq_mul, tc_sp, ss_eval, gx]
    norm_num1
    field_simp
    ring
  · simp
lemma gx_diff (L e : ℝ) (z : ST) (i j : Fin 2) (hL : L ≠ 0) (he : 0 < ss L z + e) :
    ∃ D : ST →L[ℝ] ℝ, HasFDerivAt (gx L e j) D z ∧ D (spatialDirection i) = hx L e i j z := by
  refine ⟨_, ((ww_diff L z j).const_mul (-(1/2:ℝ)*L⁻¹)).mul
    (drp L e (-(3/4)) z he), ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, xc_sp, ss_eval, hx]
  rw [Real.rpow_sub he, Real.rpow_one]
  field_simp
  ring
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 := by
  dsimp [eps]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma dif_meas (L e : ℝ) (i j : Fin 2) : Measurable (uu L e) ∧ Measurable (gx L e i) ∧ Measurable (hx L e i j) := by
  unfold uu gx hx ss pp ww sn cs
  refine ⟨?_,?_,?_⟩ <;> fun_prop
lemma dif_cont (L : ℝ) (i j : Fin 2) (z : ST) (hs : 0 < ss L z) :
    ContinuousAt (fun e => uu L e z) 0 ∧ ContinuousAt (fun e => gx L e i z) 0 ∧
      ContinuousAt (fun e => hx L e i j z) 0 := by
  have h : ContinuousAt (fun e => ss L z + e) 0 := by fun_prop
  have hn : ss L z + (0:ℝ) ≠ 0 := by simpa using hs.ne'
  have h1 := h.rpow_const (p := (1/4 : ℝ)) (Or.inl hn)
  have h2 := h.rpow_const (p := -(3/4 : ℝ)) (Or.inl hn)
  refine ⟨?_,?_,?_⟩
  · unfold uu; exact continuousAt_const.sub (continuousAt_const.mul h1)
  · unfold gx; exact continuousAt_const.mul h2
  · unfold hx; exact h2.mul ((continuousAt_const.div h hn).sub continuousAt_const)
lemma ww_bound (L : ℝ) (z : ST) (i : Fin 2) : (ww L z i)^2 ≤ ss L z ∧ |ww L z i| ≤ 1 := by
  have hs : pp L z i ≤ ss L z := by
    fin_cases i
    · exact le_add_of_nonneg_right (pp_bound L z 1).1
    · exact le_add_of_nonneg_left (pp_bound L z 0).1
  have h := ww_sq L z i
  have hp := pp_bound L z i
  refine ⟨by nlinarith only [h,hs,sq_nonneg (pp L z i)], ?_⟩
  rw [abs_le]
  constructor <;> nlinarith only [h,hp.2,sq_nonneg (pp L z i)]
lemma pow_cap {q e : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e) (h : e ≤ 1) (hq' : q ≤ 2) :
    (q+e)^(1/4:ℝ) ≤ 3 :=
  (Real.rpow_le_rpow (by positivity) (by linarith : q+e ≤ 3) (by norm_num)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1/4:ℝ) ≤ 1))
lemma dif_bounds (L e : ℝ) (i j : Fin 2) (z : ST) (hs : 0 < ss L z) (he : 0 ≤ e) (he' : e ≤ 1) :
    ‖uu L e z‖ ≤ |tc z| + 3*L⁻¹^2 ∧
    ‖gx L e i z‖ ≤ (|L⁻¹|/2) * (ss L z)^(-(3/4:ℝ)) ∧
    ‖hx L e i j z‖ ≤ 2 * (ss L z)^(-(3/4:ℝ)) := by
  have hp : 0 < ss L z + e := by positivity
  have hh := Real.rpow_le_rpow_of_nonpos hs (le_add_of_nonneg_right he) (by norm_num : -(3/4:ℝ) ≤ 0)
  have hq := Real.rpow_nonneg hp.le (-(3/4:ℝ))
  have hi := ww_bound L z i
  have hj := ww_bound L z j
  have hr : |ww L z i * ww L z j| ≤ ss L z := by
    rw [abs_le]; constructor <;> nlinarith only [hi.1,hj.1,sq_nonneg (ww L z i+ww L z j),
      sq_nonneg (ww L z i-ww L z j)]
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_eq_abs, uu]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (L⁻¹^2), abs_of_nonneg (sq_nonneg L⁻¹), abs_of_nonneg (Real.rpow_nonneg hp.le (1/4:ℝ))]
    have hh' := mul_le_mul_of_nonneg_left (pow_cap hs.le he he' (ss_bound L z).2) (sq_nonneg L⁻¹)
    linarith
  · simp only [Real.norm_eq_abs, gx, abs_mul, abs_of_nonneg hq, abs_neg]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hh' := mul_le_mul hi.2 hh hq (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_left hh' (abs_nonneg L⁻¹)]
  · rw [Real.norm_eq_abs, hx, abs_mul, abs_of_nonneg hq]
    have hδ : |dd i j| ≤ 1 := by by_cases h : i=j <;> simp [dd,h]
    have hpp := pp_bound L z j
    have hpp' : |1-2*pp L z j| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hpp.1,hpp.2]
    have hmul := mul_le_mul hδ hpp' (abs_nonneg _) (zero_le_one' ℝ)
    have hdiv : |(3/4)*ww L z i*ww L z j/(ss L z+e)| ≤ 3/4 := by
      rw [abs_div,abs_of_pos hp, mul_assoc (3/4:ℝ),abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
      exact (div_le_iff₀ hp).2 (mul_le_mul_of_nonneg_left (hr.trans (le_add_of_nonneg_right he)) (by norm_num))
    have hinner : |3/4 * ww L z i * ww L z j / (ss L z + e) - 1/2 * dd i j * (1-2*pp L z j)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith only [hdiv,hmul]
    simpa [mul_comm] using mul_le_mul hh hinner (abs_nonneg _) (Real.rpow_nonneg hs.le _)
lemma ae_dom {k : ℝ} (hk : k ≠ 0) : ∀ᵐ z ∂mu,
    0 < ss (k*Real.pi) z ∧ (ss (k*Real.pi) z)^(-(3/4:ℝ)) ≤ W k z := by
  filter_upwards [ae_sin (mul_ne_zero hk Real.pi_ne_zero)] with z hz
  let a := sn (k*Real.pi) 0 z
  let b := sn (k*Real.pi) 1 z
  have hp : 0 < |a| * |b| := mul_pos (abs_pos.mpr hz.1) (abs_pos.mpr hz.2)
  have hab : |a| * |b| ≤ ss (k*Real.pi) z := by
    change |a| * |b| ≤ a^2+b^2
    nlinarith only [sq_nonneg (|a|-|b|), sq_nonneg a, sq_nonneg b, sq_abs a, sq_abs b]
  refine ⟨hp.trans_le hab, ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos hp hab (by norm_num : -(3/4:ℝ) ≤ 0)
  rw [Real.mul_rpow (abs_nonneg a) (abs_nonneg b)] at h
  simpa only [a,b,sn,W,wt,mul_assoc,mul_comm k Real.pi] using h

lemma weak_smooth {f g : ST → ℝ} {v : ST} (hf : LocallyIntegrable f mu)
    (hg : LocallyIntegrable g mu) (hd : ∀ z, ∃ D : ST →L[ℝ] ℝ,
       HasFDerivAt f D z ∧ D v = g z) : HasWeakDirectionalDerivative mu v f g := by
  have hdiff (z : ST) : DifferentiableAt ℝ f z := by
    obtain ⟨D,hD,_⟩ := hd z
    exact hD.differentiableAt
  have he (z : ST) : fderiv ℝ f z v = g z := by
    obtain ⟨D,hD,he⟩ := hd z
    rwa [hD.fderiv]
  refine ⟨hf,hg,?_⟩
  intro φ hφ hφc
  have cφ := hφ.continuous
  have cφ' : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport (fun z => fderiv ℝ φ z v) := hφc.fderiv_apply ℝ v
  have hi₀ := hf.integrable_smul_right_of_hasCompactSupport cφ hφc
  have hi₁ := hf.integrable_smul_right_of_hasCompactSupport cφ' hc'
  have hi₂ := hg.integrable_smul_right_of_hasCompactSupport cφ hφc
  simp only [smul_eq_mul] at hi₀ hi₁ hi₂
  have hing : Integrable (fun z => fderiv ℝ f z v * φ z) mu := by simpa only [he] using hi₂
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hing hi₁ hi₀
     (fun z _ => hdiff z) (fun z _ => hφ.differentiable (by simp) z)
  simpa only [he, neg_neg] using congrArg Neg.neg h.symm
lemma weak_lim {f g : ST → ℝ} {fn gn : ℕ → ST → ℝ} {v : ST} {F G : ST → ℝ}
    (hf : LocallyIntegrable F mu) (hg : LocallyIntegrable G mu)
    (mf : AEStronglyMeasurable f mu) (mg : AEStronglyMeasurable g mu)
    (hboundf : ∀ᵐ z ∂mu, ‖f z‖ ≤ F z ∧ ∀ n, ‖fn n z‖ ≤ F z)
    (hboundg : ∀ᵐ z ∂mu, ‖g z‖ ≤ G z ∧ ∀ n, ‖gn n z‖ ≤ G z)
    (wf : ∀ᵐ z ∂mu, Tendsto (fun n => fn n z) atTop (𝓝 (f z)))
    (wg : ∀ᵐ z ∂mu, Tendsto (fun n => gn n z) atTop (𝓝 (g z)))
    (hn : ∀ n, HasWeakDirectionalDerivative mu v (fn n) (gn n)) :
    HasWeakDirectionalDerivative mu v f g := by
  refine ⟨hf.mono mf (hboundf.mono fun z hz => hz.1.trans (le_abs_self _)),
    hg.mono mg (hboundg.mono fun z hz => hz.1.trans (le_abs_self _)),?_⟩
  intro φ hφ hc
  have cφ' : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport (fun z => fderiv ℝ φ z v) := hc.fderiv_apply ℝ v
  have aux {kn : ℕ → ST → ℝ} {k K ψ : ST → ℝ} (hK : LocallyIntegrable K mu)
      (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
      (hm : ∀ n, AEStronglyMeasurable (kn n) mu)
      (hb : ∀ᵐ z ∂mu, ∀ n, ‖kn n z‖ ≤ K z)
      (hw : ∀ᵐ z ∂mu, Tendsto (fun n => kn n z) atTop (𝓝 (k z))) :
      Tendsto (fun n => ∫ z, kn n z * ψ z ∂mu) atTop (𝓝 (∫ z, k z * ψ z ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => K z * ‖ψ z‖)
    · exact fun n => (hm n).mul hψ.measurable.aestronglyMeasurable
    · exact (hK.integrable_smul_right_of_hasCompactSupport hψ.norm hs.norm)
    · intro n
      filter_upwards [hb] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hz n) (norm_nonneg _)
    · exact hw.mono fun z hz => hz.mul tendsto_const_nhds
  have a := aux hf cφ' hc' (fun n => (hn n).1.aestronglyMeasurable)
    (hboundf.mono fun _ h => h.2) wf
  have b := aux hg hφ.continuous hc (fun n => (hn n).2.1.aestronglyMeasurable)
    (hboundg.mono fun _ h => h.2) wg
  have eqh : (fun n => ∫ z, gn n z * φ z ∂mu) = (fun n => -(∫ z, fn n z * fderiv ℝ φ z v ∂mu)) :=
    funext fun n => (hn n).2.2 φ hφ hc
  rw [eqh] at b
  exact tendsto_nhds_unique b a.neg
lemma dif_weak {k : ℝ} (hk : k ≠ 0) (L : ℝ) (hL : L = k*Real.pi) :
    (∀ i, HasWeakDirectionalDerivative mu (spatialDirection i) (uu L 0) (gx L 0 i)) ∧
    (∀ i j, HasWeakDirectionalDerivative mu (spatialDirection i) (gx L 0 j) (hx L 0 i j)) ∧
    HasWeakDirectionalDerivative mu (0,1) (uu L 0) (fun _ => 1) := by
  have hLn : L ≠ 0 := hL ▸ mul_ne_zero hk Real.pi_ne_zero
  have ha : ∀ᵐ z ∂mu, 0 < ss L z ∧ (ss L z)^(-(3/4:ℝ)) ≤ W k z := by rw [hL]; exact ae_dom hk
  let U := fun z : ST => |tc z| + 3*L⁻¹^2
  let G := fun z : ST => (|L⁻¹|/2) * W k z
  let H := fun z : ST => 2 * W k z
  have iu : LocallyIntegrable U mu := (show Continuous U by unfold U; fun_prop).locallyIntegrable
  have ig : LocallyIntegrable G mu := (W_local hk).smul (|L⁻¹|/2)
  have ih : LocallyIntegrable H mu := (W_local hk).smul (2:ℝ)
  have io : LocallyIntegrable (fun _ : ST => (1:ℝ)) mu := continuous_const.locallyIntegrable
  have hb (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (i j : Fin 2) : ∀ᵐ z ∂mu,
      ‖uu L e z‖ ≤ U z ∧ ‖gx L e i z‖ ≤ G z ∧ ‖hx L e i j z‖ ≤ H z := by
    filter_upwards [ha] with z hz
    obtain ⟨a,b,c⟩ := dif_bounds L e i j z hz.1 he he'
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_left hz.2 (by positivity)),
      c.trans (mul_le_mul_of_nonneg_left hz.2 (by norm_num))⟩
  have hbn (i j : Fin 2) : ∀ᵐ z ∂mu, ∀ n,
      ‖uu L (eps n) z‖ ≤ U z ∧ ‖gx L (eps n) i z‖ ≤ G z ∧ ‖hx L (eps n) i j z‖ ≤ H z :=
    ae_all_iff.mpr fun n => hb (eps n) (eps_pos n).le (eps_le n) i j
  have liu (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) : LocallyIntegrable (uu L e) mu :=
    iu.mono (dif_meas L e 0 0).1.aestronglyMeasurable ((hb e he he' 0 0).mono fun _ h => h.1.trans (le_abs_self _))
  have lig (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (i : Fin 2) : LocallyIntegrable (gx L e i) mu :=
    ig.mono (dif_meas L e i 0).2.1.aestronglyMeasurable ((hb e he he' i 0).mono fun _ h => h.2.1.trans (le_abs_self _))
  have lih (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (i j : Fin 2) : LocallyIntegrable (hx L e i j) mu :=
    ih.mono (dif_meas L e i j).2.2.aestronglyMeasurable ((hb e he he' i j).mono fun _ h => h.2.2.trans (le_abs_self _))
  have hpe (n : ℕ) (z : ST) : 0 < ss L z + eps n := add_pos_of_nonneg_of_pos (ss_bound L z).1 (eps_pos n)
  have bu : ∀ᵐ z ∂mu, ‖uu L 0 z‖ ≤ U z ∧ ∀ n, ‖uu L (eps n) z‖ ≤ U z :=
    (hb 0 le_rfl zero_le_one 0 0).and (hbn 0 0) |>.mono fun z h => ⟨h.1.1,fun n => (h.2 n).1⟩
  have bg (i : Fin 2) : ∀ᵐ z ∂mu, ‖gx L 0 i z‖ ≤ G z ∧ ∀ n, ‖gx L (eps n) i z‖ ≤ G z :=
    (hb 0 le_rfl zero_le_one i 0).and (hbn i 0) |>.mono fun z h => ⟨h.1.2.1,fun n => (h.2 n).2.1⟩
  have bh (i j : Fin 2) : ∀ᵐ z ∂mu, ‖hx L 0 i j z‖ ≤ H z ∧ ∀ n, ‖hx L (eps n) i j z‖ ≤ H z :=
    (hb 0 le_rfl zero_le_one i j).and (hbn i j) |>.mono fun z h => ⟨h.1.2.2,fun n => (h.2 n).2.2⟩
  have lu : ∀ᵐ z ∂mu, Tendsto (fun n => uu L (eps n) z) atTop (𝓝 (uu L 0 z)) :=
    ha.mono fun z h => (dif_cont L 0 0 z h.1).1.tendsto.comp eps_lim
  have lg (i : Fin 2) : ∀ᵐ z ∂mu, Tendsto (fun n => gx L (eps n) i z) atTop (𝓝 (gx L 0 i z)) :=
    ha.mono fun z h => (dif_cont L i 0 z h.1).2.1.tendsto.comp eps_lim
  have lh (i j : Fin 2) : ∀ᵐ z ∂mu, Tendsto (fun n => hx L (eps n) i j z) atTop (𝓝 (hx L 0 i j z)) :=
    ha.mono fun z h => (dif_cont L i j z h.1).2.2.tendsto.comp eps_lim
  refine ⟨?_,?_,?_⟩
  · intro i
    refine weak_lim iu ig (dif_meas L 0 0 0).1.aestronglyMeasurable
      (dif_meas L 0 i 0).2.1.aestronglyMeasurable bu (bg i) lu (lg i) fun n => ?_
    refine weak_smooth (liu _ (eps_pos n).le (eps_le n)) (lig _ (eps_pos n).le (eps_le n) i) fun z => ?_
    obtain ⟨D,hD,hi,_⟩ := uu_diff L (eps n) z hLn (hpe n z)
    exact ⟨D,hD,hi i⟩
  · intro i j
    refine weak_lim ig ih (dif_meas L 0 j 0).2.1.aestronglyMeasurable
      (dif_meas L 0 i j).2.2.aestronglyMeasurable (bg j) (bh i j) (lg j) (lh i j) fun n => ?_
    exact weak_smooth (lig _ (eps_pos n).le (eps_le n) j) (lih _ (eps_pos n).le (eps_le n) i j)
      fun z => gx_diff L (eps n) z i j hLn (hpe n z)
  · refine weak_lim (gn := fun _ _ => 1) iu io (dif_meas L 0 0 0).1.aestronglyMeasurable
      aestronglyMeasurable_const bu (ae_of_all _ fun z => by simp) lu (ae_of_all _ fun z => tendsto_const_nhds) fun n => ?_
    refine weak_smooth (liu _ (eps_pos n).le (eps_le n)) io fun z => ?_
    obtain ⟨D,hD,_,ht⟩ := uu_diff L (eps n) z hLn (hpe n z)
    exact ⟨D,hD,ht⟩

noncomputable def bm (p w : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (3/4) * w i * w j / (p 0+p 1) - (1/2) * dd i j * (1-2*p i)
noncomputable def projM (p w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if 1/4 ≤ p 0 ∧ p 1 ≤ p 0 then dd 0 i * dd 0 j
  else if 1/4 ≤ p 1 then dd 1 i * dd 1 j
  else w i * w j / (p 0+p 1)
noncomputable def co (p w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  (1/100)*dd i j +
    ((p 0+p 1) ^ (3/4 : ℝ) - (1/100)*(bm p w 0 0+bm p w 1 1)) /
     (∑ a, ∑ b, projM p w a b * bm p w a b) * projM p w i j
lemma alg1 (p w : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hw : ∀ i, (w i)^2 = p i*(1-p i)) (hs : 0 < p 0+p 1) :
    (1/32 : ℝ) ≤ ∑ i, ∑ j, projM p w i j * bm p w i j := by
  have h0 := hp 0
  have h1 := hp 1
  have g0 := hw 0
  have g1 := hw 1
  have hdiag (a b d : ℝ) (hab : b ≤ a) (ha : 1/4 ≤ a) (ha' : a ≤ 1)
      (hd : d^2 = a*(1-a)) (hs : 0 < a+b) :
      (1/32 : ℝ) ≤ (3/4)*d*d/(a+b) - (1/2)*(1-2*a) := by
    have hh : (1-a)*(a-b) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have ha'' : (a-1/4)*(a+b) ≥ 0 := mul_nonneg (by linarith) hs.le
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hs).2
    nlinarith only [hh,ha'',hd]
  by_cases h : 1/4 ≤ p 0 ∧ p 1 ≤ p 0
  · simp only [projM, if_pos h]; simpa [bm, dd, Fin.sum_univ_two] using hdiag _ _ _ h.2 h.1 h0.2 g0 hs
  by_cases h' : 1/4 ≤ p 1
  · have hl : p 0 ≤ p 1 := by by_contra! hlt; exact h ⟨h'.trans hlt.le,hlt.le⟩
    simp only [projM, if_neg h, if_pos h']
    simpa [bm, dd, Fin.sum_univ_two, add_comm (p 1) (p 0)] using
      hdiag _ _ _ hl h' h1.2 g1 (by simpa [add_comm] using hs)
  have hl : p 0 < 1/4 := by by_contra! hlt; exact h ⟨hlt,by linarith⟩
  have hW : (3/4)*(p 0+p 1) ≤ (w 0)^2+(w 1)^2 := by
    nlinarith only [g0,g1,mul_nonneg h0.1 (sub_nonneg.mpr hl.le),
      mul_nonneg h1.1 (sub_nonneg.mpr (lt_of_not_ge h').le)]
  have hb : (3/4 : ℝ) ≤ ((w 0)^2+(w 1)^2)/(p 0+p 1) := (le_div_iff₀ hs).2 hW
  have haux : 0 ≤ (3/4)*(((w 0)^2+(w 1)^2)/(p 0+p 1)) - 1/2 - 1/16 := by linarith
  have he : (1/32 : ℝ) ≤ ((3/4)*(((w 0)^2+(w 1)^2)/(p 0+p 1))*((w 0)^2+(w 1)^2) -
      (1/2)*((1-2*p 0)*(w 0)^2+(1-2*p 1)*(w 1)^2))/(p 0+p 1) := by
    apply (le_div_iff₀ hs).2
    linarith only [mul_nonneg haux (sq_nonneg (w 0)), mul_nonneg haux (sq_nonneg (w 1)),
      mul_nonneg h0.1 (sq_nonneg (w 0)), mul_nonneg h1.1 (sq_nonneg (w 1)), hW, hs.le]
  convert he using 1
  simp only [projM, if_neg h, if_neg h']
  simp [Fin.sum_univ_two, bm, dd]
  ring
lemma alg (p w : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hw : ∀ i, (w i)^2 = p i*(1-p i)) (hs : 0 < p 0+p 1) :
    (∀ v : Fin 2 → ℝ,
      (1/100)*dotProduct v v ≤ dotProduct v ((co p w).mulVec v) ∧
      dotProduct v ((co p w).mulVec v) ≤ 100 * dotProduct v v) ∧
    (∀ i j, |co p w i j| ≤ 100) ∧
    (∑ i, ∑ j, co p w i j * ((p 0+p 1) ^ (-(3/4 : ℝ)) * bm p w i j)) = 1 := by
  have h0 := hp 0
  have h1 := hp 1
  have hwle : (w 0)^2+(w 1)^2 ≤ p 0+p 1 := by nlinarith only [hw 0,hw 1,sq_nonneg (p 0),sq_nonneg (p 1)]
  have hd := alg1 p w hp hw hs
  have cq (v : Fin 2 → ℝ) : 0 ≤ dotProduct v ((projM p w).mulVec v) ∧
      dotProduct v ((projM p w).mulVec v) ≤ dotProduct v v := by
    by_cases h : 1/4 ≤ p 0 ∧ p 1 ≤ p 0
    · simp only [dotProduct, Matrix.mulVec, projM, if_pos h]
      simp [Fin.sum_univ_two, dd]
      constructor <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    by_cases h' : 1/4 ≤ p 1
    · simp only [dotProduct, Matrix.mulVec, projM, if_neg h, if_pos h']
      simp [Fin.sum_univ_two, dd]
      constructor <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have hEq : dotProduct v ((projM p w).mulVec v) =
        (v 0*w 0 + v 1*w 1)^2/(p 0+p 1) := by
      simp only [dotProduct, Matrix.mulVec, projM, if_neg h, if_neg h', Fin.sum_univ_two]
      ring
    rw [hEq]
    refine ⟨by positivity,(div_le_iff₀ hs).2 ?_⟩
    have hmul := mul_nonneg (sub_nonneg.mpr hwle) (show 0 ≤ (v 0)^2+(v 1)^2 by positivity)
    simp [dotProduct, Fin.sum_univ_two]
    nlinarith only [hmul, sq_nonneg (v 0*w 1-v 1*w 0)]
  have hc (i j : Fin 2) : |projM p w i j| ≤ 1 := by
    by_cases h : 1/4 ≤ p 0 ∧ p 1 ≤ p 0
    · simp only [projM, if_pos h]; fin_cases i <;> fin_cases j <;> norm_num [dd]
    by_cases h' : 1/4 ≤ p 1
    · simp only [projM, if_neg h, if_pos h']; fin_cases i <;> fin_cases j <;> norm_num [dd]
    simp only [projM, if_neg h, if_neg h', abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    rw [one_mul, abs_le]
    have hwi (i : Fin 2) : (w i)^2 ≤ p 0+p 1 := by
      fin_cases i
      · change (w 0)^2 ≤ _; linarith only [hwle,sq_nonneg (w 1)]
      · change (w 1)^2 ≤ _; linarith only [hwle,sq_nonneg (w 0)]
    constructor <;> nlinarith only [hwi i, hwi j, sq_nonneg (w i+w j),sq_nonneg (w i-w j)]
  let d := ∑ i, ∑ j, projM p w i j * bm p w i j
  let s := p 0+p 1
  let r := s ^ (3/4 : ℝ)
  let tr := bm p w 0 0+bm p w 1 1
  have ht : -1 ≤ tr ∧ tr ≤ s - 1/4 := by
    have hh : (w 0)^2/s + (w 1)^2/s ≤ 1 := by
      rw [← add_div]; exact (div_le_one hs).2 hwle
    have hh' : 0 ≤ (w 0)^2/s + (w 1)^2/s := by positivity
    have he : tr = (3/4)*((w 0)^2/s+(w 1)^2/s) - 1 + s := by
      simp [tr,bm,dd,s]; ring
    rw [he]
    exact ⟨by linarith only [hh',hs.le],by linarith only [hh]⟩
  have hs2 : s ≤ 2 := by dsimp [s]; linarith [h0.2,h1.2]
  have hr : s/2 ≤ r ∧ r ≤ 2 := by
    refine ⟨?_, (Real.rpow_le_rpow hs.le hs2 (by norm_num)).trans ?_⟩
    · by_cases h : s ≤ 1
      · have hh := Real.rpow_le_rpow_of_exponent_ge hs h (by norm_num : (3/4:ℝ) ≤ 1)
        rw [Real.rpow_one] at hh
        change s ≤ r at hh
        linarith [hs.le]
      · exact (by linarith : s/2 ≤ 1).trans (Real.one_le_rpow (le_of_not_ge h) (by norm_num))
    · simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/4:ℝ) ≤ 1)
  have hdpos : 0 < d := by change 1/32 ≤ d at hd; linarith
  let m := (r-(1/100)*tr)/d
  have hm : 0 ≤ m ∧ m ≤ 99 := by
    change 1/32 ≤ d at hd
    exact ⟨div_nonneg (by linarith [ht.2,hr.1,hs.le]) hdpos.le,
      (div_le_iff₀ hdpos).2 (by linarith [ht.1,hr.2,hd])⟩
  have heq (i j) : co p w i j = (1/100)*dd i j + m*projM p w i j := rfl
  refine ⟨?_,?_,?_⟩
  · intro v
    have hEq : dotProduct v ((co p w).mulVec v) =
        (1/100)*dotProduct v v + m*dotProduct v ((projM p w).mulVec v) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, heq, dd]; ring
    have hv : 0 ≤ dotProduct v v := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [hEq]
    constructor
    · linarith only [mul_nonneg hm.1 (cq v).1]
    · have h := mul_le_mul (cq v).2 hm.2 hm.1 hv
      linarith
  · intro i j
    rw [heq]
    have hδ : |dd i j| ≤ 1 := by by_cases hh : i=j <;> simp [dd,hh]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hm.1, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
    nlinarith only [mul_le_mul hm.2 (hc i j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 99), hδ]
  · have he : (∑ i, ∑ j, co p w i j * (s ^ (-(3/4 : ℝ)) * bm p w i j)) =
      s ^ (-(3/4 : ℝ)) * ((1/100)*tr + m*d) := by
      simp [Fin.sum_univ_two, heq, dd, d, tr]; ring
    rw [he]
    have hmd : m*d = r-(1/100)*tr := div_mul_cancel₀ _ hdpos.ne'
    rw [hmd, show (1/100 : ℝ)*tr + (r-1/100*tr) = r by ring]
    dsimp [r]
    rw [← Real.rpow_add hs]
    norm_num
noncomputable def coeff (L : ℝ) (z : ST) := co (pp L z) (ww L z)
lemma coeff_meas (L : ℝ) (i j : Fin 2) : Measurable (fun z => coeff L z i j) := by
  unfold coeff co
  have hp (i : Fin 2) : Measurable (fun z => pp L z i) := by unfold pp sn; fun_prop
  have hw (i : Fin 2) : Measurable (fun z => ww L z i) := by unfold ww sn cs; fun_prop
  have hb (i j : Fin 2) : Measurable (fun z => bm (pp L z) (ww L z) i j) := by unfold bm; fun_prop
  have hP (i j : Fin 2) : Measurable (fun z => projM (pp L z) (ww L z) i j) := by
    unfold projM
    refine Measurable.ite ((measurableSet_le measurable_const (hp 0)).inter (measurableSet_le (hp 1) (hp 0))) measurable_const ?_
    exact Measurable.ite (measurableSet_le measurable_const (hp 1)) measurable_const (by fun_prop)
  simp only [Fin.sum_univ_two]
  fun_prop
lemma coeff_props {k : ℝ} (hk : k ≠ 0) (L : ℝ) (hL : L = k*Real.pi) :
    (∀ i j, MemLp (fun z => coeff L z i j) ⊤ mu) ∧
    (∀ᵐ z ∂mu, ∀ v, (1/100)*dotProduct v v ≤ dotProduct v ((coeff L z).mulVec v) ∧
      dotProduct v ((coeff L z).mulVec v) ≤ 100*dotProduct v v) ∧
    (∀ᵐ z ∂mu, (1:ℝ) = ∑ i, ∑ j, coeff L z i j * hx L 0 i j z) := by
  have ha : ∀ᵐ z ∂mu, 0 < ss L z := by
    rw [hL]; exact (ae_dom hk).mono fun _ h => h.1
  have h_alg := ha.mono fun z hz => alg (pp L z) (ww L z) (pp_bound L z) (ww_sq L z) hz
  refine ⟨?_, h_alg.mono fun _ h => h.1, ?_⟩
  · intro i j
    exact memLp_top_of_bound (coeff_meas L i j).aestronglyMeasurable 100 (h_alg.mono fun z h => h.2.1 i j)
  · filter_upwards [h_alg] with z hz
    have he (i j : Fin 2) : hx L 0 i j z = (ss L z)^(-(3/4:ℝ))*bm (pp L z) (ww L z) i j := by
      by_cases hij : i = j
      · subst j; simp [hx,bm,ss]
      · simp [hx,bm,ss,dd,hij]
    simpa only [he, coeff, ss] using hz.2.2.symm

lemma energy {k : ℝ} (hk : k ≠ 0) (L : ℝ) (hL : L = k*Real.pi) : ∀ᵐ z ∂mu,
    (∑ i, (gx L 0 i z)^2) ≤ 2 * (L⁻¹)^2 * W k z := by
  have ha : ∀ᵐ z ∂mu, 0 < ss L z ∧ (ss L z)^(-(3/4:ℝ)) ≤ W k z := by rw [hL]; exact ae_dom hk
  filter_upwards [ha] with z hz
  let s := ss L z
  have hs : 0 < s := hz.1
  have hpow : s^(1/4:ℝ) ≤ 3 := by
    simpa using pow_cap hs.le (e := 0) le_rfl zero_le_one (ss_bound L z).2
  have he : s * (s^(-(3/4:ℝ)))^2 = s^(1/4:ℝ)* s^(-(3/4:ℝ)) := by
    have h := Real.rpow_add hs (1:ℝ) (-(3/4:ℝ))
    rw [Real.rpow_one, show (1:ℝ) + -(3/4:ℝ) = 1/4 by norm_num] at h
    rw [h, pow_two]; ring
  have h (i : Fin 2) : (gx L 0 i z)^2 ≤ (3/4) * (L⁻¹)^2 * W k z := by
    have hi := mul_le_mul_of_nonneg_right (ww_bound L z i).1 (sq_nonneg (s^(-(3/4:ℝ))))
    change _ ≤ s * _ at hi
    rw [he] at hi
    have hb := mul_le_mul hpow hz.2 (Real.rpow_nonneg hs.le _) (by norm_num : (0:ℝ) ≤ 3)
    change s^(1/4:ℝ)*s^(-(3/4:ℝ)) ≤ _ at hb
    have hc := mul_le_mul_of_nonneg_left (hi.trans hb) (sq_nonneg L⁻¹)
    simp only [gx, add_zero, mul_pow]
    change (-(1/2:ℝ))^2 * (L⁻¹)^2 * (ww L z i)^2 * (s^(-(3/4:ℝ)))^2 ≤ _
    nlinarith only [hc]
  rw [Fin.sum_univ_two]
  nlinarith only [h 0, h 1, mul_nonneg (sq_nonneg L⁻¹) (W_nonneg k z)]

noncomputable def lower : ENNReal := ENNReal.ofReal (1/16) * ((volume : Measure (Space 2)) (Metric.ball 0 1) * ENNReal.ofReal (1/8))
def qb : Set ST := Metric.ball (0 : Space 2) 1 ×ˢ Ioc (-1) 0
lemma qb_sub : qb ⊆ box 1 (-1) 0 := by
  intro z hz
  exact box_mem (by simpa [Metric.mem_ball, dist_zero_right] using hz.1) hz.2
lemma lower_pos : 0 < lower := by
  unfold lower
  have h : 0 < (volume : Measure (Space 2)) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  positivity
lemma lower_fin : lower ≠ ⊤ := by
  unfold lower
  have h : (volume : Measure (Space 2)) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  finiteness
lemma lhs_bound (u : ST → ℝ) (b : ℝ) (hu : ∀ z, z.2 - 1/8 ≤ u z ∧ u z ≤ z.2) :
    lower ≤ ∫⁻ z, ENNReal.ofReal (|u z-b|^2) ∂mu.restrict qb := by
  let D := fun a t : ℝ => Metric.ball (0 : Space 2) 1 ×ˢ Ioc a t
  have aux (a t : ℝ) (hsub : D a t ⊆ qb) (hlen : t-a = 1/8)
      (h : ∀ z ∈ D a t, 1/4 ≤ |u z-b|) :
      lower ≤ ∫⁻ z, ENNReal.ofReal (|u z-b|^2) ∂mu.restrict qb := by
    have hm : MeasurableSet (D a t) := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioc
    calc
      lower = ∫⁻ _ : ST, ENNReal.ofReal (1/16) ∂mu.restrict (D a t) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        simp [D, lower, Measure.prod_prod, Real.volume_Ioc, hlen]
      _ ≤ ∫⁻ z, ENNReal.ofReal (|u z-b|^2) ∂mu.restrict (D a t) := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' hm]
        exact ae_of_all _ fun z hz => ENNReal.ofReal_le_ofReal (by nlinarith [h z hz, sq_nonneg (|u z-b| - 1/4)])
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  by_cases hb : -1/2 ≤ b
  · refine aux (-1) (-7/8) (fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩) (by norm_num) ?_
    intro z hz
    have hh : z.2 ≤ -7/8 := hz.2.2
    rw [abs_of_nonpos (by linarith [(hu z).2] : u z-b ≤ 0)]
    linarith [(hu z).2]
  · refine aux (-1/8) 0 (fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩) (by norm_num) ?_
    intro z hz
    have hh : (-1:ℝ)/8 < z.2 := hz.2.1
    rw [abs_of_nonneg (by linarith [(hu z).1] : 0 ≤ u z-b)]
    linarith [(hu z).1]
lemma rhs_bound {W' : ST → ℝ} {G : ST → ℝ} {B : Set ST} {K M : ℝ}
    (hW : IntegrableOn W' B mu) (hWN : ∀ z, 0 ≤ W' z) (hWB : ∫ z in B, W' z ∂mu = M)
    (hsub : qb ⊆ B) (hK : 0 ≤ K) (hG : ∀ᵐ z ∂mu, G z ≤ K * W' z) :
    (∫⁻ z, ENNReal.ofReal (G z) ∂mu.restrict qb) ≤ ENNReal.ofReal (K * M) := by
  refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans ?_
  have hgm : ∀ᵐ z ∂mu.restrict B, G z ≤ K * W' z := ae_restrict_of_ae hG
  refine (lintegral_mono_ae (hgm.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans_eq ?_
  have hi : Integrable (fun z => K * W' z) (mu.restrict B) := Integrable.const_mul hW K
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_nonneg hK (hWN z)), integral_const_mul, hWB]
lemma choose_k {C M : ℝ} (hC : 0 < C) : ∃ k : ℕ,
    k ≠ 0 ∧ 25 ≤ ((k:ℝ)*Real.pi)^2 ∧
    ENNReal.ofReal C * ENNReal.ofReal (2 * (((k:ℝ)*Real.pi)⁻¹)^2 * M) < lower := by
  have hd : 0 < lower.toReal := ENNReal.toReal_pos lower_pos.ne' lower_fin
  obtain ⟨k,hk⟩ := exists_nat_gt (max 5 (2*C*M / lower.toReal))
  have h4 : (5:ℝ) < k := lt_of_le_of_lt (le_max_left ..) hk
  have h5 : 2*C*M / lower.toReal < k := lt_of_le_of_lt (le_max_right ..) hk
  have hkp : (k:ℝ) ≤ (k:ℝ)*Real.pi := le_mul_of_one_le_right (by linarith) (by linarith [Real.pi_gt_three])
  have hkd : 0 < (k:ℝ)*Real.pi := by linarith
  have hsq : (k:ℝ) ≤ ((k:ℝ)*Real.pi)^2 := by nlinarith only [hkp,h4,mul_nonneg (show 0 ≤ (k:ℝ)*Real.pi from hkd.le) (show 0 ≤ (k:ℝ)*Real.pi - 1 by linarith)]
  refine ⟨k, by intro he; subst k; norm_num at h4, by nlinarith only [h4,hkp,sq_nonneg ((k:ℝ)*Real.pi-5)], ?_⟩
  have hreal : C*(2 * (((k:ℝ)*Real.pi)⁻¹)^2 * M) < lower.toReal := by
    have h := (div_lt_iff₀ hd).1 h5
    have hh : 2*C*M < lower.toReal * ((k:ℝ)*Real.pi)^2 := by
      exact (by linarith only [h] : 2*C*M < lower.toReal * (k:ℝ)).trans_le
        (mul_le_mul_of_nonneg_left hsq hd.le)
    rw [inv_pow, show C * (2 * (((k:ℝ)*Real.pi)^2)⁻¹ * M) = (2*C*M)/(((k:ℝ)*Real.pi)^2) by ring]
    exact (div_lt_iff₀ (sq_pos_of_pos hkd)).2 hh
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_toReal lower_fin]
  exact (ENNReal.ofReal_lt_ofReal_iff hd).2 hreal
end OMA.S_mo_277201

open OMA.S_mo_277201 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277201.main) := by
  intro hyp
  obtain ⟨C,hC,h⟩ := hyp 2 (by norm_num) 1 (1/100) 100 (by norm_num) (by norm_num) (by norm_num)
  let M := (∫ x in (-1:ℝ)..1, wt x)^2
  obtain ⟨k,hk,hL2,hsmall⟩ := choose_k (M := M) hC
  let L := (k:ℝ)*Real.pi
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨h₁,h₂,h₃⟩ := dif_weak hn L rfl
  obtain ⟨hA,hE,hP⟩ := coeff_props hn L rfl
  have H := h 0 (coeff L) (uu L 0) (gx L 0) (hx L 0) (fun _ => 1) hA hE h₁ h₂ h₃ hP
  dsimp only at H
  rw [show -(1:ℝ)^2 = -1 by norm_num] at H
  change (∫⁻ z, ENNReal.ofReal (|uu L 0 z - average (mu.restrict qb) (uu L 0)|^2) ∂mu.restrict qb) ≤ _ at H
  have hu (z : ST) : z.2 - 1/8 ≤ uu L 0 z ∧ uu L 0 z ≤ z.2 := by
    have hs := (ss_bound L z).1
    have hh : (ss L z + 0)^(1/4:ℝ) ≤ 3 := pow_cap hs le_rfl zero_le_one (ss_bound L z).2
    have hq : 0 ≤ (ss L z + 0)^(1/4:ℝ) := Real.rpow_nonneg (by positivity) _
    have hL' : 0 < L^2 := lt_of_lt_of_le (by norm_num) hL2
    have hm : (L⁻¹)^2 * (ss L z + 0)^(1/4:ℝ) ≤ 1/8 := by
      rw [inv_pow, ← div_eq_inv_mul]
      exact (div_le_iff₀ hL').2 (by linarith only [hh,hL2])
    change _ ≤ z.2 - _ ∧ z.2 - _ ≤ _
    constructor <;> linarith only [hm,mul_nonneg (sq_nonneg L⁻¹) hq]
  have hleft := lhs_bound (uu L 0) (average (mu.restrict qb) (uu L 0)) hu
  have hright := rhs_bound (W_intBox hn 1 (-1) 0) (W_nonneg (k:ℝ)) (W_int hk) qb_sub
    (show 0 ≤ 2 * (L⁻¹)^2 by positivity) (energy hn L rfl)
  exact (hleft.trans (H.trans (mul_le_mul_of_nonneg_left hright zero_le))).not_gt hsmall
