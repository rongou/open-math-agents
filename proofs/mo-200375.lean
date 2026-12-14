import OMAStatements.S_mo_200375
import Mathlib
open Filter Topology MeasureTheory Set Real OMA.S_mo_200375
noncomputable section
private def k (t : ℝ) := ∫ s in (0:ℝ)..1, exp (-t*s)
private lemma kc : Continuous k := by unfold k; fun_prop
private lemma kval {t : ℝ} (h : t ≠ 0) : k t = (1-exp (-t))/t := by
  unfold k
  have H (s : ℝ) := ((hasDerivAt_id s).const_mul (-t)).exp
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun s _ => H s) (Continuous.intervalIntegrable (by fun_prop) ..)
  simp only [id_eq, mul_one, mul_zero, exp_zero, intervalIntegral.integral_mul_const] at E
  rw [eq_div_iff h]
  linarith [show (∫ x in (0:ℝ)..1, exp (-t*x)) * -t = -((∫ x in (0:ℝ)..1, exp (-t*x))*t) by ring] 
private def F (r : ℝ) := ∫ t in (0:ℝ)..r, k t
private lemma Fd (r : ℝ) : HasDerivAt F (k r) r := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact kc.intervalIntegrable ..
  · exact kc.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact kc.continuousAt
private lemma kerLimit {c : ℝ} (hc : 0 < c) : Tendsto (fun a => F (a*c)/log a) atTop (𝓝 1) := by
  have D {x : ℝ} (hx : 1 ≤ x) := (Fd x).sub (hasDerivAt_log (by linarith : x ≠ 0))
  have B (t : ℝ) (ht : 1 ≤ t) : F t - log t ≤ F 1 ∧ F 1 - exp (-1) ≤ F t - log t := by
    have H : AntitoneOn (fun x => F x - log x) (Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici _)  (fun x hx => (D hx).continuousAt.continuousWithinAt) (fun x hx => (D (interior_subset hx)).differentiableAt.differentiableWithinAt) (by
      intro x hx; have h : 1 ≤ x := interior_subset hx; change deriv (F - log) x ≤ 0; rw [(D h).deriv, kval (by linarith), ← one_div, ← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [exp_pos (-x)]) (by linarith))
    have E (x : ℝ) := (hasDerivAt_id x).neg.exp
    have G : MonotoneOn (fun x => F x - log x - exp (-x)) (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici _)  (fun x hx => ((D hx).sub (E x)).continuousAt.continuousWithinAt) (fun x hx => ((D (interior_subset hx)).sub (E x)).differentiableAt.differentiableWithinAt) (by
      intro x hx; have h : 1 ≤ x := interior_subset hx; change 0 ≤ deriv (F - log - fun x => exp ((-id) x)) x; rw [((D h).sub (E x)).deriv, kval (by linarith)]; change 0 ≤ (1-exp (-x))/x - x⁻¹ - exp (-x)*(-1); field_simp [show 0 < x by linarith]; nlinarith [mul_nonneg (exp_pos (-x)).le (sub_nonneg.mpr h)])
    have U := H (Set.mem_Ici.mpr le_rfl) ht ht
    have L := G (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [log_one, sub_zero] at U L
    exact ⟨U, by linarith [exp_pos (-t)]⟩
  have lim (d : ℝ) : Tendsto (fun a => 1 + d / log a) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := d)).div_atTop tendsto_log_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (log c + F 1 - exp (-1))) (lim (log c + F 1))
  all_goals
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (1/c)] with a ha h
    have ha' : 0 < a := by linarith
    have H := B (a*c) ((div_le_iff₀ hc).mp h)
    rw [log_mul ha'.ne' hc.ne'] at H
    have hp := log_pos ha
    field_simp
    linarith [H.1,H.2] 
private lemma rect {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (∫ z in x..1, ∫ w in y..1, exp (-a*(z-x)*(w-y))) = F (a*((1-x)*(1-y)))/a := by
  have inner (z : ℝ) : (∫ w in y..1, exp (-a*(z-x)*(w-y))) = (1-y)*k (a*(z-x)*(1-y)) := by
    unfold k
    by_cases h : y = 1
    · simp [h]
    have E := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := 1) (fun w => exp (-a*(z-x)*(w-y))) (sub_ne_zero.mpr (Ne.symm h)) y
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, add_sub_cancel_right, smul_eq_mul] at E
    rw [← div_eq_inv_mul, eq_div_iff (sub_ne_zero.mpr (Ne.symm h))] at E
    rw [← E, mul_comm]; congr 1; apply intervalIntegral.integral_congr; intro s hs; congr 1; ring
  simp_rw [inner]
  have K := kc
  have D (z : ℝ) := (Fd (a*((z-x)*(1-y)))).comp z ((((hasDerivAt_id z).sub_const x).mul_const (1-y)).const_mul a)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1) (fun z _ => D z) (Continuous.intervalIntegrable (by fun_prop (disch := exact kc)) ..)
  simp only [Function.comp_def, id_eq, sub_self, zero_mul, mul_zero] at E
  unfold F at E ⊢
  simp only [intervalIntegral.integral_same, sub_zero] at E
  rw [eq_div_iff ha.ne']
  convert E using 1
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro z hz
  ring_nf
private lemma aux {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hm : ∀ a, Continuous (f a)) (hg : Continuous g)
    (hb : ∀ᶠ a in atTop, ∀ x ∈ Ioc (0:ℝ) 1, |f a x| ≤ 2)
    (hl : ∀ x ∈ Ioo (0:ℝ) 1, Tendsto (fun a => f a x) atTop (𝓝 (g x))) :
    Tendsto (fun a => ∫ x in (0:ℝ)..1, f a x) atTop (𝓝 (∫ x in (0:ℝ)..1, g x)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
  · exact .of_forall fun a => (hm a).aestronglyMeasurable
  · filter_upwards [hb] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ha x hx
  · simp
  · apply (ae_restrict_iff' measurableSet_Ioc).2
    have M : ∀ᵐ x : ℝ, x ≠ 1 := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := volume) (1:ℝ))
    filter_upwards [M] with x h hx
    exact hl x ⟨hx.1, lt_of_le_of_ne hx.2 h⟩
theorem OMA.solution : type_of% @OMA.S_mo_200375.main := by
  have fc : Continuous F := continuous_iff_continuousAt.mpr fun x => (Fd x).continuousAt
  have mono : Monotone F := monotone_of_deriv_nonneg (fun x => (Fd x).differentiableAt) fun x => by
    rw [(Fd x).deriv]; unfold k; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le
  let f := fun (a x y : ℝ) => F (a*((1-x)*(1-y))) / log a
  have bound : ∀ᶠ a in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f a x y| ≤ 2 := by
    have H := (kerLimit zero_lt_one).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))
    filter_upwards [H, eventually_gt_atTop (1:ℝ)] with a ha h x hx y hy
    have h0 : F 0 = 0 := by simp [F]
    have U : a*((1-x)*(1-y)) ≤ a := by
      calc
        _ ≤ a*(1*1) := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) (by linarith [hy.2]) zero_le_one) (by linarith)
        _ = a := by ring
    have L := mono (show 0 ≤ a*((1-x)*(1-y)) by exact mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)))
    dsimp [f]; rw [abs_of_nonneg (div_nonneg (h0 ▸ L) (log_pos h).le)]
    exact (div_le_div_of_nonneg_right (mono U) (log_pos h).le).trans (by simpa using ha.le)
  have C (a x : ℝ) : Continuous (f a x) := by dsimp [f]; fun_prop
  have G (a : ℝ) : Continuous (fun x => ∫ y in (0:ℝ)..1, f a x y) := by dsimp [f]; fun_prop
  have T := aux G (g := fun _ => 1) continuous_const (by
    filter_upwards [bound] with a ha x hx
    apply le_trans (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
    calc _ ≤ ∫ y in (0:ℝ)..1, (2:ℝ) := intervalIntegral.integral_mono_on zero_le_one ((C a x).abs.intervalIntegrable ..) (continuous_const.intervalIntegrable ..) (ha x ⟨hx.1.le,hx.2⟩)
         _ = _ := by simp) (by
    intro x hx
    have L := aux (fun a => C a x) (g := fun _ => 1) continuous_const (by filter_upwards [bound] with a ha y hy; exact ha x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2⟩) (by intro y hy; exact kerLimit (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)))
    simpa using L)
  apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using T).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
  simp only [I, rect (lt_trans zero_lt_one ha), f, intervalIntegral.integral_div]
  field_simp
