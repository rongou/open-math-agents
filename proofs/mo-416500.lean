import OMAStatements.S_mo_416500

open MeasureTheory ProbabilityTheory OMA.S_mo_416500 Filter
open scoped Topology ENNReal

lemma cutoff_avg_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : Integrable id ν) (h2 : Integrable (fun y : ℝ => y^2) ν) (hm : ∫ y : ℝ, y ∂ν = 0)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Real.exp (-r*x^2) * (1 - r * ∫ y : ℝ, y^2 ∂ν) ≤ ∫ y : ℝ, Real.exp (-r*(x-y)^2) ∂ν := by
  have hy : Integrable (fun y : ℝ => y) ν := h1
  have hs : Integrable (fun y : ℝ => 1-r*y^2) ν := (integrable_const _).sub (h2.const_mul r)
  have hi := hs.add (hy.const_mul (2*r*x))
  have hj : Integrable (fun y : ℝ => Real.exp (-r*(x-y)^2)) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sq_nonneg _)
  calc
    _ = ∫ y : ℝ, Real.exp (-r*x^2) * ((1-r*y^2)+2*r*x*y) ∂ν := by
      rw [integral_const_mul, integral_add hs (hy.const_mul _), integral_sub (integrable_const _) (h2.const_mul r)]
      simp [integral_const_mul]
      change ∫ y : ℝ, (2*r*x)*(fun u : ℝ => u) y ∂ν = 0
      rw [integral_const_mul, hm, mul_zero]
    _ ≤ _ := by
      apply integral_mono (hi.const_mul _) hj
      intro y
      dsimp
      rw [show -r*(x-y)^2 = -r*x^2 + (-r*y^2+2*r*x*y) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-r*y^2+2*r*x*y)]) (Real.exp_pos _).le

lemma cutoff_swap {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r)
    {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ} (hc : ∀ x, ‖b x‖ ≤ C) :
    (∫ x : ℝ, Real.exp (-r*x^2) * ∫ y : ℝ, b (x+y) ∂ν) =
      (∫ x : ℝ, (∫ y : ℝ, Real.exp (-r*(x-y)^2) ∂ν) * b x) ∧
    Integrable (fun x : ℝ => (∫ y : ℝ, Real.exp (-r*(x-y)^2) ∂ν) * b x) := by
  let w := fun x : ℝ => Real.exp (-r*x^2)
  have hw : Integrable w := integrable_exp_neg_mul_sq hr
  have hmeas : Measurable w := by dsimp [w]; fun_prop
  have hprod : Integrable (fun p : ℝ × ℝ => w p.1 * b (p.1+p.2)) (volume.prod ν) := by
    apply (hw.mul_prod (integrable_const (μ := ν) C)).mono (by fun_prop)
    filter_upwards with p
    simp only [norm_mul]; exact mul_le_mul_of_nonneg_left ((hc _).trans (le_abs_self C)) (norm_nonneg _)
  have hs (y : ℝ) : (∫ x : ℝ, w x * b (x+y)) = ∫ x : ℝ, w (x-y) * b x := by
    simpa using integral_add_right_eq_self (fun x : ℝ => w (x-y) * b x) y
  have hp : Integrable (fun p : ℝ × ℝ => w (p.1-p.2) * b p.1) (volume.prod ν) := by
    apply integrable_swap_iff.mp
    apply (integrable_prod_iff (by fun_prop)).mpr
    constructor
    · filter_upwards with y
      apply ((hw.comp_sub_right y).mul_const C).mono (by fun_prop)
      filter_upwards with x
      simp only [Function.comp_apply, Prod.swap_prod_mk, norm_mul]; exact mul_le_mul_of_nonneg_left ((hc _).trans (le_abs_self C)) (norm_nonneg _)
    · have hsm : StronglyMeasurable (fun p : ℝ × ℝ => ‖w (p.2-p.1) * b p.2‖) := by fun_prop
      apply (integrable_const ((∫ x : ℝ, ‖w x‖) * C)).mono' hsm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      calc
        _ ≤ ∫ x : ℝ, ‖w (x-y)‖ * C := by
          apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) ((hw.comp_sub_right y).norm.mul_const C)
          filter_upwards with x
          simpa only [Function.comp_apply, Prod.swap_prod_mk, norm_mul] using mul_le_mul_of_nonneg_left (hc x) (norm_nonneg (w (x-y)))
        _ = _ := by rw [integral_mul_const, integral_sub_right_eq_self (fun x : ℝ => ‖w x‖) y]
  constructor
  · change (∫ x : ℝ, w x * ∫ y : ℝ, b (x+y) ∂ν) = ∫ x : ℝ, (∫ y : ℝ, w (x-y) ∂ν) * b x
    simp_rw [← integral_const_mul, ← integral_mul_const]
    rw [integral_integral_swap hprod]
    simp_rw [hs]
    exact integral_integral_swap hp.swap
  · simpa only [integral_mul_const] using hp.integral_prod_left

lemma int_cut_mul {r : ℝ} (hr : 0 < r) {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ} (hc : ∀ x, ‖b x‖ ≤ C) :
    Integrable (fun x : ℝ => Real.exp (-r*x^2) * b x) := by
  apply ((integrable_exp_neg_mul_sq hr).mul_const C).mono (by fun_prop)
  filter_upwards with x
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hc _).trans (le_abs_self C)) (norm_nonneg _)

lemma super_gap_zero {b A : ℝ → ℝ} (hb : Measurable b) (hA : Measurable A) {C M : ℝ}
    (hM : 0 ≤ M) (hbC : ∀ x, b x ≤ C) (hA0 : ∀ x, 0 ≤ A x) (hAb : ∀ x, A x ≤ b x)
    (hL : ∀ r : ℝ, 0 < r → (1-r*M) * (∫ x : ℝ, Real.exp (-r*x^2)*b x) ≤ ∫ x : ℝ, Real.exp (-r*x^2)*A x) :
    ∀ᵐ x : ℝ, A x = b x := by
  let W (r x : ℝ) := Real.exp (-r*x^2)
  have hW r x : 0 < W r x := Real.exp_pos _
  have hb0 x := (hA0 x).trans (hAb x)
  have hbi {r : ℝ} (hr : 0 < r) : Integrable (fun x => W r x*b x) := int_cut_mul hr hb (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb0 x)] using hbC x)
  have hAi {r : ℝ} (hr : 0 < r) : Integrable (fun x => W r x*A x) := int_cut_mul hr hA (fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hA0 x)] using (hAb x).trans (hbC x))
  let G (r x : ℝ) := W r x*(b x-A x)
  have hGi {r : ℝ} (hr : 0 < r) : Integrable (G r) := by simpa only [G, mul_sub, Pi.sub_def] using (hbi hr).sub (hAi hr)
  have hG0 r x : 0 ≤ G r x := mul_nonneg (hW _ _).le (sub_nonneg.mpr (hAb x))
  have bound {R : ℝ} (hR : 1 ≤ R) : (∫ x, G 1 x) * R ≤ M*C*Real.sqrt Real.pi := by
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let r := 1 / R^2
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hmono : (∫ x, G 1 x) ≤ ∫ x, G r x := by
      apply integral_mono (hGi one_pos) (hGi hr)
      intro x
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hAb x))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr1) (sq_nonneg _))
    have hsub : (∫ x, G r x) = (∫ x, W r x*b x) - ∫ x, W r x*A x := by
      simp only [G, mul_sub, integral_sub (hbi hr) (hAi hr)]
    have hmass : (∫ x, W r x*b x) ≤ C*(Real.sqrt Real.pi*R) := by
      have h := integral_mono (hbi hr) ((integrable_exp_neg_mul_sq hr).mul_const C) (fun x => mul_le_mul_of_nonneg_left (hbC x) (hW r x).le)
      rw [integral_mul_const, integral_gaussian] at h
      have he : Real.pi / r = Real.pi * R^2 := by simp [r, div_eq_mul_inv]
      rw [he, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR0.le] at h
      linarith
    have hl : (1-r*M) * (∫ x, W r x*b x) ≤ ∫ x, W r x*A x := hL r hr
    have hmain : (∫ x, G 1 x) ≤ r*M*(C*(Real.sqrt Real.pi*R)) := by
      rw [hsub] at hmono
      calc _ ≤ (r*M)*(∫ x, W r x*b x) := by linarith
           _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hr.le hM)
    have he : r*M*(C*(Real.sqrt Real.pi*R)) = M*C*Real.sqrt Real.pi/R := by dsimp [r]; field_simp
    rwa [he, le_div_iff₀ hR0] at hmain
  have hz : (∫ x, G 1 x) = 0 := by
    apply le_antisymm _ (integral_nonneg (hG0 1))
    by_contra! hp
    let R := max 1 (M*C*Real.sqrt Real.pi/(∫ x, G 1 x) + 1)
    have hh := bound (R := R) (le_max_left _ _)
    have hlt : M*C*Real.sqrt Real.pi/(∫ x, G 1 x) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hp] at hlt
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hG0 1)) (hGi one_pos)).mp hz
  filter_upwards [hae] with x hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (hW 1 x).ne')).symm

lemma truncated_gap {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν) (h2 : Integrable (fun y : ℝ => y^2) ν) (hm : ∫ y : ℝ, y ∂ν = 0)
    (b : ℝ → ℝ) (C : ℝ) (hb : Continuous b) (h0 : ∀ x, 0 ≤ b x) (hC : ∀ x, b x ≤ C) (hs : ∀ x, ∫ y, b (x+y) ∂ν ≤ b x) : ∀ᵐ x : ℝ, ∫ y, b (x+y) ∂ν = b x := by
  have hnorm x : ‖b x‖ ≤ C := by simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using hC x
  have hM : StronglyMeasurable (fun p : ℝ × ℝ => b (p.1+p.2)) := (hb.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  apply super_gap_zero hb.measurable (hM.integral_prod_right' (ν := ν)).measurable (M := ∫ y : ℝ, y^2 ∂ν) (integral_nonneg (fun y => sq_nonneg y)) hC (fun x => integral_nonneg (fun y => h0 (x+y))) hs
  intro r hr
  obtain ⟨he,hi'⟩ := cutoff_swap (ν := ν) hr hb.measurable hnorm
  rw [he, ← integral_const_mul]
  apply integral_mono ((int_cut_mul hr hb.measurable hnorm).const_mul _) hi'
  intro x
  calc _ = Real.exp (-r*x^2) * (1-r*∫ y : ℝ, y^2 ∂ν) * b x := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (cutoff_avg_lower hi h2 hm hr x) (h0 x)

lemma constant_of_harmonic_aux {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : ∀ x, Integrable (fun y => g (x+y)) ν) (hh : ∀ x, ∫ y, g (x+y) ∂ν = g x)
    (h1 : Integrable id ν) (h2 : Integrable (fun y : ℝ => y^2) ν) (hm : ∫ y : ℝ, y ∂ν = 0) : ∀ u v, g u = g v := by
  suffices h : ∀ u v, ¬g u < g v by exact fun u v => le_antisymm (not_lt.mp (h v u)) (not_lt.mp (h u v))
  intro u v huv
  let c := (g u + g v)/2
  have huc : g u < c := by dsimp [c]; linarith
  have hvc : c < g v := by dsimp [c]; linarith
  let b x := min (g x) c
  have hb : Continuous b := hg.min continuous_const
  have hbn x : 0 ≤ b x := le_min (hg0 x) ((hg0 u).trans huc.le)
  have hbi x : Integrable (fun y => b (x+y)) ν := Integrable.of_bound (by fun_prop) c (ae_of_all _ (fun y => by simp only [Real.norm_eq_abs, abs_of_nonneg (hbn _)]; exact min_le_right _ _))
  have hsup x : ∫ y, b (x+y) ∂ν ≤ b x := by
    apply le_min
    · rw [← hh]; exact integral_mono (hbi _) (hgi _) (fun _ => min_le_left _ _)
    · simpa using integral_mono (hbi x) (integrable_const (μ := ν) c) (fun _ => min_le_right _ _)
  obtain ⟨x, hx⟩ := (truncated_gap h1 h2 hm b c hb hbn (fun _ => min_le_right _ _) hsup).exists
  have aux (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f ν) (h : ∀ y, b (x+y) ≤ f y) (he : ∫ y, f y ∂ν = b x) : ∀ y, b (x+y) = f y := by
    have hi' : Integrable (fun y => f y-b (x+y)) ν := hi.sub (hbi x)
    have hz : (∫ y, f y-b (x+y) ∂ν) = 0 := by rw [integral_sub hi (hbi x), he, hx, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun y => sub_nonneg.mpr (h y))) hi').mp hz
    have heq : (fun y => b (x+y)) =ᵐ[ν] f := by filter_upwards [hae] with y hy; exact (sub_eq_zero.mp hy).symm
    exact congrFun (((show Continuous (fun y => b (x+y)) by fun_prop).ae_eq_iff_eq ν hf).mp heq)
  by_cases hc : g x ≤ c
  · have H := aux _ (show Continuous (fun y => g (x+y)) by fun_prop) (hgi x) (fun _ => min_le_left _ _) (by rw [hh]; exact (min_eq_left hc).symm) (v-x)
    simp only [add_sub_cancel, b, min_eq_right hvc.le] at H
    linarith
  · have H := aux (fun _ => c) continuous_const (integrable_const c) (fun _ => min_le_right _ _) (by simp [b, min_eq_right (le_of_not_ge hc)]) (u-x)
    simp only [add_sub_cancel, b, min_eq_left huc.le] at H
    linarith

lemma moving_end_derivative (F : ℝ → ℝ → ℝ) (hF : Continuous F.uncurry) (s d : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y in d*s..d*u, F u y) (d*F s (d*s)) s := by
  let A (u : ℝ) := ∫ z : ℝ in 0..1, F u ((d*u-d*s)*z + d*s)
  have hA : Continuous A := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hF.comp (show Continuous (fun p : ℝ × ℝ => (p.1,(d*p.1-d*s)*p.2+d*s)) by fun_prop)
  have he (u : ℝ) : (u-s)*(d*A u) = ∫ y in d*s..d*u, F u y := by
    rw [show (u-s)*(d*A u) = (d*u-d*s) • A u by rw [smul_eq_mul]; ring]
    simp [A]
  have hAt : A s = F s (d*s) := by simp [A]
  rw [← hAt]
  simp_rw [← he]
  rw [hasDerivAt_iff_tendsto_slope]
  apply Filter.Tendsto.congr' _ ((continuous_const.mul hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [slope_def_field, sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hu)]

lemma tilted_deriv {m : Measure ℝ} (hi : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s*y)) m) (s : ℝ) :
    HasDerivAt (fun u => ∫ y : ℝ, Real.exp (u*y) ∂m) (∫ y : ℝ, y*Real.exp (s*y) ∂m) s := by
  have h : integrableExpSet id m = Set.univ := Set.eq_univ_of_forall hi
  apply hasDerivAt_mgf (X := id)
  simp [h]

lemma median_derivative_aux {p : ℝ → ℝ} (hp : Continuous p) {m : Measure ℝ} {d : ℝ}
    (hi : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s*y)) m)
    (hpint : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s*y)*p y))
    (hdens : ∀ s t : ℝ, (∫ y in Set.Iic t, Real.exp (s*y) ∂m) = ∫ y in Set.Iic t, Real.exp (s*y)*p y)
    (hmedian : ∀ s : ℝ, (∫ y : ℝ, Real.exp (s*y) ∂m) = 2 * ∫ y in Set.Iic (d*s), Real.exp (s*y) ∂m)
    (s : ℝ) : (∫ y : ℝ, y*Real.exp (s*y) ∂m) = 2*((∫ y in Set.Iic (d*s), y*Real.exp (s*y) ∂m) + d*(Real.exp (s*(d*s))*p (d*s))) := by
  have he (u : ℝ) : (∫ y, Real.exp (u*y) ∂m) = 2*((∫ y in Set.Iic (d*s), Real.exp (u*y) ∂m) + ∫ y in d*s..d*u, Real.exp (u*y)*p y) := by
    rw [hmedian, hdens, hdens, ← intervalIntegral.integral_Iic_sub_Iic (hpint u).integrableOn (hpint u).integrableOn]
    ring
  have h₁ := tilted_deriv (m := m.restrict (Set.Iic (d*s))) (fun u => (hi u).restrict) s
  have h₂ := moving_end_derivative (fun u y : ℝ => Real.exp (u*y)*p y) (by fun_prop) s d
  apply (tilted_deriv hi s).unique
  simp_rw [he]
  exact (h₁.add h₂).const_mul 2

lemma density_moment_step {d : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (hn : ∀ y, 0 ≤ p y)
    (hpint : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s*y)*p y))
    (hmed : ∀ s : ℝ, (∫ y, Real.exp (s*y)*p y) = 2 * ∫ y in Set.Iic (d*s), Real.exp (s*y)*p y)
    (s : ℝ) : (∫ y : ℝ, |y-d*s| * Real.exp (s*y)*p y) = 2*d*Real.exp (s*(d*s))*p (d*s) := by
  let m := volume.withDensity (fun y => ENNReal.ofReal (p y))
  have ht (f : ℝ → ℝ) : (∫ y, f y ∂m) = ∫ y, f y*p y := by
    dsimp only [m]; rw [integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]; simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]
  have hset (s t : ℝ) : (∫ y in Set.Iic t, Real.exp (s*y) ∂m) = ∫ y in Set.Iic t, Real.exp (s*y)*p y := by
    dsimp only [m]; rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hp.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _ measurableSet_Iic]; simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]
  have hi (s : ℝ) : Integrable (fun y : ℝ => Real.exp (s*y)) m := by
    change Integrable _ (volume.withDensity (fun x => ((p x).toNNReal : ENNReal)))
    rw [integrable_withDensity_iff_integrable_smul hp.measurable.real_toNNReal]
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (hn _), smul_eq_mul, mul_comm] using hpint s
  have hm s : (∫ y : ℝ, Real.exp (s*y) ∂m) = 2*∫ y in Set.Iic (d*s), Real.exp (s*y) ∂m := by rw [ht,hset]; exact hmed s
  have hd := median_derivative_aux hp hi hpint hset hm s
  have hes : integrableExpSet id m = Set.univ := Set.eq_univ_of_forall hi
  have hYi : Integrable (fun y : ℝ => y*Real.exp (s*y)) m := by simpa only [pow_one,id_eq] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id) (μ := m) (v := s) (by simp [hes]) 1
  let z := d*s
  let F (y : ℝ) := (y-z)*Real.exp (s*y)
  have hf : Integrable F m := by simpa only [F, sub_mul, Pi.sub_def] using hYi.sub ((hi s).const_mul z)
  have h1 : (∫ y, F y ∂m) = (∫ y, y*Real.exp (s*y) ∂m) - z*(∫ y, Real.exp (s*y) ∂m) := by simp only [F, sub_mul, integral_sub hYi ((hi s).const_mul z), integral_const_mul]
  have h2 : (∫ y in Set.Iic z, F y ∂m) = (∫ y in Set.Iic z, y*Real.exp (s*y) ∂m) - z*(∫ y in Set.Iic z, Real.exp (s*y) ∂m) := by simp only [F, sub_mul, integral_sub hYi.restrict (((hi s).const_mul z).restrict), integral_const_mul]
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := z) hf.integrableOn hf.integrableOn
  have h4 := intervalIntegral.integral_Iic_add_Ioi (b := z) hf.abs.integrableOn hf.abs.integrableOn
  have hL : (∫ y in Set.Iic z, |F y| ∂m) = -(∫ y in Set.Iic z, F y ∂m) := by
    rw [← integral_neg]; apply setIntegral_congr_fun measurableSet_Iic; intro y hy
    exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (Real.exp_pos _).le)
  have hR : (∫ y in Set.Ioi z, |F y| ∂m) = ∫ y in Set.Ioi z, F y ∂m := by
    apply setIntegral_congr_fun measurableSet_Ioi; intro y hy
    exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hy)) (Real.exp_pos _).le)
  rw [hL,hR] at h4
  simp only [F,z,abs_mul,abs_of_pos (Real.exp_pos _)] at h4
  dsimp only [F,z] at h1 h2 h3
  rw [hm,hd] at h1
  rw [← ht (fun y => |y-d*s| * Real.exp (s*y))]
  linarith

lemma rayleigh_aux {k : ℝ} (hk : 0 < k) : let K := fun x : ℝ => k*(|x| * Real.exp (-k*x^2)); let ν := volume.withDensity (fun x => ENNReal.ofReal (K x)); IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ Integrable id ν ∧ Integrable (fun x : ℝ => x^2) ν ∧ ∫ x : ℝ, x ∂ν = 0 := by
  intro K ν
  have hc : Continuous K := by dsimp [K]; fun_prop
  have hn x : 0 ≤ K x := by dsimp [K]; positivity
  have hi (n : ℕ) : Integrable (fun x : ℝ => x^n * K x) := by
    have hj := integrable_rpow_mul_exp_neg_mul_sq hk (s := (n+1 : ℕ)) (by exact_mod_cast (by omega : (-1 : ℤ) < ↑(n+1)))
    simp only [Real.rpow_natCast] at hj
    apply (hj.abs.const_mul k).mono' (by fun_prop)
    filter_upwards with x
    simp [K, pow_succ, abs_mul, abs_of_nonneg hk.le, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm]
  have hi0 : Integrable K := by simpa using hi 0
  have hI : (∫ x in Set.Ioi 0, K x) = 1/2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hk
    norm_num [Real.rpow_neg_one] at h
    calc _ = ∫ x in Set.Ioi 0, k*(x*Real.exp (-k*x^2)) := setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => by simp [K,abs_of_pos hx])
         _ = _ := by rw [integral_const_mul]; simp only [neg_mul, h]; field_simp
  have hK : ∫ x, K x = 1 := by
    have he := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi0.integrableOn hi0.integrableOn
    have hneg : (∫ x in Set.Iic 0, K x) = ∫ x in Set.Ioi 0, K x := by simpa [K] using (integral_comp_neg_Ioi (f := K) 0).symm
    linarith
  have hiμ : ∀ (f : ℝ → ℝ), Integrable f ν ↔ Integrable (fun x => f x * K x) := by
    intro f
    change Integrable f (volume.withDensity (fun x => ((K x).toNNReal : ENNReal))) ↔ _
    rw [integrable_withDensity_iff_integrable_smul hc.measurable.real_toNNReal]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hn _), smul_eq_mul, mul_comm]
  refine ⟨⟨?_⟩, ?_, (hiμ _).2 (by simpa using hi 1), (hiμ _).2 (hi 2), ?_⟩
  · change volume.withDensity _ Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi0 (ae_of_all _ hn), hK, ENNReal.ofReal_one]
  · have hab : volume ≪ ν := by
      apply withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable
      have hh : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hh] with x hx
      exact (ENNReal.ofReal_pos.mpr (mul_pos hk (mul_pos (abs_pos.mpr hx) (Real.exp_pos _)))).ne'
    exact ⟨fun U hU hnU => fun hzero => (hU.measure_ne_zero volume hnU) (hab hzero)⟩
  · change ∫ x : ℝ, x ∂volume.withDensity _ = 0
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    have hh := integral_neg_eq_self (fun x : ℝ => K x * x) volume
    simp only [K,abs_neg,neg_sq,mul_neg,integral_neg] at hh ⊢
    linarith

lemma harmonic_from_abs {d : ℝ} (hd : 0 < d) {p : ℝ → ℝ}
    (hmom : ∀ s, (∫ y : ℝ, |y-d*s| * Real.exp (s*y)*p y) = 2*d*Real.exp (s*(d*s))*p (d*s))
    (hpos : ∀ y, 0 < p y) : let k := 1/(2*d); let g x := Real.exp (k*x^2)*p x; let K y := k*(|y| * Real.exp (-k*y^2)); let ν := volume.withDensity (fun x => ENNReal.ofReal (K x));
    (∀ x, ∫ y, g (x+y) ∂ν = g x) ∧ ∀ x, Integrable (fun y => g (x+y)) ν := by
  intro k g K ν
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hKn y : 0 ≤ K y := by dsimp [K]; positivity
  have hh (x : ℝ) : ∫ y, g (x+y) ∂ν = g x := by
    let s := x/d
    have hs : d*s = x := by dsimp [s]; field_simp
    have hm := hmom s
    rw [hs] at hm
    have hrew y : K y * g (x+y) = k*Real.exp (-k*x^2) * (|(x+y)-x| * Real.exp (s*(x+y))*p (x+y)) := by
      dsimp only [K,g]; rw [add_sub_cancel_left]
      have he : Real.exp (-k*y^2)*Real.exp (k*(x+y)^2) = Real.exp (-k*x^2)*Real.exp (s*(x+y)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [k,s]; field_simp; ring
      linear_combination k * |y| * p (x+y) * he
    change ∫ y, g (x+y) ∂volume.withDensity _ = _
    rw [integral_withDensity_eq_integral_toReal_smul hK.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hKn _),smul_eq_mul,hrew,integral_const_mul]
    rw [integral_add_left_eq_self (fun y : ℝ => |y-x| * Real.exp (s*y)*p y) x,hm]
    have he : Real.exp (-k*x^2)*Real.exp (s*x) = Real.exp (k*x^2) := by rw [← Real.exp_add]; congr 1; dsimp [k,s]; field_simp; ring
    dsimp only [g]; rw [← he]; dsimp [k]; field_simp
  refine ⟨hh,fun x => ?_⟩
  by_contra h
  have := hh x
  rw [integral_undef h] at this
  exact (mul_pos (Real.exp_pos _) (hpos x)).ne this

lemma shape_laplace {d : ℝ} (hd : 0 < d) {p : ℝ → ℝ} (shape : ∀ x : ℝ, Real.exp (1/(2*d)*x^2)*p x = p 0) :
    ∀ s : ℝ, (∫ y : ℝ, Real.exp (s*y)*p y) = Real.exp (d*s^2/2)*(∫ y, p y) := by
  intro s
  have hp y : p y = p 0*Real.exp (-(1/(2*d)*y^2)) := by rw [← shape y,Real.exp_neg]; field_simp
  have he y : Real.exp (s*y)*p y = Real.exp (d*s^2/2)*p (y-d*s) := by
    rw [hp y, hp (y-d*s),mul_left_comm,mul_left_comm (Real.exp _),← Real.exp_add,← Real.exp_add]; congr 2; field_simp; ring
  simp_rw [he,integral_const_mul,integral_sub_right_eq_self]

lemma median_laplace {d : ℝ} (hd : 0 < d) {p : ℝ → ℝ} (hp : Continuous p) (hpos : ∀ y, 0 < p y)
    (hpint : ∀ s : ℝ, Integrable (fun y : ℝ => Real.exp (s*y)*p y))
    (hmed : ∀ s : ℝ, (∫ y, Real.exp (s*y)*p y) = 2 * ∫ y in Set.Iic (d*s), Real.exp (s*y)*p y) :
    ∀ s : ℝ, (∫ y : ℝ, Real.exp (s*y)*p y) = Real.exp (d*s^2/2)*(∫ y, p y) := by
  let k := 1/(2*d)
  let g x := Real.exp (k*x^2)*p x
  let ν := volume.withDensity (fun x : ℝ => ENNReal.ofReal (k*(|x| * Real.exp (-k*x^2))))
  obtain ⟨ht,ho,h1,h2,h0⟩ := rayleigh_aux (k := k) (by dsimp [k]; positivity)
  have : IsProbabilityMeasure ν := ht
  have : ν.IsOpenPosMeasure := ho
  obtain ⟨hh,hi⟩ := harmonic_from_abs hd (density_moment_step hp (fun x => (hpos x).le) hpint hmed) hpos
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hn x : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le (hpos x).le
  apply shape_laplace hd
  intro x
  simpa only [g,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,Real.exp_zero,one_mul] using constant_of_harmonic_aux (ν := ν) hc hn hi hh h1 h2 h0 x 0

lemma smooth_sq (m s y : ℝ) : Real.exp (s*y)*gaussianPDFReal m 1 y = Real.exp (s*m+s^2/2)*gaussianPDFReal (m+s) 1 y := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2
  ring

lemma smooth_Iic (m y : ℝ) : (∫ u in Set.Iic y, gaussianPDFReal m 1 u) = Phi (y-m) := by
  have hr (m y : ℝ) : (∫ u in Set.Iic y, gaussianPDFReal m 1 u) = (gaussianReal m 1).real (Set.Iic y) := by
    rw [Measure.real,gaussianReal_apply_eq_integral m one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rw [Phi, cdf_eq_real, hr]
  have hs : (gaussianReal 0 1).map (·+m) = gaussianReal m 1 := by simpa using gaussianReal_map_add_const (μ := 0) (v := 1) m
  rw [← hs, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1; ext x; change x + m ≤ y ↔ x ≤ y-m; exact le_sub_iff_add_le.symm

lemma smooth_bound (m y : ℝ) : ‖gaussianPDFReal m 1 y‖ ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2*Real.pi))⁻¹)]
  apply mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

lemma smooth_cont (a : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (fun y => ∫ x, gaussianPDFReal (-a*x) 1 y ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => (Real.sqrt (2*Real.pi))⁻¹) (fun _ => by simp only [gaussianPDFReal]; fun_prop) (fun y => ae_of_all _ (fun x => smooth_bound _ _)) (integrable_const _) ?_
  filter_upwards with x
  simp only [gaussianPDFReal]; fun_prop

lemma smooth_positive (a y : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] : 0 < ∫ x, gaussianPDFReal (-a*x) 1 y ∂μ := by
  have hi : Integrable (fun x => gaussianPDFReal (-a*x) 1 y) μ := Integrable.of_bound (by simp only [gaussianPDFReal]; fun_prop) _ (ae_of_all _ (fun x => smooth_bound _ _))
  apply (integral_pos_iff_support_of_nonneg (fun x => gaussianPDFReal_nonneg _ _ _) hi).mpr
  have hs : Function.support (fun x : ℝ => gaussianPDFReal (-a*x) 1 y) = Set.univ := Set.eq_univ_of_forall (fun x => (gaussianPDFReal_pos _ _ _ one_ne_zero).ne')
  rw [hs]; simp

lemma smooth_mass (a s : ℝ) {μ η : Measure ℝ} [IsProbabilityMeasure μ] [SFinite η] (hη : η ≤ volume)
    (hi : Integrable (fun x : ℝ => Real.exp ((-a*s)*x)) μ) :
    let p y := ∫ x, gaussianPDFReal (-a*x) 1 y ∂μ
    Integrable (fun y => Real.exp (s*y)*p y) η ∧ (∫ y, Real.exp (s*y)*p y ∂η) = Real.exp (s^2/2) * ∫ x, Real.exp ((-a*s)*x)*(∫ y, gaussianPDFReal ((-a*x)+s) 1 y ∂η) ∂μ := by
  intro p
  let F := fun q : ℝ × ℝ => Real.exp (s*q.2)*gaussianPDFReal (-a*q.1) 1 q.2
  have hF : Integrable F (μ.prod η) := by
    apply (integrable_prod_iff (by dsimp [F]; fun_prop)).mpr
    constructor
    · filter_upwards with x
      simpa only [F,smooth_sq] using ((integrable_gaussianPDFReal ((-a*x)+s) 1).mono_measure hη).const_mul (Real.exp (s*(-a*x)+s^2/2))
    · have hm : StronglyMeasurable (fun q : ℝ × ℝ => ‖F q‖) := by dsimp [F]; fun_prop
      apply (hi.const_mul (Real.exp (s^2/2))).mono' hm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp only [F, smooth_sq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), integral_const_mul]
      have hle := integral_mono_measure (f := gaussianPDFReal ((-a*x)+s) 1) hη (ae_of_all _ (gaussianPDFReal_nonneg _ _)) (integrable_gaussianPDFReal _ _)
      rw [integral_gaussianPDFReal_eq_one _ one_ne_zero] at hle
      rw [show s*(-a*x)+s^2/2 = s^2/2+(-a*s)*x by ring, Real.exp_add]
      exact mul_le_of_le_one_right (by positivity) hle
  have h := integral_integral_swap (f := fun x y : ℝ => Real.exp (s*y)*gaussianPDFReal (-a*x) 1 y) hF
  have hh x : Real.exp (s*(-a*x)+s^2/2) = Real.exp (s^2/2)*Real.exp ((-a*s)*x) := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · simpa only [F,p,integral_const_mul] using hF.integral_prod_right
  · calc _ = ∫ x, ∫ y, Real.exp (s*y)*gaussianPDFReal (-a*x) 1 y ∂η ∂μ := by simpa only [p,integral_const_mul] using h.symm
         _ = _ := by simp only [smooth_sq,integral_const_mul,hh,mul_assoc]

lemma recover_gaussian {a : ℝ} (ha : 0 < a) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t*x)) μ) {p : ℝ → ℝ}
    (hm : ∀ s, (∫ y : ℝ, Real.exp (s*y)*p y) = Real.exp (s^2/2)*mgf id μ (-a*s))
    (hs : ∀ s : ℝ, (∫ y : ℝ, Real.exp (s*y)*p y) = Real.exp ((1+a)*s^2/2)*(∫ y, p y)) :
    μ = gaussianReal 0 (1/a).toNNReal := by
  have h0 : (∫ y, p y) = 1 := by simpa using hm 0
  have h (s : ℝ) : mgf id μ (-a*s) = Real.exp (a*s^2/2) := by
    have h' := (hm s).symm.trans (hs s)
    rw [h0,mul_one,show (1+a)*s^2/2 = s^2/2+a*s^2/2 by ring,Real.exp_add] at h'
    exact mul_left_cancel₀ (Real.exp_pos _).ne' h'
  have he : mgf id μ = mgf id (gaussianReal 0 (1/a).toNNReal) := by
    funext t
    rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (by positivity : 0 ≤ 1/a)]
    have hh := h (t/(-a))
    rw [show -a*(t/(-a)) = t by field_simp] at hh
    rw [hh]; congr 1; field_simp; ring
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  apply eqOn_complexMGF_of_mgf he
  have hh : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall hi
  simp [hh]

theorem OMA.solution : type_of% @OMA.S_mo_416500.main := by
  intro a ha μ hμ hi he
  let p y := ∫ x, gaussianPDFReal (-a*x) 1 y ∂μ
  let d := 1+a
  have hd : 0 < d := by dsimp [d]; positivity
  have hm (s : ℝ) : (∫ y, Real.exp (s*y)*p y) = Real.exp (s^2/2)*mgf id μ (-a*s) := by simpa only [p,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one,mgf,id_eq] using (smooth_mass a s (η := volume) le_rfl (hi _)).2
  have hmed (s : ℝ) : (∫ y, Real.exp (s*y)*p y) = 2*∫ y in Set.Iic (d*s), Real.exp (s*y)*p y := by
    have h := (smooth_mass a s (η := volume.restrict (Set.Iic (d*s))) Measure.restrict_le_self (hi _)).2
    have harg (x : ℝ) : d*s-(-a*x+s) = a*x-(-a*s) := by dsimp [d]; ring
    simp only [smooth_Iic, harg] at h
    rw [hm, show mgf id μ (-a*s) = _ from he (-a*s), h]; ring
  exact ⟨0, (1/a).toNNReal, recover_gaussian ha hi hm (median_laplace hd (smooth_cont a μ) (fun y => smooth_positive a y (μ := μ)) (fun s => (smooth_mass a s (η := volume) le_rfl (hi _)).1) hmed)⟩
