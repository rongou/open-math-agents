import OMAStatements.S_mo_496286

open Real Filter MeasureTheory Set OMA.S_mo_496286
open scoped Topology

namespace OMA.X_mo_496286

noncomputable def a : ℝ := 9/4
noncomputable def u (x : ℝ) := a/(a+x)
noncomputable def g (x : ℝ) := exp (-x^2)
noncomputable def b (x : ℝ) := g x * u x * horner (u x) / (a*1000000)
noncomputable def q (x : ℝ) := √π/2 - ∫ t in (0:ℝ)..x, g t

noncomputable def dp (t : ℝ) :=
  496760 + 2*490397*t + 3*167155*t^2 + 4*609159*t^3 - 5*269502*t^4

noncomputable def err (t : ℝ) :=
  (2*(1-t)*horner t + t^2/a^2*(horner t+t*dp t))/1000000 - 1

lemma param {l t h : ℝ} (hl : l ≤ t) (hh : t < h) :
    ∃ v : ℝ, 0 ≤ v ∧ t = (l+h*v)/(1+v) := by
  refine ⟨(t-l)/(h-t),div_nonneg (by linarith) (by linarith),?_⟩
  have hpos : 0 < 1+(t-l)/(h-t) := by
    linarith [div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh.le)]
  apply (eq_div_iff hpos.ne').mpr
  field_simp [sub_ne_zero.mpr hh.ne']
  ring

set_option maxHeartbeats 3000000 in
lemma certified (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |err t| ≤ 1/5000 := by
  suffices 0 ≤ 1/5000+err t ∧ 0 ≤ 1/5000-err t by
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  rcases lt_or_ge t (1/4) with h₁|h₁
  · obtain ⟨v,hv,rfl⟩ := param ht h₁
    constructor <;> unfold err dp horner a <;> field_simp <;> ring_nf <;> positivity
  rcases lt_or_ge t (1/2) with h₂|h₂
  · obtain ⟨v,hv,rfl⟩ := param h₁ h₂
    constructor <;> unfold err dp horner a <;> field_simp <;> ring_nf <;> positivity
  rcases lt_or_ge t (3/4) with h₃|h₃
  · obtain ⟨v,hv,rfl⟩ := param h₂ h₃
    constructor <;> unfold err dp horner a <;> field_simp <;> ring_nf <;> positivity
  rcases lt_or_eq_of_le ht' with h₄|rfl
  · obtain ⟨v,hv,rfl⟩ := param h₃ h₄
    constructor <;> unfold err dp horner a <;> field_simp <;> ring_nf <;> positivity
  · norm_num [err,horner,dp,a]

lemma horner_deriv (t : ℝ) : HasDerivAt horner (dp t) t := by
  have h := hasDerivAt_id t
  have h₁ := ((h.const_mul 269502).const_sub 609159)
  have h₂ := (h.mul h₁).const_add 167155
  have h₃ := (h.mul h₂).const_add 490397
  have h₄ := (h.mul h₃).const_add 496760
  apply ((h.mul h₄).const_add 500045).congr_deriv
  dsimp [dp]
  ring

lemma b_deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt b (-g x*(1+err (u x))) x := by
  have ha : 0 < a := by norm_num [a]
  have hax : 0 < a+x := by linarith
  have hu : HasDerivAt u (-(u x)^2/a) x := by
    apply ((hasDerivAt_const x a).div ((hasDerivAt_id x).const_add a) hax.ne').congr_deriv
    dsimp [u]
    field_simp [ha.ne',hax.ne'] <;> ring
  have hg : HasDerivAt g (g x*(-2*x)) x := by
    apply (((hasDerivAt_id x).pow 2).neg.exp).congr_deriv
    simp [g]
  have huval : x*u x = a*(1-u x) := by dsimp [u]; field_simp [hax.ne']; ring
  have hd := ((hg.mul hu).mul ((horner_deriv (u x)).comp x hu)).div_const (a*1000000)
  apply hd.congr_deriv
  dsimp only [Function.comp_apply,Pi.mul_apply]
  unfold err
  field_simp [ha.ne']
  linear_combination -2 * g x * horner (u x) * a * huval

lemma q_deriv (x : ℝ) : HasDerivAt q (-g x) x := by
  have hg : Continuous g := by unfold g; fun_prop
  unfold q
  simpa only [zero_sub] using
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_sub (√π/2)

lemma at_infty : Tendsto b atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hg : Tendsto g atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  have hp : Continuous horner := by unfold horner; fun_prop
  constructor
  · unfold b
    simpa only [Function.comp_apply,zero_mul,zero_div] using (((hg.mul hu).mul (hp.continuousAt.tendsto.comp hu)).div_const (a*1000000))
  · have hi : Integrable g := by unfold g; simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
    have hmass : (∫ t in Ioi 0, g t) = √π/2 := by simpa [g] using integral_gaussian_Ioi (1:ℝ)
    have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id
    rw [hmass] at h
    unfold q
    simpa only [id_eq,sub_self] using (tendsto_const_nhds (x := √π/2)).sub h

lemma bound_at (f d : ℝ → ℝ) (hf : ∀ x ∈ Ici (0:ℝ), HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Ici (0:ℝ), d x ≤ 0) (ht : Tendsto f atTop (𝓝 0)) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hanti : AntitoneOn f (Ici (0:ℝ)) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hd x (interior_subset hx))
  exact le_of_tendsto ht ((eventually_ge_atTop x).mono (fun y hy => hanti hx (hx.trans hy) hy))

lemma b_bounds (x : ℝ) (hx : 0 ≤ x) : (1-1/5000)*q x ≤ b x ∧ b x ≤ (1+1/5000)*q x := by
  have he (t : ℝ) (ht : 0 ≤ t) : |err (u t)| ≤ 1/5000 := by
    have ha : 0 < a := by norm_num [a]
    have hpos : 0 < a+t := by linarith
    exact certified _ (div_nonneg ha.le hpos.le) ((div_le_one hpos).mpr (by linarith))
  obtain ⟨hb,hq⟩ := at_infty
  have hg (t : ℝ) : 0 ≤ g t := (exp_pos _).le
  constructor
  · apply sub_nonneg.mp
    apply bound_at (fun t => b t-(1-1/5000)*q t)
      (fun t => -g t*(1+err (u t)) - (1-1/5000)*(-g t)) _ _ _ x hx
    · exact fun t ht => (b_deriv t ht).sub ((q_deriv t).const_mul _)
    · intro t ht
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (he t ht)).1 (hg t)]
    · simpa only [mul_zero,sub_zero] using hb.sub (hq.const_mul (1-1/5000:ℝ))
  · apply sub_nonneg.mp
    apply bound_at (fun t => (1+1/5000)*q t-b t)
      (fun t => (1+1/5000)*(-g t) - -g t*(1+err (u t))) _ _ _ x hx
    · exact fun t ht => ((q_deriv t).const_mul _).sub (b_deriv t ht)
    · intro t ht
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (he t ht)).2 (hg t)]
    · simpa only [mul_zero,sub_zero] using (hq.const_mul (1+1/5000:ℝ)).sub hb

end OMA.X_mo_496286

open OMA.X_mo_496286

theorem OMA.solution : type_of% @OMA.S_mo_496286.main := by
  intro x hx
  have hn : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have htail : tail x = (2/√π)*q x := by unfold tail q g; field_simp [hn.ne']
  have hfast : fastTail x = (2/√π)*b x := by unfold fastTail b g u a; ring
  rw [htail,hfast]
  obtain ⟨hl,hu⟩ := b_bounds x hx
  have hL := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/√π by positivity)
  have hU := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/√π by positivity)
  apply abs_le.mpr
  constructor <;> nlinarith
