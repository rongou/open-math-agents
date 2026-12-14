import OMAStatements.S_mo_313433

/-!
Take a smooth pulse supported in [-3,-2]. Reflect the free Gaussian kernel with weight
exp(s/D) to cancel it at the moving wall x=t. A Gaussian change of variables proves the
initial trace. The temperature at a fixed observation point −1≤x<t is positive and
continuous in D, and vanishes as D approaches both zero and infinity. Two applications
of the intermediate value argument, with reciprocation for the reversed scales, give
arbitrary prescribed positive ratios.
-/
section
noncomputable section
open Real

namespace OMA.S_mo_313433

/-- The one-dimensional heat kernel, with its constant normalization omitted. -/
def kernel (r z : ℝ) := exp (-(z^2)/(4*r)) / sqrt r

def kernelX (r z : ℝ) := (-(z/(2*r)))*kernel r z

def kernelXX (r z : ℝ) := (z^2/(4*r^2)-1/(2*r))*kernel r z

theorem kernel_dx {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (kernel r) (kernelX r z) z := by
  have he := ((((hasDerivAt_id z).pow 2).neg.div_const (4*r)).exp).div_const (sqrt r)
  convert he using 1 <;> try rfl
  simp [kernelX,kernel]
  field_simp [hr.ne',(sqrt_pos.2 hr).ne'] <;> ring

theorem kernel_dxx {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (kernelX r) (kernelXX r z) z := by
  have he := (((hasDerivAt_id z).div_const (2*r)).neg).mul (kernel_dx hr z)
  convert he using 1 <;> try rfl
  simp [kernelXX,kernelX]
  field_simp [hr.ne']
  <;> ring

theorem kernel_dr {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun v ↦ kernel v z) (kernelXX r z) r := by
  have he := (((hasDerivAt_const r (-(z^2))).div ((hasDerivAt_id r).const_mul 4)
    (by simpa using hr.ne' : (4:ℝ)*id r ≠ 0)).exp).div (Real.hasDerivAt_sqrt hr.ne')
      (sqrt_pos.2 hr).ne'
  convert he using 1 <;> try rfl
  simp [kernel,kernelXX]
  field_simp [hr.ne',(sqrt_pos.2 hr).ne']
  ring_nf
  simp [Real.sq_sqrt hr.le, pow_succ] <;> ring

/-- Image coefficient for an absorbing edge moving at unit speed. -/
theorem kernel_wall {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (s : ℝ) :
    kernel (D*t) (t-s) = exp (s/D)*kernel (D*t) (t+s) := by
  unfold kernel
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem kernel_image_positive {D t x s : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hx : x < t) (hs : s < 0) :
    0 < kernel (D*t) (x-s) - exp (s/D)*kernel (D*t) (x+s) := by
  unfold kernel
  rw [← mul_div_assoc, ← Real.exp_add, sub_pos, div_lt_div_iff_of_pos_right
    (sqrt_pos.2 (mul_pos hD ht)), Real.exp_lt_exp]
  have hp := mul_pos_of_neg_of_neg hs (sub_neg.mpr hx)
  apply (mul_lt_mul_iff_of_pos_right (by positivity : 0 < 4*(D*t))).mp
  field_simp [hD.ne',ht.ne']
  nlinarith

end OMA.S_mo_313433
end

section
noncomputable section
open Filter Set Topology Real Function MeasureTheory

namespace OMA.S_mo_313433

def pulse : ContDiffBump (-(5/2) : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def initial (x : ℝ) := pulse x * exp (-x^2)

theorem initial_smooth : ContDiff ℝ 2 initial := by
  exact pulse.contDiff.mul ((contDiff_id.pow 2).neg.exp)

theorem initial_cont : Continuous initial := initial_smooth.continuous

theorem initial_compact : HasCompactSupport initial := pulse.hasCompactSupport.mul_right

theorem initial_bounds (x : ℝ) : 0 ≤ initial x ∧ initial x ≤ exp (-x^2) :=
  ⟨mul_nonneg pulse.nonneg (exp_pos _).le, mul_le_of_le_one_left (exp_pos _).le pulse.le_one⟩

theorem initial_support {x : ℝ} (hx : initial x ≠ 0) : -3 < x ∧ x < -2 := by
  have hp : pulse x ≠ 0 := fun hz ↦ hx (by simp [initial,hz])
  have h := pulse.support_eq ▸ (show x ∈ support pulse from hp)
  change dist x (-(5/2) : ℝ) < 1/2 at h
  rw [Real.dist_eq, abs_lt] at h
  constructor <;> linarith [h.1,h.2]

theorem initial_center : 0 < initial (-(5/2) : ℝ) := by
  apply mul_pos _ (exp_pos _)
  exact pulse.pos_of_mem_ball (Metric.mem_ball_self pulse.rOut_pos)

def extended (D x : ℝ) := initial x - exp (-x/D)*initial (-x)

theorem extended_cont (D : ℝ) : Continuous (extended D) := by
  unfold extended
  exact initial_cont.sub ((((continuous_id.neg.div_const D).rexp).mul (initial_cont.comp continuous_neg)))

theorem extended_compact (D : ℝ) : HasCompactSupport (extended D) := by
  apply initial_compact.sub
  exact (initial_compact.comp_homeomorph (Homeomorph.neg ℝ)).mul_left

theorem extended_left (D : ℝ) {x : ℝ} (hx : x ≤ 0) : extended D x = initial x := by
  have hz : initial (-x) = 0 := by
    by_contra hn
    linarith [(initial_support hn).2]
  simp [extended,hz]

def conv (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (r x : ℝ) := ∫ s, k r (x-s)*f s

def normHeat : ℝ := (2*sqrt π)⁻¹

theorem normHeat_pos : 0 < normHeat := by unfold normHeat; positivity

def temp (D t x : ℝ) := if t = 0 then initial x else normHeat * conv kernel (extended D) (D*t) x

end OMA.S_mo_313433
end

section
noncomputable section
open MeasureTheory Set Filter Topology Function

namespace OMA.S_mo_313433

/-- Differentiate a compactly weighted integral when the parameter derivative
is jointly continuous in a closed parameter interval surrounding the point. -/
theorem weighted_deriv {f : ℝ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    {a b x : ℝ} (ha : a < x) (hb : x < b) {u du : ℝ → ℝ → ℝ}
    (hc : ∀ v ∈ Icc a b, Continuous (u v))
    (hdc : ∀ v ∈ Icc a b, Continuous (du v))
    (hc2 : ContinuousOn du.uncurry (Icc a b ×ˢ tsupport f))
    (hd : ∀ v ∈ Icc a b, ∀ s, HasDerivAt (fun y ↦ u y s) (du v s) v) :
    HasDerivAt (fun v ↦ ∫ s, u v s * f s) (∫ s, du x s * f s) x := by
  let K := tsupport f
  have hk : IsCompact K := hK
  have hx : x ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hn : Icc a b ∈ 𝓝 x := Icc_mem_nhds ha hb
  have hcw : ContinuousOn (fun z : ℝ × ℝ ↦ ‖du z.1 z.2 * f z.2‖) (Icc a b ×ˢ K) :=
    (hc2.mul (hf.comp continuous_snd).continuousOn).norm
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).bddAbove_image hcw
  have eqint (g : ℝ → ℝ) : ∫ s in K, g s * f s = ∫ s, g s * f s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      rw [image_eq_zero_of_notMem_tsupport hs,mul_zero]
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := fun v s ↦ u v s * f s)
    (F' := fun v s ↦ du v s * f s) (bound := fun _ ↦ M) hn
    (Filter.mem_of_superset hn (fun v hv ↦ ((hc v hv).mul hf).aestronglyMeasurable))
    (((hc x hx).mul hf).continuousOn.integrableOn_compact hk)
    (((hdc x hx).mul hf).aestronglyMeasurable)
    ((ae_restrict_mem hk.measurableSet).mono (fun s hs v hv ↦
      hM (mem_image_of_mem _ (mk_mem_prod hv hs))))
    (integrableOn_const hk.measure_ne_top)
    (ae_of_all _ (fun s v hv ↦ (hd v hv s).mul_const (f s)))
  simpa only [eqint] using H.2

end OMA.S_mo_313433
end

section
noncomputable section
open Set Filter Topology MeasureTheory Real Function

namespace OMA.S_mo_313433

theorem conv_space_deriv {k k' : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hK : HasCompactSupport f) (r x : ℝ) (hc : Continuous (k r)) (hc' : Continuous (k' r))
    (hd : ∀ z, HasDerivAt (k r) (k' r z) z) :
    HasDerivAt (conv k f r) (conv k' f r x) x := by
  apply weighted_deriv hf hK (a := x-1) (b := x+1) (by linarith) (by linarith)
    (u := fun v s ↦ k r (v-s)) (du := fun v s ↦ k' r (v-s))
  · intro v _; exact hc.comp (continuous_const.sub continuous_id)
  · intro v _; exact hc'.comp (continuous_const.sub continuous_id)
  · exact (hc'.comp (continuous_fst.sub continuous_snd)).continuousOn
  · intro v _ s
    convert (hd (v-s)).comp v ((hasDerivAt_id v).sub_const s) using 1 <;> first | rfl | simp

theorem kernel_c (r : ℝ) : Continuous (kernel r) := by unfold kernel; fun_prop
theorem kernelX_c (r : ℝ) : Continuous (kernelX r) := by
  unfold kernelX kernel; fun_prop
theorem kernelXX_c (r : ℝ) : Continuous (kernelXX r) := by
  unfold kernelXX kernel; fun_prop

theorem conv_time_deriv {f : ℝ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun v ↦ conv kernel f v x) (conv kernelXX f r x) r := by
  apply weighted_deriv hf hK (a := r/2) (b := r+1) (by linarith) (by linarith)
    (u := fun v s ↦ kernel v (x-s)) (du := fun v s ↦ kernelXX v (x-s))
  · intro v _; exact (kernel_c v).comp (continuous_const.sub continuous_id)
  · intro v _; exact (kernelXX_c v).comp (continuous_const.sub continuous_id)
  · intro z hz
    have hv : 0 < z.1 := by linarith [hz.1.1]
    apply ContinuousAt.continuousWithinAt
    dsimp [uncurry, kernelXX, kernel]
    fun_prop (disch := positivity)
  · intro v hv s
    exact kernel_dr (by linarith [hv.1]) _

theorem temp_spatial {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (temp D t) (normHeat * conv kernelX (extended D) (D*t) x) x := by
  rw [show temp D t = (fun y ↦ normHeat * conv kernel (extended D) (D*t) y) from
    funext (fun y ↦ by simp [temp,ht.ne'])]
  exact (conv_space_deriv (extended_cont D) (extended_compact D)
    (D*t) x (kernel_c _) (kernelX_c _) (kernel_dx (mul_pos hD ht))).const_mul normHeat

theorem temp_second {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (temp D t)) (normHeat * conv kernelXX (extended D) (D*t) x) x := by
  have he : deriv (temp D t) = fun z ↦ normHeat * conv kernelX (extended D) (D*t) z :=
    funext (fun z ↦ (temp_spatial hD ht z).deriv)
  rw [he]
  exact (conv_space_deriv (extended_cont D) (extended_compact D) (D*t) x
    (kernelX_c _) (kernelXX_c _) (kernel_dxx (mul_pos hD ht))).const_mul normHeat

theorem temp_time {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun v ↦ temp D v x) (D * deriv (deriv (temp D t)) x) t := by
  rw [(temp_second hD ht x).deriv]
  have hh := ((conv_time_deriv (extended_cont D) (extended_compact D) (mul_pos hD ht) x).comp t
    ((hasDerivAt_id t).const_mul D)).const_mul normHeat
  have h' : HasDerivAt (fun v ↦ normHeat * conv kernel (extended D) (D*v) x)
      (D*(normHeat * conv kernelXX (extended D) (D*t) x)) t := by
    convert hh using 1 <;> first | rfl | simp [mul_comm,mul_left_comm,mul_assoc]
  exact h'.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono
    fun v hv ↦ by simp [temp, hv.ne'])

end OMA.S_mo_313433
end

section
noncomputable section
open Set Filter Topology Real Function MeasureTheory

namespace OMA.S_mo_313433

def imageMode (D t x s : ℝ) :=
  kernel (D*t) (x-s) - exp (s/D)*kernel (D*t) (x+s)

theorem imageMode_c (D t x : ℝ) : Continuous (imageMode D t x) := by
  unfold imageMode kernel; fun_prop

theorem image_formula (D t x : ℝ) : conv kernel (extended D) (D*t) x =
    ∫ s, imageMode D t x s * initial s := by
  let f := fun s ↦ kernel (D*t) (x-s) * initial s
  let g := fun s ↦ (exp (s/D)*kernel (D*t) (x+s)) * initial s
  have c₁ : Continuous (fun s : ℝ ↦ kernel (D*t) (x-s)) := (kernel_c _).comp (by fun_prop)
  have c₂ : Continuous (fun s : ℝ ↦ exp (s/D)*kernel (D*t) (x+s)) :=
    (continuous_id.div_const D).rexp.mul ((kernel_c _).comp (by fun_prop))
  have fi : Integrable f := (c₁.mul initial_cont).integrable_of_hasCompactSupport initial_compact.mul_left
  have gi : Integrable g := (c₂.mul initial_cont).integrable_of_hasCompactSupport initial_compact.mul_left
  have gr : Integrable (fun s ↦ g (-s)) := gi.comp_neg
  calc
    _ = ∫ s, f s - g (-s) := by
      unfold conv; apply integral_congr_ae; filter_upwards with s
      dsimp [f,g,extended]; rw [← sub_eq_add_neg]; ring
    _ = (∫ s, f s) - ∫ s, g s := by rw [integral_sub fi gr,integral_neg_eq_self]
    _ = ∫ s, f s - g s := (integral_sub fi gi).symm
    _ = _ := by apply integral_congr_ae; filter_upwards with s; dsimp [f,g,imageMode]; ring

theorem temp_wall {D : ℝ} (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t) : temp D t t = 0 := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    simp only [temp,if_true]
    by_contra hn
    linarith [(initial_support hn).2]
  · simp [temp,ht.ne',image_formula,imageMode,kernel_wall hD ht]

theorem temp_positive {D t x : ℝ} (hD : 0 < D) (ht : 0 < t) (hx : x < t) :
    0 < temp D t x := by
  rw [temp,if_neg ht.ne',image_formula]
  apply mul_pos normHeat_pos
  apply ((imageMode_c D t x).mul initial_cont).integral_pos_of_hasCompactSupport_nonneg_nonzero
    initial_compact.mul_left (x := -(5/2:ℝ))
  · intro s
    by_cases hn : initial s = 0
    · simp [hn]
    · exact mul_nonneg (kernel_image_positive hD ht hx (by linarith [(initial_support hn).2])).le
        (initial_bounds s).1
  · exact (mul_pos (kernel_image_positive hD ht hx (by norm_num : -(5/2:ℝ) < 0)) initial_center).ne'

end OMA.S_mo_313433
end

section
noncomputable section
open Real Set MeasureTheory Filter Topology

namespace OMA.S_mo_313433

def average (f : ℝ → ℝ) (r x : ℝ) :=
  (sqrt π)⁻¹ * ∫ z : ℝ, exp (-z^2) * f (x+2*sqrt r*z)

theorem average_cont {f : ℝ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    Continuous (fun p : ℝ × ℝ ↦ average f p.1 p.2) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuous hf
  unfold average
  apply Continuous.const_mul
  apply continuous_of_dominated (bound := fun z : ℝ ↦ exp (-z^2)*C)
  · intro p
    apply Continuous.aestronglyMeasurable
    exact (by fun_prop : Continuous (fun z : ℝ ↦ exp (-z^2))).mul
      (hf.comp (by fun_prop : Continuous (fun z : ℝ ↦ p.2+2*sqrt p.1*z)))
  · intro p
    apply ae_of_all; intro z
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
  · simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).mul_const C
  · apply ae_of_all; intro z
    exact continuous_const.mul (hf.comp (by fun_prop : Continuous
      (fun p : ℝ × ℝ ↦ p.2+2*sqrt p.1*z)))

theorem average_zero (f : ℝ → ℝ) (x : ℝ) : average f 0 x = f x := by
  have hg : (∫ z : ℝ, exp (-z^2)) = sqrt π := by simpa using integral_gaussian 1
  simp [average,integral_mul_const,hg,(sqrt_pos.2 pi_pos).ne']

theorem conv_rescale (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    normHeat * conv kernel f r x = average f r x := by
  let H := fun s : ℝ ↦ kernel r (x-s)*f s
  let a := 2*sqrt r
  have ha : 0 < a := by dsimp [a]; positivity
  have hchange : (∫ z : ℝ, H (x+a*z)) = a⁻¹ * ∫ s, H s := by
    calc
      _ = |a⁻¹| • ∫ y : ℝ, H (x+y) := Measure.integral_comp_mul_left (fun y ↦ H (x+y)) a
      _ = _ := by rw [integral_add_left_eq_self,abs_of_pos (inv_pos.2 ha),smul_eq_mul]
  have hker (z : ℝ) : H (x+a*z) = (sqrt r)⁻¹ * (exp (-z^2)*f (x+a*z)) := by
    have he : -((x-(x+a*z))^2)/(4*r) = -(z^2) := by
      dsimp [a]
      field_simp
      nlinarith [sq_sqrt hr.le, congrArg (fun y : ℝ ↦ y*z^2) (sq_sqrt hr.le)]
    simp only [H,kernel,he]
    ring
  simp_rw [hker] at hchange
  rw [integral_const_mul] at hchange
  change (2*sqrt π)⁻¹ * (∫ s, H s) = (sqrt π)⁻¹ *
    ∫ z : ℝ, exp (-z^2) * f (x+a*z)
  dsimp [a] at hchange
  field_simp [hr.ne',(sqrt_pos.2 hr).ne',(sqrt_pos.2 pi_pos).ne'] at hchange ⊢
  simpa only [a,mul_comm,mul_left_comm,mul_assoc] using hchange.symm

theorem temp_continuous {D : ℝ} (hD : 0 < D) :
    ContinuousOn (fun p : ℝ × ℝ ↦ temp D p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ p.1} := by
  have hc := (average_cont (extended_cont D) (extended_compact D)).comp
    (show Continuous (fun p : ℝ × ℝ ↦ (D*p.1,p.2)) by fun_prop)
  apply hc.continuousOn.congr
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  by_cases hz : t = 0
  · subst t
    simp [temp,average_zero,extended_left D hx]
  · simpa [temp,hz] using conv_rescale (extended D) (mul_pos hD (lt_of_le_of_ne ht (Ne.symm hz))) x

end OMA.S_mo_313433
end

section
noncomputable section
open Set Filter Topology MeasureTheory Real Function

namespace OMA.S_mo_313433

def response (t x D : ℝ) := temp D t x
def totalMass := normHeat * ∫ s, initial s

theorem response_pos {t x D : ℝ} (ht : 0 < t) (hx : x < t) (hD : 0 < D) : 0 < response t x D :=
  temp_positive hD ht hx

theorem response_zero {t : ℝ} (ht : 0 < t) (x : ℝ) : response t x 0 = 0 := by
  simp [response,temp,ht.ne',conv,kernel]

theorem response_on {t : ℝ} (ht : 0 < t) (x : ℝ) : ContinuousOn (response t x) (Ioi 0) := by
  have hc : ContinuousOn (fun D ↦ ∫ s, imageMode D t x s * initial s) (Ioi 0) := by
    apply continuousOn_integral_of_compact_support (k := tsupport initial) initial_compact
    · intro z hz
      have hD : 0 < z.1 := hz.1
      apply ContinuousAt.continuousWithinAt
      have hi := initial_cont.comp continuous_snd (X := ℝ × ℝ)
      dsimp [uncurry,imageMode,kernel]
      apply ContinuousAt.mul _ hi.continuousAt
      fun_prop (disch := positivity)
    · intro D s _ hs
      simp [image_eq_zero_of_notMem_tsupport hs]
  apply ((continuousOn_const (c := normHeat)).mul hc).congr
  intro D _
  simp only [response,temp,if_neg ht.ne',image_formula,Pi.mul_apply]

theorem image_le_kernel (D t x s : ℝ) : imageMode D t x s ≤ kernel (D*t) (x-s) := by
  unfold imageMode kernel
  apply sub_le_self
  positivity

theorem kernel_le_large {D : ℝ} (hD : 0 < D) (z : ℝ) : kernel D z ≤ (sqrt D)⁻¹ := by
  unfold kernel
  rw [← one_div, div_le_div_iff_of_pos_right (sqrt_pos.2 hD), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

theorem kernel_le_small {D z : ℝ} (hD : 0 < D) (hz : 1 ≤ z) : kernel D z ≤ 4*sqrt D := by
  have he : exp (-(z^2)/(4*D)) ≤ 4*D := by
    rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (z^2/(4*D))) (by positivity : 0 ≤ 4*D)
    have heq : z^2/(4*D)*(4*D) = z^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg (z-1)]
  unfold kernel
  apply (div_le_iff₀ (sqrt_pos.2 hD)).2
  nlinarith [sq_sqrt hD.le]

theorem response_le {D C t x : ℝ} (ht : 0 < t) (hh : ∀ s, initial s ≠ 0 →
    kernel (D*t) (x-s) ≤ C) : response t x D ≤ C*totalMass := by
  have hbound (s : ℝ) : imageMode D t x s * initial s ≤ C*initial s := by
    by_cases hn : initial s = 0
    · simp [hn]
    · exact mul_le_mul_of_nonneg_right ((image_le_kernel D t x s).trans (hh s hn)) (initial_bounds s).1
  have hi := integral_mono (μ := volume)
    (((imageMode_c D t x).mul initial_cont).integrable_of_hasCompactSupport initial_compact.mul_left)
    ((initial_cont.integrable_of_hasCompactSupport initial_compact).const_mul C) hbound
  rw [integral_const_mul] at hi
  calc
    response t x D = normHeat * ∫ s, imageMode D t x s * initial s := by
      simp only [response,temp,if_neg ht.ne',image_formula,Pi.mul_apply]
    _ ≤ normHeat*(C*∫ s, initial s) := mul_le_mul_of_nonneg_left hi normHeat_pos.le
    _ = _ := by unfold totalMass; ring

theorem response_small {D t x : ℝ} (hD : 0 < D) (ht : 0 < t) (hx : -1 ≤ x) :
    response t x D ≤ 4*sqrt (D*t)*totalMass := by
  apply response_le ht
  intro s hs
  exact kernel_le_small (mul_pos hD ht) (by linarith [(initial_support hs).2])

theorem response_cont {t x : ℝ} (ht : 0 < t) (hx : -1 ≤ x) (hw : x < t) :
    ContinuousOn (response t x) (Ici 0) := by
  intro D hD
  change 0 ≤ D at hD
  rcases hD.eq_or_lt with hz|hp
  · subst D
    change Tendsto (response t x) (𝓝[Ici 0] 0) (𝓝 (response t x 0))
    rw [response_zero ht]
    apply squeeze_zero' (g := fun v : ℝ ↦ 4*sqrt (v*t)*totalMass)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rcases (show 0 ≤ v from hv).eq_or_lt with e|h
      · simp [← e,response_zero ht]
      · exact (response_pos ht hw h).le
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rcases (show 0 ≤ v from hv).eq_or_lt with e|h
      · simp [← e,response_zero ht]
      · exact response_small h ht hx
    · have hc : Continuous (fun v : ℝ ↦ 4*sqrt (v*t)*totalMass) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ici 0))
  · exact (((response_on ht x) D hp).continuousAt (Ioi_mem_nhds hp)).continuousWithinAt

theorem response_vanishes {t x : ℝ} (ht : 0 < t) (hw : x < t) :
    Tendsto (response t x) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun v : ℝ ↦ (sqrt (v*t))⁻¹*totalMass)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with D hD using (response_pos ht hw hD).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with D hD using
      response_le ht (fun s _ ↦ kernel_le_large (mul_pos hD ht) (x-s))
  · have h := tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const ht)
    simpa using (tendsto_inv_atTop_zero.comp h).mul_const totalMass

end OMA.S_mo_313433
end

section
noncomputable section

open Filter Set Topology

namespace OMA.S_mo_313433

/-- A positive continuous temperature that vanishes at both ends of the
diffusivity range can realize any prescribed sequence of positive ratios. -/
theorem realize_ratios (A : ℝ → ℝ) (hc : ContinuousOn A (Ici 0))
    (hz : A 0 = 0) (hp : ∀ d > 0, 0 < A d) (hlarge : Tendsto A atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ α β : ℕ → ℝ, (∀ n, 0 < α n ∧ 0 < β n) ∧ Tendsto α atTop (𝓝 0) ∧
      Tendsto β atTop atTop ∧ Tendsto (fun n ↦ α n / β n) atTop (𝓝 0) ∧
      ∀ n, A (α n) / A (β n) = r n := by
  have pick (n : ℕ) : ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / ((n:ℝ)+1) ∧
      (n:ℝ)+1 ≤ b ∧ A a = r n * A b := by
    let h : ℝ := 1 / ((n:ℝ)+1)
    have hh : 0 < h := by dsimp [h]; positivity
    have hl : Tendsto (fun b ↦ r n * A b) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := r n)).mul hlarge
    have hev := (hl.eventually_lt_const (hp h hh)).and (eventually_ge_atTop ((n:ℝ)+1))
    obtain ⟨b, hb, hbnd⟩ := hev.exists
    have bp : 0 < b := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have pos := mul_pos (hr n) (hp b bp)
    have mem : r n * A b ∈ Icc (A 0) (A h) := ⟨by simpa [hz] using pos.le, hb.le⟩
    obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hh.le
      (hc.mono (fun _ hx ↦ hx.1)) mem
    have ane : a ≠ 0 := by rintro rfl; rw [hz] at heq; linarith
    exact ⟨a,b,lt_of_le_of_ne ha.1 ane.symm,ha.2,hbnd,heq⟩
  choose α β ha hu hb he using pick
  have hbpos (n : ℕ) : 0 < β n := by linarith [hb n,Nat.cast_nonneg (α := ℝ) n]
  have ha0 : Tendsto α atTop (𝓝 0) := squeeze_zero (fun n ↦ (ha n).le) hu
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hblarge : Tendsto β atTop atTop := tendsto_atTop_mono
    (fun n ↦ le_trans (by linarith : (n:ℝ) ≤ n+1) (hb n)) tendsto_natCast_atTop_atTop
  refine ⟨α,β,fun n ↦ ⟨ha n,hbpos n⟩,ha0,hblarge,?_,fun n ↦ ?_⟩
  · simpa [div_eq_mul_inv] using ha0.mul (tendsto_inv_atTop_zero.comp hblarge)
  · exact (div_eq_iff (hp _ (hbpos n)).ne').2 (he n)

end OMA.S_mo_313433
end

open Set Topology Filter
open OMA.S_mo_313433 in
theorem OMA.solution : type_of% @OMA.S_mo_313433.main := by
  refine ⟨initial,temp,initial_smooth,initial_bounds,initial_center,?_,?_⟩
  · intro D hD
    refine ⟨temp_continuous hD,fun x _ ↦ by simp [temp],fun _ ht ↦ temp_wall hD ht,?_⟩
    intro t ht x hx
    exact ⟨temp_positive hD ht hx,(temp_spatial hD ht x).differentiableAt,
      (temp_second hD ht x).differentiableAt,temp_time hD ht x⟩
  · intro t ht x hx hw r hr
    have h := realize_ratios (response t x) (response_cont ht hx hw) (response_zero ht x)
      (fun d hd ↦ response_pos ht hw hd) (response_vanishes ht hw)
    refine ⟨h r hr,?_⟩
    obtain ⟨a,b,hp,ha,hb,hab,he⟩ := h (fun n ↦ (r n)⁻¹) (fun n ↦ inv_pos.2 (hr n))
    refine ⟨b,a,fun n ↦ ⟨(hp n).2,(hp n).1⟩,hb,ha,?_,?_⟩
    · have htend : Tendsto (fun n ↦ a n / b n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hab,Eventually.of_forall
          (fun n ↦ div_pos (hp n).1 (hp n).2)⟩
      have hinv : Tendsto (fun n ↦ (a n / b n)⁻¹) atTop atTop := htend.inv_tendsto_nhdsGT_zero
      simpa only [inv_div] using hinv
    · intro n
      simpa [response] using congrArg Inv.inv (he n)
