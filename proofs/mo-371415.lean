import OMAStatements.S_mo_371415

/-!
The first field is a random constant vector. Its scalar amplitude has mass
1-a⁻⁴ at zero and equal masses at ±a. Integrating the affine field yields
the full joint law.

For the second field, use the increasing clock B(z)=z+ε(sin z-sin(2z)).
The positive periodic speed satisfies b(B(z))=B'(z). Start in a uniform
spatial phase, add an independent fair gradient sign, and set the initial
potential sign so that the faster of the two directions is selected.
At time 2 arccos(1/4) an elementary two-angle inequality shows that the
distance exceeds its unperturbed value by at least 3ε/16 everywhere.
Changing variables gives the fixed-point second moment as the mean of
(B')³, at most 1+36ε². The nonconstant speed gives strictly positive
variance. Integrating the squared velocity proves the asserted energy
bound. All constants are independent of the dimension.
-/

noncomputable section
namespace OMA.S_mo_371415

section
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem model_gradient (e : E) (s : ℝ) (x : E) :
    HasGradientAt (potential e s) (field e s x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((InnerProductSpace.toDual ℝ E) (s • e)).hasFDerivAt).const_add 1

theorem model_smooth (e : E) (s : ℝ) : ContDiff ℝ ⊤ (potential e s) := by
  exact contDiff_const.add (((InnerProductSpace.toDual ℝ E) (s • e)).contDiff)

theorem model_initial (e : E) (s : ℝ) :
    trajectory e s 0 = 0 ∧ potential e s 0 = 1 := by simp [trajectory,potential]

theorem model_flow (e : E) (s t : ℝ) :
    HasDerivAt (trajectory e s) ((-signValue (potential e s 0)) • field e s (trajectory e s t)) t := by
  change HasDerivAt (fun y : ℝ => (-y) • (s • e)) _ t
  simpa [potential,field,signValue,Pi.smul_def] using ((hasDerivAt_id t).neg.smul_const (s • e))

theorem model_values {e : E} (he : ‖e‖=1) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    displacement e s t=t*|s| ∧ energy e s t=t*s^2 ∧
      signValue (potential e s 0) * potential e s (trajectory e s t) = 1-t*s^2 := by
  constructor
  · simp [displacement,trajectory,norm_smul,he,abs_of_nonneg ht]
  constructor
  · simp [energy,field,norm_smul,he,sq_abs,smul_eq_mul]
  · simp [potential,trajectory,signValue,real_inner_smul_right,norm_smul,he,sq_abs]
    ring

end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem spike_bounds {a : ℝ} (ha : 2 ≤ a) : 0 < spike a ∧ spike a ≤ 1/16 := by
  have ap : 0 < a := by linarith
  constructor
  · unfold spike; positivity
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    have H : (2:ℝ)^4 ≤ a^4 := by gcongr
    nlinarith

theorem atom_integrable (f : ℝ → ℝ) (w x : ℝ) : Integrable f (atom w x) :=
  (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem weighted_integral (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    ∫ z, f z ∂(atom w x) = w*f x := by
  rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]

theorem law_integrable (a : ℝ) (f : ℝ → ℝ) : Integrable f (law a) :=
  ((atom_integrable f _ _).add_measure (atom_integrable f _ _)).add_measure (atom_integrable f _ _)

theorem law_integral {a : ℝ} (ha : 2 ≤ a) (f : ℝ → ℝ) :
    ∫ s, f s ∂law a = (1-spike a)*f 0 + (spike a/2)*f a + (spike a/2)*f (-a) := by
  obtain ⟨hp,hu⟩ := spike_bounds ha
  unfold law
  rw [integral_add_measure ((atom_integrable f _ _).add_measure (atom_integrable f _ _)) (atom_integrable f _ _),
    integral_add_measure (atom_integrable f _ _) (atom_integrable f _ _),
    weighted_integral f (by linarith),weighted_integral f (by positivity),weighted_integral f (by positivity)]

theorem law_prob {a : ℝ} (ha : 2 ≤ a) : IsProbabilityMeasure (law a) := by
  obtain ⟨hp,hu⟩ := spike_bounds ha
  constructor
  simp only [law,atom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by positivity),← ENNReal.ofReal_add (by linarith) (by positivity)]
  norm_num [show 1-spike a+spike a/2+spike a/2=1 by ring]

theorem law_event {a : ℝ} (ha : 2 ≤ a) (s : Set ℝ) (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (law a).real s = (if (0:ℝ) ∈ s then 1-spike a else 0) +
      (if a ∈ s then spike a/2 else 0) + (if -a ∈ s then spike a/2 else 0) := by
  rw [← integral_indicator_one (μ := law a) hs,law_integral ha]
  by_cases h0 : (0:ℝ) ∈ s <;> by_cases hp : a ∈ s <;> by_cases hn : -a ∈ s <;>
    simp [Set.indicator,h0,hp,hn]

theorem law_symm (a : ℝ) : (law a).map Neg.neg = law a := by
  simp [law,atom,Measure.map_add _ _ measurable_neg,Measure.map_smul,Measure.map_dirac' measurable_neg]
  abel

end

section
open MeasureTheory ProbabilityTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem field_reflection [MeasurableSpace E] [BorelSpace E] (a : ℝ) (e x y : E) :
    (law a).map (fun s => -(field e s x)) = (law a).map (fun s => field e s y) := by
  let f := fun s : ℝ => s • e
  have hf : Measurable f := (continuous_id.smul continuous_const).measurable
  calc
    _ = (law a).map (f ∘ Neg.neg) := by congr 1; ext s; simp [f,field]
    _ = ((law a).map Neg.neg).map f := (Measure.map_map hf measurable_neg).symm
    _ = _ := by rw [law_symm]; rfl

theorem field_moments {a : ℝ} (ha : 2 ≤ a) {e : E} (he : ‖e‖=1) (x : E) :
    (∫ s, ‖field e s x‖^2 ∂law a)=1/a^2 ∧
    (∫ s, ‖field e s x‖^4 ∂law a)=1 ∧
    variance (fun s => ‖field e s x‖^2) (law a)=1-spike a := by
  have ap : 0 < a := by linarith
  have sqn (s : ℝ) : ‖field e s x‖^2=s^2 := by simp [field,norm_smul,he,sq_abs]
  have fourth (s : ℝ) : ‖field e s x‖^4=s^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sqn]
  have first : (∫ s, s^2 ∂law a)=1/a^2 := by rw [law_integral ha]; simp [spike]; field_simp; ring
  simp_rw [fourth,sqn]
  refine ⟨first,?_,?_⟩
  · rw [law_integral ha]; simp [spike]; field_simp; ring
  · rw [variance_eq_integral (by fun_prop),first,law_integral ha]
    simp [spike]; field_simp; ring

theorem prob_zero {a : ℝ} (ha : 2 ≤ a) : (law a).real {s : ℝ | s=0}=1-spike a := by
  have ap : a ≠ 0 := by linarith
  rw [law_event ha _ (by measurability)]
  simp [ap]

theorem prob_large {a : ℝ} (ha : 2 ≤ a) : (law a).real {s : ℝ | |s|=a}=spike a := by
  have ap : 0 < a := by linarith
  rw [law_event ha _ (by measurability)]
  simp [abs_of_pos ap,ne_of_lt ap]

variable [CompleteSpace E]

theorem path_events {a : ℝ} (ha : 2 ≤ a) {e : E} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    (law a).real {s | displacement e s t=0 ∧ energy e s t=0}=1-spike a ∧
    (law a).real {s | displacement e s t=t*a ∧ energy e s t=t*a^2}=spike a := by
  have zero : {s | displacement e s t=0 ∧ energy e s t=0}={s : ℝ | s=0} := by
    ext s
    have H := model_values he s ht.le
    simp [H.1,H.2.1,ht.ne']
  have large : {s | displacement e s t=t*a ∧ energy e s t=t*a^2}={s : ℝ | |s|=a} := by
    ext s
    change (_ ∧ _) ↔ |s|=a
    rw [(model_values he s ht.le).1,(model_values he s ht.le).2.1]
    constructor
    · intro H; exact mul_left_cancel₀ ht.ne' H.1
    · intro H
      exact ⟨by rw [H],by rw [← sq_abs s,H]⟩
  exact ⟨zero ▸ prob_zero ha,large ▸ prob_large ha⟩

theorem crossing_probability {a : ℝ} (ha : 2 ≤ a) {e : E} (he : ‖e‖=1) {t : ℝ} (ht : 0 ≤ t) :
    (law a).real {s | signValue (potential e s 0)*potential e s (trajectory e s t)<0} =
      if 1<t*a^2 then spike a else 0 := by
  have S : {s | signValue (potential e s 0)*potential e s (trajectory e s t)<0} =
      {s : ℝ | 1<t*s^2} := by
    ext s
    simp only [Set.mem_ofPred_eq]
    rw [(model_values he s ht).2.2]
    exact sub_neg
  rw [S,law_event ha _ (by measurability)]
  by_cases h : 1 < t*a^2 <;> norm_num [h] <;> ring

end

section
open MeasureTheory Set intervalIntegral

theorem squared_integral {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    (∫ s in 0..t, f s)^2 ≤ t*(∫ s in 0..t, f s^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t; simp
  let m := (∫ s in 0..t, f s)/t
  have i1 := hf.intervalIntegrable_of_Icc ht.le (μ := volume)
  have i2 := (hf.pow 2).intervalIntegrable_of_Icc ht.le (μ := volume)
  have I : (∫ s in 0..t, (f s-m)^2)=
      (∫ s in 0..t, f s^2)-2*m*(∫ s in 0..t, f s)+t*m^2 := by
    simp_rw [show ∀ s, (f s-m)^2=f s^2-2*m*f s+m^2 by intro s;ring]
    rw [intervalIntegral.integral_add (f := fun s => f s^2-2*m*f s) (g := fun _ => m^2) (i2.sub (i1.const_mul (2*m))) intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun s => f s^2) (g := fun s => 2*m*f s) i2 (i1.const_mul (2*m)),intervalIntegral.integral_const_mul]
    simp [smul_eq_mul]
  have pos : 0 ≤ ∫ s in 0..t, (f s-m)^2 := intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg _)
  rw [I] at pos
  have middle : t*m = ∫ s in 0..t, f s := by dsimp [m]; field_simp
  nlinarith [mul_nonneg ht.le pos, congrArg (fun x : ℝ => x^2) middle]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pathwise_radius {x v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (dv : ∀ s ∈ Icc 0 t, HasDerivAt x (v s) s) (hv : ContinuousOn v (Icc 0 t)) :
    ‖x t-x 0‖^2 ≤ t*(∫ s in 0..t, ‖v s‖^2) := by
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s hs => dv s (by simpa [uIcc_of_le ht] using hs)) (hv.intervalIntegrable_of_Icc ht)
  have bound := intervalIntegral.norm_integral_le_integral_norm (f := v) ht (μ := volume)
  rw [eqn] at bound
  have hs := squared_integral ht hv.norm
  apply le_trans _ hs
  gcongr

theorem signed_loss {x : ℝ → E} {G : E → E} {g : E → ℝ} {sg t : ℝ} (ht : 0 ≤ t)
    (hsg : sg^2=1) (hg : ∀ s ∈ Icc 0 t, HasGradientAt g (G (x s)) (x s))
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x ((-sg) • G (x s)) s)
    (hc : ContinuousOn (fun s => ‖G (x s)‖^2) (Icc 0 t)) :
    sg*g (x t) = sg*g (x 0) - ∫ s in 0..t, ‖G (x s)‖^2 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => sg*g (x u)) (-(‖G (x s)‖^2)) s := by
    have Z := (((hg s hs).hasFDerivAt.comp_hasDerivAt s (hx s hs)).const_mul sg)
    convert Z using 1 <;> first | rfl | (simp [InnerProductSpace.toDual_apply_apply,real_inner_smul_right,real_inner_self_eq_norm_sq]; nlinarith [congrArg (fun z : ℝ => z*‖G (x s)‖^2) hsg])
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s hs => hd s (by simpa [uIcc_of_le ht] using hs)) (hc.neg.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg] at eqn
  linarith

end

section
open MeasureTheory ProbabilityTheory Filter Topology Set

theorem axis_unit (m : ℕ) : ‖axis m‖ = 1 := by simp [axis]

theorem scale_ge (m : ℕ) : 2 ≤ scale m := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem rare_limit : Tendsto (fun m : ℕ => spike (scale m)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (1:ℝ) / ((m:ℝ) + 2)) atTop (𝓝 0) := by
    have h₂ := (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [Nat.cast_add,Nat.cast_ofNat] using h₂
  simpa [spike,scale,div_pow] using h.pow 4

theorem rare_crossings (times : ℕ → ℝ) (ht : ∀ m, 0 ≤ times m) :
    Tendsto (fun m : ℕ => (law (scale m)).real {s | signValue (potential (axis m) s 0) *
      potential (axis m) s (trajectory (axis m) s (times m)) < 0}) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => measureReal_nonneg)
    (fun m => ?_) rare_limit
  rw [crossing_probability (scale_ge m) (axis_unit m) (ht m)]
  split <;> first | rfl | exact (spike_bounds (scale_ge m)).1.le

theorem uniform_moments (m : ℕ) (x : EuclideanSpace ℝ (Fin (m+1))) :
    (∫ s, ‖field (axis m) s x‖^2 ∂law (scale m)) ≤ 1/4 ∧
    (∫ s, ‖field (axis m) s x‖^4 ∂law (scale m)) = 1 ∧
    15/16 ≤ variance (fun s => ‖field (axis m) s x‖^2) (law (scale m)) ∧
    variance (fun s => ‖field (axis m) s x‖^2) (law (scale m)) ≤ 1 := by
  obtain ⟨hs,hf,hv⟩ := field_moments (scale_ge m) (axis_unit m) x
  rw [hs,hv]
  have ha := scale_ge m
  have hp := spike_bounds ha
  refine ⟨?_,hf,by linarith [hp.2],by linarith [hp.1]⟩
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by nlinarith [sq_nonneg (scale m-2)])

end

namespace Wave
section
open Real Set

noncomputable def d : ℝ := arccos (1/4)

noncomputable def length : ℝ := 2*d

noncomputable def eps : ℝ := 1/4096

noncomputable def bump (z : ℝ) := sin z - sin (2*z)

noncomputable def slope (z : ℝ) := cos z - 2*cos (2*z)

noncomputable def clock (z : ℝ) := z+eps*bump z

noncomputable def rate (z : ℝ) := 1+eps*slope z

theorem angle : cos d = 1/4 ∧ 1/2 ≤ sin d ∧ 0 < length ∧ length < 4 := by
  have hc : cos d=1/4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : 0 ≤ sin d := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hd : d < π/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hp : 0 < d := Real.arccos_pos.mpr (by norm_num)
  refine ⟨hc,?_,by unfold length;linarith,by unfold length;linarith [Real.pi_lt_four]⟩
  nlinarith [Real.sin_sq_add_cos_sq d]

theorem coords (z : ℝ) : |bump z| ≤ 2 ∧ |slope z| ≤ 3 := by
  have a := Real.abs_sin_le_one z
  have b := Real.abs_sin_le_one (2*z)
  have c := Real.abs_cos_le_one z
  have e := Real.abs_cos_le_one (2*z)
  rw [abs_le] at a b c e
  constructor <;> simp only [bump,slope] <;> rw [abs_le] <;> constructor <;> linarith

theorem sine_step (y h : ℝ) : sin (y+2*h)-sin y = 2*sin h*cos (y+h) := by
  rw [show y+2*h=(y+h)+h by ring,show sin y=sin ((y+h)-h) by congr 1;ring,
    Real.sin_add,Real.sin_sub]
  ring

theorem inc (y : ℝ) : bump (y+length)-bump y =
    2*sin d*(1/2 + cos (y+d) - (cos (y+d))^2) := by
  have h := sine_step y d
  have g := sine_step (2*y) (2*d)
  rw [show 2*y+2*(2*d)=2*(y+2*d) by ring,
      show 2*y+2*d=2*(y+d) by ring,Real.cos_two_mul,
      Real.sin_two_mul d,angle.1] at g
  unfold bump length
  linarith only [h,g]

theorem choice (y : ℝ) : 3/16 ≤ bump (y+length)-bump y ∨
    3/16 ≤ bump y-bump (y-length) := by
  have kc {z : ℝ} (hz : -(1/4) ≤ z) (hu : z ≤ 1) : (3:ℝ)/16 ≤ 1/2+z-z^2 := by
    nlinarith [mul_nonneg (show 0 ≤ z+1/4 by linarith) (show 0 ≤ 5/4-z by linarith)]
  have kval {z : ℝ} (hz : -(1/4) ≤ cos z) :
      (3:ℝ)/16 ≤ 2*sin d*(1/2+cos z-(cos z)^2) := by
    have H := kc hz (Real.cos_le_one z)
    nlinarith [mul_nonneg (show 0 ≤ 2*sin d-1 by linarith [angle.2.1])
       (show 0 ≤ 1/2+cos z-(cos z)^2 by linarith)]
  by_cases H : -(1/4) ≤ cos (y+d)
  · exact Or.inl ((inc y) ▸ kval H)
  · have A := Real.neg_one_le_cos y
    have S : cos (y+d)+cos (y-d)=2*cos y*cos d := by rw [Real.cos_add,Real.cos_sub];ring
    rw [angle.1] at S
    have H' : -(1/4) ≤ cos (y-d) := by linarith
    have J := inc (y-length)
    rw [sub_add_cancel,show y-length+d=y-d by unfold length;ring] at J
    exact Or.inr (J ▸ kval H')

theorem rate_bound (z : ℝ) : 1/2 ≤ rate z ∧ rate z ≤ 2 := by
  obtain ⟨a,b⟩ := abs_le.mp (coords z).2
  unfold rate eps
  constructor <;> linarith

theorem bump_deriv (z : ℝ) : HasDerivAt bump (slope z) z := by
  have h := (Real.hasDerivAt_sin z).sub
    ((Real.hasDerivAt_sin (2*z)).comp z ((hasDerivAt_id z).const_mul 2))
  change HasDerivAt (fun y => sin y - sin (2*y)) _ z
  simpa [slope,Function.comp_def,Pi.sub_def,mul_comm] using h

theorem clock_deriv (z : ℝ) : HasDerivAt clock (rate z) z := by
  exact (hasDerivAt_id z).add ((bump_deriv z).const_mul eps)

end
end Wave

namespace Wave
section
open Real Set MeasureTheory

theorem clock_cont : Continuous clock := continuous_iff_continuousAt.mpr (fun z => (clock_deriv z).continuousAt)

theorem rate_cont : Continuous rate := by unfold rate slope;fun_prop

theorem clock_mono : StrictMono clock := strictMono_of_deriv_pos (fun z => by
  rw [(clock_deriv z).deriv]; linarith [(rate_bound z).1])

theorem clock_onto : Function.Surjective clock := by
  intro x
  apply mem_range_of_exists_le_of_exists_ge clock_cont
  · refine ⟨x-2,?_⟩
    have h := (abs_le.mp (coords (x-2)).1).2
    unfold clock eps
    linarith
  · refine ⟨x+2,?_⟩
    have h := (abs_le.mp (coords (x+2)).1).1
    unfold clock eps
    linarith

noncomputable def clockIso : ℝ ≃o ℝ := clock_mono.orderIsoOfSurjective clock clock_onto

noncomputable def phase (y : ℝ) := clockIso.symm y

noncomputable def speed (y : ℝ) := rate (phase y)

theorem phase_clock (z : ℝ) : phase (clock z)=z := clockIso.symm_apply_apply z

theorem clock_phase (y : ℝ) : clock (phase y)=y := clockIso.apply_symm_apply y

theorem phase_cont : Continuous phase := clockIso.symm.continuous

theorem speed_cont : Continuous speed := rate_cont.comp phase_cont

theorem speed_clock (z : ℝ) : speed (clock z)=rate z := by simp only [speed,phase_clock]

noncomputable def period : ℝ := 2*π

theorem period_pos : 0 < period := by unfold period; positivity

theorem bump_period (z : ℝ) : bump (z+period)=bump z := by
  unfold bump period
  rw [show 2*(z+2*π)=(2*z+2*π)+2*π by ring]
  simp

theorem rate_period (z : ℝ) : rate (z+period)=rate z := by
  unfold rate slope period
  rw [show 2*(z+2*π)=(2*z+2*π)+2*π by ring]
  simp

theorem clock_period (z : ℝ) : clock (z+period)=clock z+period := by
  simp only [clock,bump_period];ring

theorem speed_period : Function.Periodic speed period := by
  intro x
  obtain ⟨z,rfl⟩ := clock_onto x
  rw [← clock_period,speed_clock,speed_clock,rate_period]

noncomputable def direction (y : ℝ) : ℝ :=
  if 3/16 ≤ bump (phase y+length)-bump (phase y) then 1 else -1

noncomputable def travel (y t : ℝ) := clock (phase y+direction y*t)-y

noncomputable def cutoff : ℝ := length + (3/32)*eps

theorem direction_cases (y : ℝ) : direction y=1 ∨ direction y= -1 := by
  unfold direction; split <;> simp [*]

theorem travel_zero (y : ℝ) : travel y 0=0 := by simp [travel,clock_phase]

theorem velocity (y t : ℝ) : HasDerivAt (travel y) (direction y * speed (y+travel y t)) t := by
  have h := ((clock_deriv (phase y+direction y*t)).comp t
    (((hasDerivAt_id t).const_mul (direction y)).const_add (phase y))).sub_const y
  have S : y+travel y t=clock (phase y+direction y*t) := by unfold travel;ring
  rw [S,speed_clock]
  convert h using 1 <;> first | rfl | ring

theorem fast_everywhere (y : ℝ) : cutoff < |travel y length| := by
  let z := phase y
  have hz : clock z=y := clock_phase y
  change cutoff < |clock (z+direction y*length)-y|
  by_cases H : (3:ℝ)/16 ≤ bump (z+length)-bump z
  · have D : direction y=1 := if_pos H
    rw [D,one_mul,← hz]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    unfold cutoff clock eps
    linarith
  · have J := (choice z).resolve_left H
    have D : direction y= -1 := if_neg H
    rw [D,neg_one_mul,← sub_eq_add_neg,← hz]
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    unfold cutoff clock eps
    linarith

end
end Wave

namespace Wave
section
open Real Set MeasureTheory

noncomputable def avg (f : ℝ → ℝ) : ℝ := (∫ y in 0..period, f y) / period

noncomputable def alpha : ℝ := avg (fun y => speed y^2)

noncomputable def gamma : ℝ := avg (fun y => (speed y^2-alpha)^2)

theorem shift_mean (f : ℝ → ℝ) (x : ℝ) :
    avg (fun y => f (speed (y+x))) = avg (fun y => f (speed y)) := by
  have p : Function.Periodic (fun y => f (speed y)) period := fun y => congrArg f (speed_period y)
  unfold avg
  rw [intervalIntegral.integral_comp_add_right (fun y => f (speed y)) x]
  simpa [add_comm] using congrArg (fun u : ℝ => u/period) (p.intervalIntegral_add_eq x 0)

theorem slope_zero : (∫ z in 0..period, slope z) = 0 := by
  have h : Continuous slope := by unfold slope;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => bump_deriv z) (h.intervalIntegrable _ _)]
  simpa only [zero_add,sub_eq_zero] using bump_period 0

theorem avg_cube : alpha = avg (fun z => (rate z)^3) := by
  have I := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := period)
    (fun z _ => clock_deriv z) rate_cont.continuousOn (speed_cont.pow 2)
  have C : clock 0=0 := by simp [clock,bump]
  have P : clock period=period := by simpa [C] using clock_period 0
  rw [P,C] at I
  simp only [Pi.pow_apply, Function.comp_apply] at I
  unfold alpha avg
  congr 1
  rw [← I]
  apply intervalIntegral.integral_congr
  intro z _
  change speed (clock z)^2*rate z=rate z^3
  rw [speed_clock];ring

theorem cube_bound (z : ℝ) : rate z^3 ≤ 1+3*eps*slope z+36*eps^2 := by
  have ⟨hl,hu⟩ := abs_le.mp (coords z).2
  have hh : (slope z)^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ slope z+3 by linarith)]
  have hp : (slope z)^2 * (3-slope z) ≥ 0 := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)
  unfold rate eps
  nlinarith

theorem alpha_upper : alpha ≤ 1+36*eps^2 := by
  rw [avg_cube,avg,div_le_iff₀ period_pos]
  have hs : Continuous slope := by unfold slope;fun_prop
  have hf : Continuous fun z : ℝ => (1+36*eps^2)+(3*eps)*slope z :=
    continuous_const.add (continuous_const.mul hs)
  have L := intervalIntegral.integral_mono_on (μ := volume) period_pos.le
    ((rate_cont.pow 3).intervalIntegrable 0 period) (hf.intervalIntegrable 0 period)
    (fun z _ => show rate z^3 ≤ (1+36*eps^2)+(3*eps)*slope z by linarith only [cube_bound z])
  rw [intervalIntegral.integral_add (f := fun _ => 1+36*eps^2) (g := fun z => 3*eps*slope z)
        intervalIntegrable_const ((hs.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,slope_zero] at L
  simp [smul_eq_mul] at L
  linarith only [L]

theorem alpha_pos : 0 < alpha := by
  apply div_pos _ period_pos
  apply intervalIntegral.intervalIntegral_pos_of_pos ((speed_cont.pow 2).intervalIntegrable _ _)
    (fun y => ?_) period_pos
  have h : 0 < speed y := lt_of_lt_of_le (by norm_num) (rate_bound (phase y)).1
  exact sq_pos_of_pos h

theorem gamma_pos : 0 < gamma := by
  apply div_pos _ period_pos
  apply intervalIntegral.integral_pos period_pos ((speed_cont.pow 2).sub continuous_const |>.pow 2).continuousOn
    (fun y _ => sq_nonneg _)
  have Z : clock 0 = 0 := by simp [clock,bump]
  have P : clock π = π := by simp [clock,bump,Real.sin_two_mul]
  have A := speed_clock 0
  have B := speed_clock π
  rw [Z] at A
  rw [P] at B
  have V : speed 0 ^ 2 ≠ speed π ^ 2 := by
    rw [A,B]
    norm_num [rate,slope,eps,Real.cos_two_mul]
  have E : 0 ∈ Icc 0 period := ⟨le_rfl,period_pos.le⟩
  have F : π ∈ Icc 0 period := ⟨Real.pi_pos.le,by unfold period;linarith [Real.pi_pos]⟩
  by_cases H : speed 0 ^2=alpha
  · exact ⟨π,F,sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => V (H.trans h.symm)))⟩
  · exact ⟨0,E,sq_pos_of_ne_zero (sub_ne_zero.mpr H)⟩

theorem beyond_budget : length^2*alpha < cutoff^2 := by
  have h := mul_le_mul_of_nonneg_left alpha_upper (sq_nonneg length)
  obtain ⟨_,_,hp,hu⟩ := angle
  have J := mul_pos hp (show 0 < 4-length by linarith)
  unfold cutoff eps at *
  nlinarith

end
end Wave

namespace Wave
section
open MeasureTheory Set Real

noncomputable def mean (f : ℝ → ℝ → ℝ) : ℝ :=
  (avg (f 1) + avg (f (-1)))/2

noncomputable def primitive (s y x : ℝ) : ℝ :=
  -s*direction y + s*(∫ z in 0..x, speed (y+z))

theorem primitive_grad (s y x : ℝ) : HasDerivAt (primitive s y) (s*speed (y+x)) x := by
  have hc : Continuous (fun z : ℝ => speed (y+z)) := speed_cont.comp (continuous_const.add continuous_id)
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul s).const_add _

theorem primitive_C1 (s y : ℝ) : ContDiff ℝ 1 (primitive s y) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (primitive_grad s y x).differentiableAt,?_⟩
  simp_rw [funext (fun x => (primitive_grad s y x).deriv)]
  exact continuous_const.mul (speed_cont.comp (continuous_const.add continuous_id))

theorem polarity (s y : ℝ) (hs : s=1 ∨ s= -1) :
    -signValue (primitive s y 0)*s = direction y := by
  obtain h|h := direction_cases y <;> rcases hs with rfl|rfl <;> norm_num [primitive,signValue,h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def coordinate (e x : E) : ℝ := inner ℝ e x

noncomputable def G (e : E) (s y : ℝ) (x : E) : E := (s*speed (y+coordinate e x)) • e

noncomputable def g (e : E) (s y : ℝ) (x : E) : ℝ := primitive s y (coordinate e x)

noncomputable def X (e : E) (y t : ℝ) : E := travel y t • e

theorem coordinate_diff (e x : E) :
    HasFDerivAt (coordinate e) ((InnerProductSpace.toDual ℝ E) e) x :=
  ((InnerProductSpace.toDual ℝ E) e).hasFDerivAt

theorem smooth (e : E) (s y : ℝ) : ContDiff ℝ 1 (g e s y) :=
  (primitive_C1 s y).comp (((InnerProductSpace.toDual ℝ E) e).contDiff)

theorem gradient (e : E) (s y : ℝ) (x : E) : HasGradientAt (g e s y) (G e s y x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have D := (primitive_grad s y (coordinate e x)).comp_hasFDerivAt x (coordinate_diff e x)
  change HasFDerivAt (primitive s y ∘ coordinate e) _ x
  rw [G,map_smul]
  exact D

theorem path_coordinate {e : E} (he : ‖e‖=1) (y t : ℝ) :
    coordinate e (X e y t) = travel y t := by
  simp [coordinate,X,real_inner_smul_right,real_inner_self_eq_norm_sq,he]

theorem starts (e : E) (y : ℝ) : X e y 0=0 := by simp [X,travel_zero]

theorem flow {e : E} (he : ‖e‖=1) (s y t : ℝ) (hs : s=1 ∨ s= -1) :
    HasDerivAt (X e y) ((-signValue (g e s y 0)) • G e s y (X e y t)) t := by
  have H := (velocity y t).smul_const e
  have zeroCoord : coordinate e 0=0 := by simp [coordinate]
  rw [G,path_coordinate he,g,zeroCoord,smul_smul,← mul_assoc,polarity s y hs]
  exact H

theorem norm_field {e : E} (he : ‖e‖=1) {s : ℝ} (hs : s=1 ∨ s= -1) (y : ℝ) (x : E) :
    ‖G e s y x‖ = speed (y+coordinate e x) := by
  have pos : 0 < speed (y+coordinate e x) := lt_of_lt_of_le (by norm_num) (rate_bound _).1
  rcases hs with rfl|rfl <;> simp [G,norm_smul,he,abs_of_pos pos]

theorem symmetric_law (e x z : E) (f : E → ℝ) :
    mean (fun s y => f (G e s y x)) = mean (fun s y => f (-G e s y z)) := by
  unfold mean
  have plus (u : E) := shift_mean (fun v : ℝ => f (v • e)) (coordinate e u)
  have minus (u : E) := shift_mean (fun v : ℝ => f (-(v • e))) (coordinate e u)
  simp only [G,one_mul,neg_one_mul,neg_smul,neg_neg,plus,minus]
  ring

theorem norm_mean {e : E} (he : ‖e‖=1) (x : E) (f : ℝ → ℝ) :
    mean (fun s y => f ‖G e s y x‖) = avg (fun y => f (speed y)) := by
  unfold mean
  simp_rw [norm_field he (Or.inl (rfl : (1:ℝ)=1)),norm_field he (Or.inr (rfl : (-1:ℝ)= -1))]
  rw [shift_mean];ring

theorem fourth_bound : avg (fun y => speed y^4) ≤ 16 := by
  unfold avg
  apply (div_le_iff₀ period_pos).2
  have H := intervalIntegral.integral_mono_on (μ := volume) period_pos.le
    ((speed_cont.pow 4).intervalIntegrable 0 period)
    (intervalIntegrable_const (b := period) (c := (16:ℝ)))
    (fun y _ => show speed y ^4 ≤ 16 by
      have hb := rate_bound (phase y)
      change rate (phase y)^4 ≤ 16
      calc _ ≤ (2:ℝ)^4 := by exact pow_le_pow_left₀ (by linarith [hb.1]) hb.2 4
           _ = _ := by norm_num)
  simpa [mul_comm,smul_eq_mul] using H

noncomputable def spent (e : E) (s y t : ℝ) : ℝ := ∫ u in 0..t, ‖G e s y (X e y u)‖^2

theorem all_exceed {e : E} (he : ‖e‖=1) {s : ℝ} (hs : s=1 ∨ s= -1) (y : ℝ) :
    cutoff < ‖X e y length - X e y 0‖ ∧ cutoff^2/length < spent e s y length := by
  have ht := angle.2.2.1
  have hcut : 0 < cutoff := by unfold cutoff eps;linarith
  have D : cutoff < ‖X e y length - X e y 0‖ := by simpa [starts,X,norm_smul,he,travel_zero] using fast_everywhere y
  refine ⟨D, (div_lt_iff₀ ht).2 ?_⟩
  have cont : Continuous (travel y) := continuous_iff_continuousAt.mpr (fun t => (velocity y t).continuousAt)
  have c : Continuous (fun t => (direction y*speed (y+travel y t)) • e) :=
    (continuous_const.mul (speed_cont.comp (continuous_const.add cont))).smul continuous_const
  have R := pathwise_radius (x := X e y) ht.le (fun t _ => (velocity y t).smul_const e) c.continuousOn
  have vnorm (u : ℝ) : ‖(direction y*speed (y+travel y u)) • e‖ = ‖G e s y (X e y u)‖ := by
    rw [norm_field he hs,path_coordinate he,norm_smul,he,mul_one,Real.norm_eq_abs,abs_mul]
    have A : 0 < speed (y+travel y u) := lt_of_lt_of_le (by norm_num) (rate_bound _).1
    rcases direction_cases y with h|h <;> simp [h,abs_of_pos A]
  simp only [vnorm] at R
  unfold spent
  grw [mul_comm _ length,← R]
  exact (sq_lt_sq₀ hcut.le (norm_nonneg _)).2 D

end
end Wave

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem affine {a : ℝ} (ha : 2 ≤ a) (m : ℕ) : AffineExample m a := by
  exact ⟨law_prob ha,fun s => (model_smooth (axis m) s).of_le (by simp),
    model_gradient _,field_reflection _ _,field_moments ha (axis_unit _),
    model_initial _,model_flow _,fun _ ht => path_events ha (axis_unit _) ht,
    fun _ ht => crossing_probability ha (axis_unit _) ht⟩

theorem adaptive (m : ℕ) : AdaptiveExample m Wave.alpha Wave.gamma Wave.length Wave.cutoff := by
  let e := axis m
  have he : ‖e‖=1 := axis_unit m
  refine ⟨Wave.G e,Wave.g e,Wave.X e,Wave.smooth _,Wave.gradient _,Wave.symmetric_law _,?_,
    Wave.starts _,fun s y t hs => Wave.flow he s y t hs, fun s y hs => Wave.all_exceed he hs y⟩
  intro u
  exact ⟨Wave.norm_mean he u (fun v => v^2),
    (Wave.norm_mean he u (fun v => v^4)).le.trans Wave.fourth_bound,
    Wave.norm_mean he u (fun v => (v^2-Wave.alpha)^2)⟩

end

end OMA.S_mo_371415

open OMA.S_mo_371415 MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_371415.main := by
  refine ⟨fun m _ ha => affine ha m, uniform_moments, rare_crossings, ?_,
    fun _ _ _ _ ht hd hc => pathwise_radius ht hd hc,
    fun _ _ _ _ _ _ ht hs hg hx hc => signed_loss ht hs hg hx hc⟩
  refine ⟨Wave.alpha,Wave.gamma,Wave.length,Wave.cutoff,Wave.alpha_pos,Wave.gamma_pos,
    Wave.angle.2.2.1,?_,Wave.beyond_budget,adaptive⟩
  unfold Wave.cutoff Wave.eps;linarith [Wave.angle.2.2.1]
