import OMAStatements.S_mo_244006

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace OMA.S_mo_244006

theorem profile_factors (c : ℝ) :
    profile c = (1-c)^2*(2+c)/4 ∧ 1-profile c = (1+c)^2*(2-c)/4 := by
  constructor <;> unfold profile <;> ring

theorem profile_bounds {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    profile c ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := hc
  obtain ⟨hd,he⟩ := profile_factors c
  constructor
  · rw [hd]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  · have h : 0 ≤ 2-c := by linarith
    nlinarith [mul_nonneg (sq_nonneg (1+c)) h]

theorem profile_zero {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) : profile c = 0 ↔ c = 1 := by
  rw [(profile_factors c).1]
  have hn : 2+c ≠ 0 := by linarith [hc.1]
  constructor
  · intro h
    have z : (1-c)^2*(2+c)=0 := by linarith
    have hz := (mul_eq_zero.mp z).resolve_right hn
    have : 1-c=0 := by simpa using hz
    linarith
  · rintro rfl; norm_num

theorem profile_one {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) : profile c = 1 ↔ c = -1 := by
  have hn : 2-c ≠ 0 := by linarith [hc.2]
  constructor
  · intro h
    have z : (1+c)^2*(2-c)=0 := by linarith [(profile_factors c).2]
    have hz := (mul_eq_zero.mp z).resolve_right hn
    have hz' : 1+c=0 := by simpa using hz
    linarith
  · rintro rfl; norm_num [profile]

theorem folded_deriv (w : ℝ) : HasDerivAt folded ((3/4:ℝ)*(sin w)^3) w := by
  have h := (((hasDerivAt_const w (2:ℝ)).sub ((Real.hasDerivAt_cos w).const_mul 3)).add
    ((Real.hasDerivAt_cos w).pow 3)).div_const 4
  apply h.congr_deriv
  have ht := congrArg (fun u : ℝ => sin w*u) (Real.sin_sq_add_cos_sq w)
  try dsimp at ht
  nlinarith

theorem folded_second (w : ℝ) :
    HasDerivAt (fun z : ℝ => (3/4:ℝ)*(sin z)^3) (2 * driftC (cos w)) w := by
  have h := ((Real.hasDerivAt_sin w).pow 3).const_mul (3/4:ℝ)
  apply h.congr_deriv
  unfold driftC
  have ht := congrArg (fun u : ℝ => cos w*u) (Real.sin_sq_add_cos_sq w)
  try dsimp at ht
  nlinarith

theorem folded_variance (w : ℝ) :
    ((3/4:ℝ)*(sin w)^3)^2 = varianceC (cos w) := by
  unfold varianceC
  have h : 1-(cos w)^2 = (sin w)^2 := by linarith [Real.sin_sq_add_cos_sq w]
  rw [h]; ring

theorem folded_mem (w : ℝ) : folded w ∈ Icc (0:ℝ) 1 :=
  profile_bounds ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem folded_zero_iff (w : ℝ) : folded w = 0 ↔ ∃ n : ℤ, (n:ℝ)*(2*π)=w := by
  rw [folded, profile_zero ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩, Real.cos_eq_one_iff]

theorem coordinate_profile {c : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) :
    coordinate (profile c) = c := by
  let u := arcsin (c/2)
  have hu : sin u = c/2 := Real.sin_arcsin (by linarith [hc.1]) (by linarith [hc.2])
  have half : arcsin (1/2:ℝ) = π/6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlu : -(π/6) ≤ u := by
    have h := Real.arcsin_le_arcsin (show -(1/2:ℝ) ≤ c/2 by linarith [hc.1])
    rw [Real.arcsin_neg, half] at h; exact h
  have hru : u ≤ π/6 := by
    have h := Real.arcsin_le_arcsin (show c/2 ≤ (1/2:ℝ) by linarith [hc.2])
    rw [half] at h; exact h
  have h3 : 1-2*profile c = sin (3*u) := by
    rw [Real.sin_three_mul,hu]; unfold profile; ring
  rw [coordinate,h3,Real.arcsin_sin (by linarith) (by linarith)]
  rw [show 3*u/3=u by ring,hu]; ring

theorem coeff_continuous : Continuous drift ∧ Continuous variance := by
  unfold drift variance driftC varianceC coordinate
  constructor <;> fun_prop

theorem variance_positive {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    0 < variance (profile c) := by
  rw [variance,coordinate_profile ⟨hc.1.le,hc.2.le⟩,varianceC]
  have hp : 0<1+c := by linarith [hc.1]
  have hm : 0<1-c := by linarith [hc.2]
  have h : 0 < 1-c^2 := by nlinarith [mul_pos hp hm]
  positivity

theorem boundary_coefficients : drift 0=0 ∧ drift 1=0 ∧ variance 0=0 ∧ variance 1=0 := by
  have h1 := coordinate_profile (c:=1) (by constructor <;> norm_num)
  have hm := coordinate_profile (c:=-1) (by constructor <;> norm_num)
  norm_num [profile] at h1 hm
  norm_num [drift,variance,driftC,varianceC,h1,hm]

theorem folded_continuous : Continuous folded := by unfold folded profile; fun_prop

theorem folded_one_iff (w : ℝ) : folded w = 1 ↔ ∃ k : ℤ, π+k*(2*π)=w := by
  rw [folded,profile_one ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,Real.cos_eq_neg_one_iff]

theorem folded_interior_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    ∀ᵐ ω ∂P, folded (s+B t ω) ∈ Ioo (0:ℝ) 1 := by
  have h := hB.hasLaw_eval t
  apply (h.ae_iff (p:=fun y : ℝ => folded (s+y) ∈ Ioo (0:ℝ) 1) ?_).2
  · apply (gaussianReal_absolutelyContinuous 0 ht).ae_le
    have hz : ∀ᵐ y : ℝ ∂volume, y ∉ range (fun n : ℤ => (n:ℝ)*(2*π)-s) :=
      (countable_range _).ae_notMem volume
    have ho : ∀ᵐ y : ℝ ∂volume, y ∉ range (fun n : ℤ => π+(n:ℝ)*(2*π)-s) :=
      (countable_range _).ae_notMem volume
    filter_upwards [hz,ho] with y hy0 hy1
    obtain ⟨hm,hM⟩ := folded_mem (s+y)
    refine ⟨lt_of_le_of_ne hm ?_,lt_of_le_of_ne hM ?_⟩
    · intro he; obtain ⟨n,hn⟩ := (folded_zero_iff _).1 he.symm
      exact hy0 ⟨n,by linarith⟩
    · intro he; obtain ⟨n,hn⟩ := (folded_one_iff _).1 he
      exact hy1 ⟨n,by linarith⟩
  · apply measurableSet_setOfPred.1
    exact (folded_continuous.comp (continuous_const.add continuous_id)).measurable measurableSet_Ioo

theorem hit_lower_on_crossing {B : ℝ≥0 → ℝ} (h : Continuous B) (h0 : B 0=0)
    {s : ℝ} (hs : 0 < s) (hw : B 1 < -s) :
    ∃ t ∈ Icc (0:ℝ≥0) 1, folded (s+B t)=0 := by
  have hz : -s ∈ Icc (B 1) (B 0) := ⟨hw.le,by rw [h0]; linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ≥0)≤1 by norm_num) h.continuousOn hz
  refine ⟨t,ht,?_⟩
  rw [he,add_neg_cancel]; norm_num [folded,profile]

private theorem standard_integrable : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal' _ (by norm_num))

private theorem standard_sq_integrable : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_gaussianReal' _ (by norm_num))

private theorem standard_sq_mean : (∫ z : ℝ, z^2 ∂gaussianReal 0 1)=1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem normal_differentiation (f d : ℝ → ℝ) (D : ∀ y, HasDerivAt f (d y) y)
    (hd : Continuous d) (x e K : ℝ) (hf : ∀ y, |f y| ≤ K) (hb : ∀ y, |d y| ≤ K) :
    HasDerivAt (gaussianStep f x) (∫ z, d (x+e*z)*z ∂gaussianReal 0 1) e := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun y => (D y).continuousAt
  have cd (u : ℝ) : Continuous (fun z : ℝ => d (x+u*z)*z) := by fun_prop
  have cg (u : ℝ) : Continuous (fun z : ℝ => f (x+u*z)) := by fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gaussianReal 0 1)
    (F:=fun u z : ℝ => f (x+u*z)) (F':=fun u z : ℝ => d (x+u*z)*z)
    (bound:=fun z : ℝ => K*|z|) (s:=univ) univ_mem
    (.of_forall fun u => (cg u).aestronglyMeasurable)
    ((integrable_const K).mono' (cg e).aestronglyMeasurable (.of_forall fun z => hf _))
    (cd e).aestronglyMeasurable ?_ (standard_integrable.abs.const_mul K) ?_).2
  · exact .of_forall fun z u _ => by simpa [Real.norm_eq_abs,abs_mul] using (mul_le_mul_of_nonneg_right (hb (x+u*z)) (abs_nonneg z))
  · exact .of_forall fun z u _ => by simpa [Function.comp_def] using ((D _).comp u (((hasDerivAt_id u).mul_const z).const_add x))

private theorem gradient_at_zero (d dd : ℝ → ℝ) (D : ∀ y, HasDerivAt d (dd y) y)
    (hd : Continuous dd) (x K : ℝ) (hb : ∀ y, |dd y| ≤ K) :
    HasDerivAt (fun e : ℝ => ∫ z, d (x+e*z)*z ∂gaussianReal 0 1) (dd x) 0 := by
  have cd : Continuous d := continuous_iff_continuousAt.2 fun y => (D y).continuousAt
  have cb (e : ℝ) : Continuous (fun z : ℝ => d (x+e*z)*z) := by fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gaussianReal 0 1)
    (F:=fun e z : ℝ => d (x+e*z)*z) (F':=fun e z : ℝ => dd (x+e*z)*z^2)
    (bound:=fun z : ℝ => K*z^2) (s:=univ) (x₀:=(0:ℝ)) univ_mem
    (.of_forall fun e => (cb e).aestronglyMeasurable)
    (by simpa using standard_integrable.const_mul (d x))
    (by simpa using (show Continuous (fun z : ℝ => dd x*z^2) by fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun z e _ => by
      simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg z)] using
        mul_le_mul_of_nonneg_right (hb (x+e*z)) (sq_nonneg z))
    (standard_sq_integrable.const_mul K)
    (ae_of_all _ fun z e _ => by
      have h := ((D _).comp e (((hasDerivAt_id e).mul_const z).const_add x)).mul_const z
      simpa [pow_two,mul_assoc] using h)
  simpa [integral_const_mul,standard_sq_mean] using h.2

theorem gaussian_generator (f d dd : ℝ → ℝ) (h₁ : ∀ y, HasDerivAt f (d y) y)
    (h₂ : ∀ y, HasDerivAt d (dd y) y) (hc : Continuous dd)
    (K : ℝ) (hb : ∀ y, |f y| ≤ K ∧ |d y| ≤ K ∧ |dd y| ≤ K) (x : ℝ) :
    Tendsto (fun e : ℝ => (gaussianStep f x e - f x)/e^2) (𝓝[>] 0) (𝓝 (dd x/2)) := by
  let g := fun e : ℝ => ∫ z, d (x+e*z)*z ∂gaussianReal 0 1
  have cd : Continuous d := continuous_iff_continuousAt.2 fun y => (h₂ y).continuousAt
  have H (e : ℝ) : HasDerivAt (gaussianStep f x) (g e) e :=
    normal_differentiation f d h₁ cd x e K (fun y => (hb y).1) (fun y => (hb y).2.1)
  have D : HasDerivAt g (dd x) 0 := gradient_at_zero d dd h₂ hc x K (fun y => (hb y).2.2)
  have g0 : g 0 = 0 := by
    simp only [g,zero_mul,add_zero]; rw [integral_const_mul,integral_id_gaussianReal,mul_zero]
  have u0 : gaussianStep f x 0 = f x := by simp [gaussianStep]
  have hq : Tendsto (fun e : ℝ => g e/e) (𝓝[>] 0) (𝓝 (dd x)) := by
    have z := D.hasDerivWithinAt (s:=Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope] at z
    have hslope : slope g 0 = (fun e => g e/e) := by funext e; rw [slope_def_field,g0]; simp
    rw [hslope] at z
    exact z.mono_left (by
      apply nhdsWithin_mono; exact fun a ha => ⟨ha,ne_of_gt ha⟩)
  refine HasDerivAt.lhopital_zero_nhdsGT
    (.of_forall fun e => (H e).sub_const (f x))
    (.of_forall fun e => by simpa [Pi.pow_apply,Function.comp_def] using (hasDerivAt_pow 2 e))
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with e he
    exact mul_ne_zero (by norm_num) (ne_of_gt he)
  · have h := ((H 0).continuousAt.tendsto.sub (tendsto_const_nhds (x:=f x))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa [u0] using h
  · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).pow 2)
  · convert hq.div_const 2 using 1 <;> first | rfl | (ext e; ring)

private theorem coeff_bounds (w:ℝ) :
    |(3/4:ℝ)*sin w^3| ≤ 1 ∧ |2*driftC (cos w)| ≤ 3 := by
  have hs := abs_sin_le_one w
  have hc := abs_cos_le_one w
  have hsq : cos w^2 ≤ 1 := by nlinarith [sq_nonneg (sin w),sin_sq_add_cos_sq w]
  have h1 : |1-cos w^2| ≤ 1 := (abs_le).2 ⟨by linarith,by nlinarith [sq_nonneg (cos w)]⟩
  have hs3 := pow_le_pow_left₀ (abs_nonneg (sin w)) hs 3
  constructor
  · rw [abs_mul,abs_pow]; norm_num at hs3 ⊢; linarith
  · unfold driftC; rw [abs_mul, abs_mul, abs_mul]
    norm_num
    nlinarith [mul_le_mul hc h1 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]

theorem folded_generator (f d dd : ℝ → ℝ) (h₁ : ∀ y, HasDerivAt f (d y) y)
    (h₂ : ∀ y, HasDerivAt d (dd y) y) (hc : Continuous dd) (w : ℝ) :
    Tendsto (fun e : ℝ => (gaussianStep (fun v => f (folded v)) w e-f (folded w))/e^2)
      (𝓝[>] 0) (𝓝 (drift (folded w)*d (folded w)+variance (folded w)/2*dd (folded w))) := by
  let v := fun z : ℝ => (3/4:ℝ)*(sin z)^3
  let v' := fun z : ℝ => 2*driftC (cos z)
  let D := fun z => d (folded z)*v z
  let D' := fun z => dd (folded z)*(v z)^2 + d (folded z)*v' z
  have cf : Continuous f := continuous_iff_continuousAt.2 fun z => (h₁ z).continuousAt
  have cd : Continuous d := continuous_iff_continuousAt.2 fun z => (h₂ z).continuousAt
  have cg := folded_continuous
  have ct : Continuous (fun y => max |f y| (max |d y| |dd y|)) := by fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=1)).exists_bound_of_continuousOn ct.continuousOn
  have hb (z:ℝ) : |f (folded z)| ≤ K ∧ |d (folded z)| ≤ K ∧ |dd (folded z)| ≤ K := by
    have hh := hK _ (folded_mem z)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hh
    simpa only [max_le_iff] using hh
  have hk : 0 ≤ K := (abs_nonneg _).trans (hb 0).1
  have dg (z : ℝ) : HasDerivAt (fun u => f (folded u)) (D z) z :=
    (h₁ _).comp z (folded_deriv z)
  have dg' (z : ℝ) : HasDerivAt D (D' z) z := by
    apply (((h₂ _).comp z (folded_deriv z)).mul (folded_second z)).congr_deriv
    dsimp [D',v,v']; ring
  have cD' : Continuous D' := by dsimp [D',v,v',driftC]; fun_prop
  have hbound (z:ℝ) : |f (folded z)| ≤ 4*K ∧ |D z| ≤ 4*K ∧ |D' z| ≤ 4*K := by
    obtain ⟨h0,h1,h2⟩ := hb z
    obtain ⟨hv,hv'⟩ := coeff_bounds z
    change |v z| ≤ 1 at hv
    change |v' z| ≤ 3 at hv'
    have hv2 : |v z|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hD := mul_le_mul h1 hv (abs_nonneg _) hk
    have hD1 := mul_le_mul h2 hv2 (sq_nonneg _) hk
    have hD2 := mul_le_mul h1 hv' (abs_nonneg _) hk
    refine ⟨by linarith,?_,?_⟩
    · dsimp [D]; rw [abs_mul]; linarith
    · dsimp only [D']; apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_pow]; linarith
  have H := gaussian_generator _ D D' dg dg' cD' (4*K) hbound w
  convert H using 2
  dsimp [D',v,v',variance,drift]
  rw [folded_variance,folded,coordinate_profile ⟨neg_one_le_cos _,cos_le_one _⟩]
  ring

theorem crossing_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s : ℝ) (hs : 0<s) :
    0 < P {ω | ∃ t ∈ Icc (0:ℝ≥0) 1, folded (s+B t ω) = 0} := by
  have ht : 0 < gaussianReal 0 1 (Iio (-s)) := by
    apply pos_iff_ne_zero.2
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 (v:=1) (by norm_num) hz
    exact (isOpen_Iio.measure_pos volume nonempty_Iio).ne' hv
  have heq := (hB.hasLaw_eval 1).measure_eq (p:=fun x : ℝ => x < -s) measurableSet_Iio
  have hsub : {ω | B 1 ω < -s} ≤ᵐ[P]
      {ω | ∃ t ∈ Icc (0:ℝ≥0) 1, folded (s+B t ω) = 0} := by
    filter_upwards [hB.cont,hB.eval_zero_ae_eq_zero] with ω hω h0 hlt
    exact hit_lower_on_crossing hω h0 hs hlt
  exact lt_of_lt_of_le (heq.symm ▸ ht) (measure_mono_ae hsub)

theorem freeze_space {l w : ℝ → ℝ} {t x dl dw : ℝ} (hl : HasDerivAt l dl t)
    (hw : HasDerivAt w dw t) (hn : w t ≠ 0) :
    HasDerivAt (fun t => (x-l t)/w t)
      (-(dl+((x-l t)/w t)*dw)/w t) t ∧
    HasDerivAt (fun x => (x-l t)/w t) (1/w t) x := by
  constructor
  · apply (((hasDerivAt_const t x).sub hl).div hw hn).congr_deriv
    simp only [Pi.sub_apply]; field_simp; ring
  · simpa using ((hasDerivAt_id x).sub_const (l t)).div_const (w t)

theorem transformed_generator (x l w dl dw b a ft fy fyy : ℝ) (hw : w ≠ 0) :
    (ft - fy*(dl+((x-l)/w)*dw)/w) + b*(fy/w) + a/2*(fyy/w^2) =
      ft + ((b-dl-((x-l)/w)*dw)/w)*fy + (a/w^2)/2*fyy := by ring

theorem choose_phase (w : ℝ) : cos (phase (folded w)) = cos w := by
  rw [phase,folded,coordinate_profile ⟨neg_one_le_cos _,cos_le_one _⟩,
    cos_arccos (neg_one_le_cos _) (cos_le_one _)]

theorem same_phase_law {u v : ℝ} (h : cos u=cos v) (t : ℝ≥0) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f (folded (u+z)) ∂gaussianReal 0 t) =
    ∫⁻ z, f (folded (v+z)) ∂gaussianReal 0 t := by
  have hs : sin u^2=sin v^2 := by linarith [sin_sq_add_cos_sq u,sin_sq_add_cos_sq v,congrArg (fun a : ℝ => a^2) h]
  have hcases : sin u=sin v ∨ sin u = -sin v := by
    have hh : (sin u-sin v)*(sin u+sin v)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with ha|ha
    · left; linarith
    · right; linarith
  rcases hcases with ha|ha
  · apply lintegral_congr; intro z; simp [folded,cos_add,h,ha]
  · have hn : (gaussianReal 0 t).map (fun z : ℝ => -z)=gaussianReal 0 t := by
      simpa using (gaussianReal_map_neg (μ:=0) (v:=t))
    have hm : Measurable (fun z : ℝ => f (folded (v+z))) :=
      hf.comp (folded_continuous.comp (continuous_const.add continuous_id)).measurable
    conv_rhs => rw [← hn, lintegral_map hm (show Measurable (fun z : ℝ => -z) by fun_prop)]
    apply lintegral_congr; intro z
    have he : cos (u+z) = cos (v+ -z) := by rw [cos_add,cos_add,h,ha,cos_neg,sin_neg]; ring
    simp [folded,he]

theorem phase_expectation (w : ℝ) (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    evolution t (folded w) f = ∫⁻ z, f (folded (w+z)) ∂gaussianReal 0 t :=
  same_phase_law (choose_phase w) t _ hf

theorem semigroup (x : ℝ) (s t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    evolution (s+t) x f = evolution s x (fun y => evolution t y f) := by
  have hμ : (gaussianReal 0 s) ∗ (gaussianReal 0 t) = gaussianReal 0 (s+t) := by
    simpa using (gaussianReal_conv_gaussianReal (m₁:=0) (m₂:=0) (v₁:=s) (v₂:=t))
  unfold evolution at *
  have hm : Measurable (fun z : ℝ => f (folded (phase x+z))) :=
    hf.comp (folded_continuous.comp (continuous_const.add continuous_id)).measurable
  rw [← hμ, Measure.lintegral_conv hm]
  apply lintegral_congr; intro z
  simpa only [evolution,← add_assoc] using (phase_expectation (phase x+z) t hf).symm

theorem folded_right_inverse {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : folded (phase x)=x := by
  have h0 : folded 0 = 0 := by norm_num [folded,profile]
  have hp : folded π = 1 := by norm_num [folded,profile]
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc pi_pos.le folded_continuous.continuousOn
    (show x ∈ Icc (folded 0) (folded π) by rwa [h0,hp])
  rw [←hw]; exact congrArg profile (choose_phase w)

theorem actual_generator (f d dd : ℝ → ℝ) (h₁ : ∀ y, HasDerivAt f (d y) y)
    (h₂ : ∀ y, HasDerivAt d (dd y) y) (hc : Continuous dd) (w : ℝ) :
    Tendsto (fun t : ℝ => ((∫ z, f (folded (w+z)) ∂gaussianReal 0 t.toNNReal)-f (folded w))/t)
      (𝓝[>] 0) (𝓝 (drift (folded w)*d (folded w)+variance (folded w)/2*dd (folded w))) := by
  have hroot : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
      exact sqrt_pos.2 ht
  apply ((folded_generator f d dd h₁ h₂ hc w).comp hroot).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
  change (gaussianStep (fun v => f (folded v)) w (sqrt t) - _) / (sqrt t)^2 = _
  rw [sq_sqrt ht.le]
  have hv : (gaussianReal 0 1).map (fun y : ℝ => sqrt t*y) = gaussianReal 0 t.toNNReal := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt ht.le, Real.toNNReal_of_nonneg ht.le]
  have cf : Continuous f := continuous_iff_continuousAt.2 fun u => (h₁ u).continuousAt
  rw [← hv,integral_map (by fun_prop) (show AEStronglyMeasurable (fun y : ℝ => f (folded (w+y))) _ from
    (cf.comp (folded_continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable)]
  rfl

theorem positive_inside (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < variance x := by
  let w := phase x
  have hw : folded w = x := folded_right_inverse ⟨hx.1.le,hx.2.le⟩
  have hc : cos w ∈ Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _,cos_le_one _⟩
  have hn : cos w ≠ 1 := by
    intro hi; have h := (profile_zero hc).2 hi
    rw [←hw] at hx; exact hx.1.ne' h
  have hm : cos w ≠ -1 := by
    intro hi; have h := (profile_one hc).2 hi
    rw [←hw] at hx; exact hx.2.ne h
  rw [←hw]; exact variance_positive ⟨lt_of_le_of_ne hc.1 hm.symm,lt_of_le_of_ne hc.2 hn⟩

theorem stopping_representation {u : ℝ≥0 → ℝ} (hu : Continuous u) (T : ℝ≥0)
    (h : hitsBy u T) :
    ∃ τ ≤ T, u τ = 0 ∧ (∀ t, hitsBy u t ↔ τ ≤ t) ∧
      (∀ t, absorb u t = u (min t τ)) := by
  let S := {s | u s = 0}
  have hc : IsClosed S := isClosed_eq hu continuous_const
  obtain ⟨s,hs,he⟩ := h
  have hS : S.Nonempty := ⟨s,he⟩
  have hl := hc.isLeast_csInf hS (OrderBot.bddBelow S)
  have hiff (t : ℝ≥0) : hitsBy u t ↔ sInf S ≤ t := by
    constructor
    · rintro ⟨j,hj,hzero⟩
      exact (hl.2 hzero).trans hj
    · exact fun hτ => ⟨_,hτ,hl.1⟩
  refine ⟨_,(hl.2 he).trans hs,hl.1,hiff,?_⟩
  intro t
  by_cases ht : sInf S ≤ t
  · rw [absorb,if_pos ((hiff t).2 ht),min_eq_right ht]; exact hl.1.symm
  · rw [absorb,if_neg (fun h => ht ((hiff t).1 h)),min_eq_left (le_of_not_ge ht)]

theorem absorb_continuous {u : ℝ≥0 → ℝ} (hu : Continuous u) : Continuous (absorb u) := by
  by_cases h : ∃ t, hitsBy u t
  · obtain ⟨T,hT⟩ := h
    obtain ⟨τ,_,_,_,he⟩ := stopping_representation hu T hT
    rw [show absorb u = fun t => u (min t τ) from funext he]
    exact hu.comp (continuous_id.min continuous_const)
  · have he : absorb u = u := funext fun t => if_neg (fun ht => h ⟨t,ht⟩)
    rwa [he]

theorem shared_characteristics (w : ℝ) :
    HasDerivAt folded ((3/4:ℝ)*(sin w)^3) w ∧
    HasDerivAt (fun z : ℝ => (3/4:ℝ)*(sin z)^3) (2 * drift (folded w)) w ∧
    ((3/4:ℝ)*(sin w)^3)^2 = variance (folded w) := by
  have hc := coordinate_profile (c:=cos w) ⟨neg_one_le_cos _,cos_le_one _⟩
  simpa only [drift,variance,folded,hc] using
    And.intro (folded_deriv w) (And.intro (folded_second w) (folded_variance w))

theorem stopped_characteristics (b : ℝ≥0 → ℝ) (t : ℝ≥0) :
    let u := fun s => folded (b s)
    drift (absorb u t) = beforeHit u t (drift (u t)) ∧
    variance (absorb u t) =
      (beforeHit u t ((3/4:ℝ)*(sin (b t))^3))^2 := by
  classical
  let u := fun s => folded (b s)
  change drift (absorb u t) = beforeHit u t (drift (u t)) ∧
    variance (absorb u t) = (beforeHit u t ((3/4:ℝ)*(sin (b t))^3))^2
  by_cases h : hitsBy u t
  · simp only [beforeHit, absorb, h, if_true, boundary_coefficients.1, boundary_coefficients.2.2.1]; norm_num
  · simpa only [beforeHit,absorb,h,if_false,u] using
      And.intro (rfl : drift (folded (b t)) = _) (shared_characteristics (b t)).2.2.symm

theorem different_boundary_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s : ℝ) (hs : 0<s) (l : ℝ≥0 → ℝ) :
    let u := fun ω t => folded (s+B t ω)
    (∀ᵐ ω ∂P, l 0 + absorb (u ω) 0 = l 0 + folded s ∧ l 0 + u ω 0 = l 0 + folded s) ∧
    (∀ᵐ ω ∂P, l 1 < l 1 + u ω 1) ∧
    0 < P {ω | l 1 + absorb (u ω) 1 = l 1} ∧
    (Continuous l → ∀ᵐ ω ∂P,
      Continuous (fun t => l t + absorb (u ω) t) ∧ Continuous (fun t => l t + u ω t)) := by
  let u := fun ω t => folded (s+B t ω)
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    have hz : (u ω) 0=folded s := by simp [u,hω]
    have he : absorb (u ω) 0 = u ω 0 := by
      by_cases h : hitsBy (u ω) 0
      · obtain ⟨t,ht,htz⟩ := h
        have heq : t=0 := le_antisymm ht bot_le
        rw [heq] at htz
        simp only [absorb, if_pos (show hitsBy (u ω) 0 from ⟨0,le_rfl,htz⟩),htz]
      · exact if_neg h
    exact ⟨congrArg _ (he.trans hz),congrArg _ hz⟩
  · filter_upwards [folded_interior_ae hB.toIsPreBrownianReal s (t:=1) one_ne_zero] with ω h
    simpa using h.1
  · apply lt_of_lt_of_le (crossing_probability hB s hs) (measure_mono ?_)
    rintro ω ⟨t,ht,htz⟩
    change l 1 + absorb (u ω) 1 = l 1
    rw [absorb,if_pos (show hitsBy (u ω) 1 from ⟨t,ht.2,htz⟩),add_zero]
  · intro hl
    filter_upwards [hB.cont] with ω hω
    have hu : Continuous (u ω) := folded_continuous.comp (continuous_const.add hω)
    exact ⟨hl.add (absorb_continuous hu),hl.add hu⟩

theorem firstZero_le {u : ℝ≥0 → ℝ} (hu : Continuous u) (t : ℝ≥0) :
    firstZero u ≤ t ↔ hitsBy u t := by
  classical
  by_cases h : ∃ s, u s=0
  · have hc : IsClosed {s | u s = 0} := isClosed_eq hu continuous_const
    have hl := hc.isLeast_csInf h (OrderBot.bddBelow _)
    simp only [firstZero,dif_pos h,WithTop.coe_le_coe]
    exact ⟨fun hi => ⟨_,hi,hl.1⟩,fun ⟨s,hs,he⟩ => (hl.2 he).trans hs⟩
  · simp only [firstZero,dif_neg h,WithTop.not_top_le_coe,false_iff]
    exact fun ⟨s,_,he⟩ => h ⟨s,he⟩

theorem firstZero_stopping {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    {X : ℝ≥0 → Ω → ℝ} (had : Adapted F X) (hc : ∀ ω, Continuous (fun s => X s ω)) :
    IsStoppingTime F (fun ω => firstZero (fun s => X s ω)) := by
  classical
  intro t
  let K := Icc (0:ℝ≥0) t
  let : Nonempty K := ⟨⟨0,le_rfl,bot_le⟩⟩
  let d := TopologicalSpace.denseSeq K
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let E := fun n k : ℕ => {ω | |X (d k).1 ω| < 1/((n:ℝ)+1)}
  have hm (n k : ℕ) : MeasurableSet[F t] (E n k) := by
    letI : MeasurableSpace Ω := F t
    have hm : Measurable (X (d k).1) := (had _).mono (F.mono (d k).2.2) le_rfl
    exact measurableSet_lt hm.abs measurable_const
  have he : {ω | firstZero (fun s => X s ω) ≤ t} = ⋂ n : ℕ, ⋃ k : ℕ, E n k := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,firstZero_le (hc ω)]
    let f := fun r : K => |X r.1 ω|
    have hcf : Continuous f := ((hc ω).comp continuous_subtype_val).abs
    constructor
    · rintro ⟨s,hs,hzero⟩ n
      have hne : (f ⁻¹' Iio (1/((n:ℝ)+1))).Nonempty := by
        refine ⟨⟨s,bot_le,hs⟩,?_⟩
        change |X s ω| < _
        change X s ω = 0 at hzero
        rw [hzero,abs_zero]; positivity
      exact hd.exists_mem_open (isOpen_Iio.preimage hcf) hne
    · intro h
      obtain ⟨s,hs,hmin⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=t)).exists_isMinOn
        (nonempty_Icc.2 bot_le) (hc ω).abs.continuousOn
      refine ⟨s,hs.2,?_⟩
      by_contra hn
      obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (abs_pos.mpr hn)
      obtain ⟨k,hk⟩ := h n
      exact (not_lt_of_ge (hmin (d k).2)) (lt_trans hk hn')
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion (hm n)

theorem same_from_interior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (l : ℝ≥0 → ℝ) :
    let u := fun ω t => folded (phase x+B t ω)
    (∀ᵐ ω ∂P, l 0 + absorb (u ω) 0 = l 0 + x ∧ l 0 + u ω 0 = l 0 + x) ∧
    (∀ᵐ ω ∂P, l 1 < l 1 + u ω 1) ∧
    0 < P {ω | l 1 + absorb (u ω) 1 = l 1} ∧
    (Continuous l → ∀ᵐ ω ∂P,
      Continuous (fun t => l t + absorb (u ω) t) ∧ Continuous (fun t => l t + u ω t)) := by
  have he := folded_right_inverse (x:=x) ⟨hx.1.le,hx.2.le⟩
  have hpos : 0 < phase x := by
    apply lt_of_le_of_ne (arccos_nonneg _) _
    intro hz
    change 0 = phase x at hz
    rw [←hz] at he
    norm_num [folded,profile] at he
    linarith [hx.1]
  simpa only [he] using different_boundary_laws hB (phase x) hpos l

theorem full :
    (∀ {l w : ℝ → ℝ} {t x dl dw : ℝ}, HasDerivAt l dl t → HasDerivAt w dw t → w t ≠ 0 →
      HasDerivAt (fun u => (x-l u)/w u) (-(dl+((x-l t)/w t)*dw)/w t) t ∧
      HasDerivAt (fun z => (z-l t)/w t) (1/w t) x) ∧
    (∀ x l w dl dw b a ft fy fyy : ℝ, 0 < w →
      (ft - fy*(dl+((x-l)/w)*dw)/w) + b*(fy/w) + a/2*(fyy/w^2) =
        ft + ((b-dl-((x-l)/w)*dw)/w)*fy + (a/w^2)/2*fyy) ∧
    (Continuous drift ∧ Continuous variance ∧ drift 0=0 ∧ drift 1=0 ∧ variance 0=0 ∧ variance 1=0 ∧
      ∀ x ∈ Ioo (0:ℝ) 1, 0 < variance x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, folded (phase x)=x) ∧
    (∀ (x : ℝ) (s t : ℝ≥0) {f : ℝ → ℝ≥0∞}, Measurable f →
      evolution (s+t) x f = evolution s x (fun y => evolution t y f)) ∧
    (∀ (f d dd : ℝ → ℝ), (∀ y, HasDerivAt f (d y) y) → (∀ y, HasDerivAt d (dd y) y) →
      Continuous dd → ∀ w : ℝ,
      Tendsto (fun t : ℝ => ((∫ z, f (folded (w+z)) ∂gaussianReal 0 t.toNNReal)-f (folded w))/t)
        (𝓝[>] 0) (𝓝 (drift (folded w)*d (folded w)+variance (folded w)/2*dd (folded w)))) ∧
    (∀ w : ℝ, HasDerivAt folded ((3/4:ℝ)*(sin w)^3) w ∧
      HasDerivAt (fun z : ℝ => (3/4:ℝ)*(sin z)^3) (2 * drift (folded w)) w ∧
      ((3/4:ℝ)*(sin w)^3)^2 = variance (folded w)) ∧
    (∀ (b : ℝ≥0 → ℝ) (t : ℝ≥0), let u := fun s => folded (b s)
      drift (absorb u t) = beforeHit u t (drift (u t)) ∧
      variance (absorb u t) = (beforeHit u t ((3/4:ℝ)*(sin (b t))^3))^2) ∧
    (∀ (u : ℝ≥0 → ℝ), Continuous u → ∀ T, hitsBy u T →
      ∃ τ ≤ T, u τ = 0 ∧ (∀ t, hitsBy u t ↔ τ ≤ t) ∧ (∀ t, absorb u t = u (min t τ))) ∧
    (∀ {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ),
      Adapted F X → (∀ ω, Continuous (fun s => X s ω)) →
      IsStoppingTime F (fun ω => firstZero (fun s => X s ω))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → ∀ x ∈ Ioo (0:ℝ) 1, ∀ (l : ℝ≥0 → ℝ),
        let u := fun ω t => folded (phase x+B t ω)
        (∀ᵐ ω ∂P, l 0 + absorb (u ω) 0 = l 0 + x ∧ l 0 + u ω 0 = l 0 + x) ∧
        (∀ᵐ ω ∂P, l 1 < l 1 + u ω 1) ∧
        0 < P {ω | l 1 + absorb (u ω) 1 = l 1} ∧
        (Continuous l → ∀ᵐ ω ∂P,
          Continuous (fun t => l t + absorb (u ω) t) ∧ Continuous (fun t => l t + u ω t))) := by
  obtain ⟨b0,b1,v0,v1⟩ := boundary_coefficients
  exact ⟨fun h₁ h₂ h₃ => freeze_space h₁ h₂ h₃,
    fun x l w dl dw b a ft fy fyy hw => transformed_generator x l w dl dw b a ft fy fyy hw.ne',
    ⟨coeff_continuous.1,coeff_continuous.2,b0,b1,v0,v1,positive_inside⟩,
    fun _ hx => folded_right_inverse hx,fun x s t _ hf => semigroup x s t hf,
    actual_generator,shared_characteristics,stopped_characteristics,
    fun _ hu => stopping_representation hu, fun F _ => firstZero_stopping F,
    fun hB _ hx => same_from_interior hB hx⟩

end OMA.S_mo_244006

theorem OMA.solution : type_of% @OMA.S_mo_244006.main := OMA.S_mo_244006.full
