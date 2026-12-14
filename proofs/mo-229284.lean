import OMAStatements.S_mo_229284

open Real Set Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace OMA.S_mo_229284

section
theorem quarter_rational (k : ℕ) : ∃ a b : ℚ,
    (a:ℝ) = sin ((k:ℝ)*(π/2)) ∧ (b:ℝ) = cos ((k:ℝ)*(π/2)) := by
  induction k with
  | zero => exact ⟨0,1,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨b,-a,?_,?_⟩
    · simpa [Nat.cast_succ,add_mul,Real.sin_add] using hb
    · simpa [Nat.cast_succ,add_mul,Real.cos_add] using congrArg Neg.neg ha

theorem no_exact_boundary (N : ℕ) :
    -(1/2 : ℝ) + 2/π * (∑ k ∈ Finset.range N, sin (((k:ℝ)+1)*(π/2))/((k:ℝ)+1)) ≠ 0 := by
  choose a b ha hb using quarter_rational
  let q : ℚ := ∑ k ∈ Finset.range N, a (k+1)/((k:ℚ)+1)
  have hq : (q:ℝ) = ∑ k ∈ Finset.range N, sin (((k:ℝ)+1)*(π/2))/((k:ℝ)+1) := by
    dsimp [q]; push_cast
    apply Finset.sum_congr rfl; intro k hk
    rw [ha]; push_cast; rfl
  rw [← hq]
  intro h
  apply irrational_pi
  refine ⟨4*q,?_⟩
  push_cast
  field_simp [Real.pi_ne_zero] at h
  linarith
end

section
def boundarySum (N : ℕ) := ∑ k ∈ Finset.range N, sin (((k:ℝ)+1)*(π/2))/((k:ℝ)+1)

def leibniz (m : ℕ) := ∑ k ∈ Finset.range m, (-1:ℝ)^k/(2*k+1)

theorem paired (m : ℕ) : boundarySum (2*m) = leibniz m ∧ boundarySum (2*m+1) = leibniz (m+1) := by
  have h₁ (k : ℕ) : sin ((((2*k:ℕ):ℝ)+1)*(π/2)) = (-1:ℝ)^k := by
    rw [show (((2*k:ℕ):ℝ)+1)*(π/2) = k*π+π/2 by push_cast; ring,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]
  have h₂ (k : ℕ) : sin ((((2*k+1:ℕ):ℝ)+1)*(π/2)) = 0 := by
    rw [show (((2*k+1:ℕ):ℝ)+1)*(π/2) = ((k+1:ℕ):ℝ)*π by push_cast; ring,Real.sin_nat_mul_pi]
  have step (k : ℕ) : boundarySum (2*k)=leibniz k → boundarySum (2*k+1)=leibniz (k+1) := by
    intro h
    unfold boundarySum leibniz at *
    simp only [Finset.sum_range_succ,h₁,h]; push_cast; rfl
  induction m with
  | zero => exact ⟨by simp [boundarySum,leibniz],step 0 (by simp [boundarySum,leibniz])⟩
  | succ m ih =>
    have h : boundarySum (2*(m+1))=leibniz (m+1) := by
      rw [show 2*(m+1)=2*m+1+1 by omega,boundarySum,Finset.sum_range_succ,h₂,zero_div,add_zero]; exact ih.2
    exact ⟨h,step _ h⟩

theorem boundary_converges : Tendsto (fun N => -(1/2:ℝ)+2/π*boundarySum N) atTop (𝓝 0) := by
  have eq (N : ℕ) : boundarySum N=leibniz ((N+1)/2) := by
    let m := N/2
    have h : N=2*m ∨ N=2*m+1 := by dsimp [m]; omega
    rcases h with hm|hm
    · rw [hm,show (2*m+1)/2=m by omega];exact (paired m).1
    · rw [hm,show (2*m+1+1)/2=m+1 by omega];exact (paired m).2
  have hc : Tendsto (fun N : ℕ => (N+1)/2) atTop atTop := by
    apply tendsto_atTop.mpr; intro b; filter_upwards [eventually_ge_atTop (2*b)] with N h; omega
  have hl : Tendsto boundarySum atTop (𝓝 (π/4)) := by
    rw [show boundarySum = fun N => leibniz ((N+1)/2) from funext eq]
    simpa [leibniz,Function.comp_def] using Real.tendsto_sum_pi_div_four.comp hc
  convert! tendsto_const_nhds.add (hl.const_mul (2/π)) using 1
  field_simp [Real.pi_ne_zero] <;> norm_num
end

section
theorem pulse_int (g : ℝ → ℝ) (hg : Continuous g) {a : ℝ} (ha : 0≤a) (ha' : a≤1) :
    (∫ u in (0:ℝ)..1, pulse a u * g u) = 2 * (∫ u in (0:ℝ)..a, g u) - ∫ u in (0:ℝ)..1, g u := by
  have eq (u : ℝ) : pulse a u * g u = 2 * (Ioc 0 a).indicator g u - g u := by
    by_cases h : u∈Ioc 0 a <;> simp [pulse,h] <;> ring
  simp_rw [eq]
  simp only [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le ha]
  have hI : IntegrableOn g (Ioc 0 1) volume := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_sub,integral_const_mul,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc le_rfl ha')]
  · exact (hI.indicator measurableSet_Ioc).const_mul _
  · exact hI

theorem pulse_mean : (∫ u in (0:ℝ)..1, pulse (1/4) u) = -(1/2:ℝ) := by
  simpa using (pulse_int (fun _ => 1) continuous_const (a:=1/4) (by norm_num) (by norm_num)).trans (by norm_num)

theorem int_cos_mode (w b : ℝ) (hw : w≠0) :
    (∫ u in (0:ℝ)..b, cos (w*u)) = sin (w*b)/w := by
  rw [intervalIntegral.integral_comp_mul_left _ hw,integral_cos];simp [smul_eq_mul,div_eq_inv_mul]

theorem quarter_coeff (k : ℕ) :
    (∫ u in (0:ℝ)..1, pulse (1/4) u * cos (2*π*((k:ℝ)+1)*u)) =
      sin (((k:ℝ)+1)*(π/2))/(π*((k:ℝ)+1)) := by
  have w : 2*π*((k:ℝ)+1) ≠ 0 := by positivity
  rw [pulse_int _ (by fun_prop) (by norm_num) (by norm_num),int_cos_mode _ _ w,int_cos_mode _ _ w]
  rw [show 2*π*((k:ℝ)+1)*(1/4) = ((k:ℝ)+1)*(π/2) by ring,
      show 2*π*((k:ℝ)+1)*1 = ((2*(k+1):ℕ):ℝ)*π by push_cast; ring,Real.sin_nat_mul_pi]
  field_simp
  <;> ring

theorem at_zero (N : ℕ) : lowPass (pulse (1/4)) N 0 = -(1/2:ℝ) + 2/π * boundarySum N := by
  simp only [lowPass,pulse_mean,mul_zero,cos_zero,sin_zero,mul_one,add_zero,quarter_coeff]
  rw [boundarySum,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end

section
theorem missed_jump : (∀ t, pulse (1/4) t ∈ ({-1,1} : Set ℝ)) ∧
    (∀ N, lowPass (pulse (1/4)) N 0 ≠ 0) ∧
    Tendsto (fun N => lowPass (pulse (1/4)) N 0) atTop (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · intro t; unfold pulse; split_ifs <;> simp
  · intro N; rw [at_zero]; exact no_exact_boundary N
  · simpa only [at_zero] using boundary_converges
end

section
def weight (x : ℝ) : ℝ := 1/(2*sin (x/2))

theorem weight_nonzero {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) : 2*sin (x/2) ≠ 0 := by
  exact mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'

theorem telescope (N : ℕ) (x : ℝ) :
    (1+2*∑ k ∈ Finset.range N, cos (((k:ℝ)+1)*x))*sin (x/2) = sin (((N:ℝ)+1/2)*x) := by
  induction N with
  | zero => simp; congr 1; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := Real.sin_sub_sin (((n:ℝ)+1+1/2)*x) (((n:ℝ)+1/2)*x)
    rw [show ((((n:ℝ)+1+1/2)*x-((n:ℝ)+1/2)*x)/2)=x/2 by ring,
        show ((((n:ℝ)+1+1/2)*x+((n:ℝ)+1/2)*x)/2)=((n:ℝ)+1)*x by ring] at h
    linarith only [ih,h]

theorem harmonics_deriv (N : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    HasDerivAt (fun t => harmonics N t+t/2)
      (weight x * sin (((N:ℝ)+1/2)*x)) x := by
  have hk (k : ℕ) : HasDerivAt (fun t : ℝ => sin (((k:ℝ)+1)*t)/((k:ℝ)+1))
      (cos (((k:ℝ)+1)*x)) x := by
    convert! (((hasDerivAt_id x).const_mul ((k:ℝ)+1)).sin.div_const ((k:ℝ)+1)) using 1 <;>
      simp [show (k:ℝ)+1 ≠ 0 by positivity]
  have h := (HasDerivAt.fun_sum (u:=Finset.range N) (fun k _ => hk k)).add ((hasDerivAt_id x).div_const 2)
  convert! h using 1
  rw [← telescope,weight]
  have hs : sin (x/2) ≠ 0 := right_ne_zero_of_mul (weight_nonzero hx)
  field_simp [hs] <;> ring

theorem harmonics_pi (N : ℕ) : harmonics N π = 0 := by
  unfold harmonics
  apply Finset.sum_eq_zero; intro k _
  rw [← Nat.cast_succ, Real.sin_nat_mul_pi,zero_div]

theorem error_integral (N : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) :
    harmonics N t - (π-t)/2 =
      ∫ u in π..t, weight u * sin (((N:ℝ)+1/2)*u) := by
  have hπ : π ∈ Ioo 0 (2*π) := ⟨pi_pos,by linarith [pi_pos]⟩
  have sub : uIcc π t ⊆ Ioo 0 (2*π) := (ordConnected_Ioo).uIcc_subset hπ ht
  have hw : ContinuousOn weight (uIcc π t) :=
    continuousOn_const.div (by fun_prop) (fun x hx => weight_nonzero (sub hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => harmonics_deriv N (sub hx))
    (hw.mul (by fun_prop) |>.intervalIntegrable),harmonics_pi]
  ring
end

section
def weightSlope (x : ℝ) := -cos (x/2)/(2*sin (x/2))^2

theorem weight_deriv {x : ℝ} (h : x ∈ Ioo 0 (2*π)) : HasDerivAt weight (weightSlope x) x := by
  unfold weight weightSlope
  convert! (hasDerivAt_const x (1:ℝ)).div ((((hasDerivAt_id x).div_const 2).sin).const_mul 2) (weight_nonzero h) using 1 <;> simp only [id_eq] <;> ring

theorem uniform_error {l r : ℝ} (hl : 0 < l) (hr : r < 2*π) (hp : π ∈ Icc l r) :
    ∃ C : ℝ, ∀ N : ℕ, ∀ t ∈ Icc l r,
      |harmonics N t-(π-t)/2| ≤ C / ((N:ℝ)+1/2) := by
  have hinside : Icc l r ⊆ Ioo 0 (2*π) := fun t ht => ⟨lt_of_lt_of_le hl ht.1, lt_of_le_of_lt ht.2 hr⟩
  have hw : ContinuousOn weight (Icc l r) := continuousOn_const.div (by fun_prop) (fun t ht => weight_nonzero (hinside ht))
  have hd : ContinuousOn weightSlope (Icc l r) := (by fun_prop : ContinuousOn (fun t : ℝ => -cos (t/2)) (Icc l r)).div
    (by fun_prop) (fun t ht => pow_ne_zero _ (weight_nonzero (hinside ht)))
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hw.abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hd.abs
  have hm (t : ℝ) (ht : t ∈ Icc l r) : |weight t| ≤ A := hA ⟨t,ht,rfl⟩
  have hn (t : ℝ) (ht : t ∈ Icc l r) : |weightSlope t| ≤ B := hB ⟨t,ht,rfl⟩
  have B0 := (abs_nonneg _).trans (hn π hp)
  refine ⟨2*A+B*(r-l),?_⟩
  intro N t ht
  let k : ℝ := (N:ℝ)+1/2
  have hk : 0<k := by dsimp [k]; positivity
  have sub : uIcc π t ⊆ Icc l r := Set.uIcc_subset_Icc hp ht
  have hprim (u : ℝ) : HasDerivAt (fun v : ℝ => -cos (k*v)) (k*sin (k*u)) u := by
    convert! (((hasDerivAt_id u).const_mul k).cos.neg) using 1 <;> simp only [id_eq] <;> ring
  have hpint := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun u hu => weight_deriv (hinside (sub hu)))
    (fun u (_ : u ∈ uIcc π t) => hprim u) ((hd.mono sub).intervalIntegrable)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hmul : k*(∫ u in π..t, weight u * sin (k*u)) =
      weight t * -cos (k*t) - weight π * -cos (k*π) - ∫ u in π..t, weightSlope u * -cos (k*u) := by
    rw [← hpint, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _; ring
  have hprod (a v : ℝ) : |a * -cos v| ≤ |a| := by
    rw [abs_mul,abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint : |∫ u in π..t, weightSlope u * -cos (k*u)| ≤ B*|t-π| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu; exact (hprod _ _).trans (hn u (sub (uIoc_subset_uIcc hu)))
  have hlen : |t-π| ≤ r-l := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hp.1,hp.2]
  rw [error_integral N (hinside ht),le_div_iff₀ hk,mul_comm,← abs_of_pos hk,← abs_mul,hmul]
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hint).trans (by
    linarith [(hprod (weight t) (k*t)).trans (hm t ht),
      (hprod (weight π) (k*π)).trans (hm π hp),mul_le_mul_of_nonneg_left hlen B0]))

theorem saw_converges {t : ℝ} (ht : t ∈ Ioo 0 (2*π)) :
    Tendsto (fun N => harmonics N t) atTop (𝓝 ((π-t)/2)) := by
  obtain ⟨C,h⟩ := uniform_error (l:=min π t) (r:=max π t)
    (lt_min pi_pos ht.1) (max_lt (by linarith [pi_pos]) ht.2) ⟨min_le_left ..,le_max_left ..⟩
  have hlim : Tendsto (fun n : ℕ => C / ((n:ℝ)+1/2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1/2:ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => h n t ⟨min_le_right ..,le_max_right ..⟩) hlim
end

section
theorem int_sin_mode (w b : ℝ) (hw : w≠0) :
    (∫ u in (0:ℝ)..b, sin (w*u)) = (1-cos (w*b))/w := by
  rw [intervalIntegral.integral_comp_mul_left _ hw,integral_sin];simp [smul_eq_mul,div_eq_inv_mul,mul_comm]

theorem pulse_mode {a : ℝ} (ha : a ∈ Icc 0 1) (k : ℕ) (t : ℝ) :
    (∫ u in (0:ℝ)..1, pulse a u * cos (2*π*((k:ℝ)+1)*u)) * cos (2*π*((k:ℝ)+1)*t) +
    (∫ u in (0:ℝ)..1, pulse a u * sin (2*π*((k:ℝ)+1)*u)) * sin (2*π*((k:ℝ)+1)*t) =
    (sin (((k:ℝ)+1)*(2*π*t))/((k:ℝ)+1) -
    sin (((k:ℝ)+1)*(2*π*(t-a)))/((k:ℝ)+1))/π := by
  let w : ℝ := 2*π*((k:ℝ)+1)
  have hw : w≠0 := by dsimp [w]; positivity
  change (∫ u in (0:ℝ)..1, pulse a u * cos (w*u))*cos (w*t) +
    (∫ u in (0:ℝ)..1, pulse a u * sin (w*u))*sin (w*t) = _
  rw [pulse_int _ (by fun_prop) ha.1 ha.2,pulse_int _ (by fun_prop) ha.1 ha.2,
    int_cos_mode _ _ hw,int_cos_mode _ _ hw,int_sin_mode _ _ hw,int_sin_mode _ _ hw,mul_one]
  have hsa : sin w=0 := by dsimp [w]; rw [show 2*π*((k:ℝ)+1)=((2*(k+1):ℕ):ℝ)*π by push_cast; ring,Real.sin_nat_mul_pi]
  have hca : cos w=1 := by dsimp [w]; rw [show 2*π*((k:ℝ)+1)=((k+1:ℕ):ℝ)*(2*π) by push_cast;ring,Real.cos_nat_mul_two_pi]
  rw [hsa,hca,show ((k:ℝ)+1)*(2*π*t)=w*t by dsimp [w];ring,
    show ((k:ℝ)+1)*(2*π*(t-a))=w*t-w*a by dsimp [w];ring,Real.sin_sub]
  dsimp [w]
  field_simp [pi_ne_zero,show (k:ℝ)+1 ≠ 0 by positivity] <;> ring

theorem pulse_formula {a : ℝ} (ha : a ∈ Icc 0 1) (N : ℕ) (t : ℝ) :
    lowPass (pulse a) N t = 2*a-1 + 2/π *
    (harmonics N (2*π*t)-harmonics N (2*π*(t-a))) := by
  have hm : (∫ u in (0:ℝ)..1, pulse a u) = 2*a-1 := by
    simpa using (pulse_int (fun _ => 1) continuous_const ha.1 ha.2)
  simp only [lowPass,hm,pulse_mode ha,harmonics,← Finset.sum_div,Finset.sum_sub_distrib]
  ring

theorem harmonics_neg (N : ℕ) (t : ℝ) : harmonics N (-t) = -harmonics N t := by
  simp [harmonics,mul_neg,neg_div,Finset.sum_neg_distrib]

theorem pulse_center {a : ℝ} (ha : a ∈ Icc 0 1) (N : ℕ) :
    lowPass (pulse a) N (a/2) = 2*a-1+4/π*harmonics N (π*a) := by
  rw [pulse_formula ha,show 2*π*(a/2)=π*a by ring,
    show 2*π*(a/2-a)=-(π*a) by ring,harmonics_neg]; ring

theorem center_limit {a : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun N => lowPass (pulse a) N (a/2)) atTop (𝓝 1) := by
  simp_rw [pulse_center (Ioo_subset_Icc_self ha)]
  have h := saw_converges (t:=π*a) ⟨mul_pos pi_pos ha.1,by nlinarith [mul_lt_mul_of_pos_left ha.2 pi_pos,pi_pos]⟩
  convert! (tendsto_const_nhds (x:=2*a-1)).add (h.const_mul (4/π)) using 1
  field_simp [pi_ne_zero] <;> ring

theorem extra_zero (N : ℕ) : ∃ a ∈ Ioo (0:ℝ) 1,
    lowPass (pulse a) N (a/2)=0 ∧ Tendsto (fun n => lowPass (pulse a) n (a/2)) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun a => 2*a-1+4/π*harmonics N (π*a)
  have hg : Continuous g := by unfold g harmonics; fun_prop
  have h0 : g 0 = -1 := by simp [g,harmonics]
  have h1 : g 1 = 1 := by simp [g,harmonics_pi];ring
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hg.continuousOn
    (show (0:ℝ) ∈ Icc (g 0) (g 1) by rw [h0,h1]; constructor <;> norm_num)
  have hi : a ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith),lt_of_le_of_ne ha.2 (by rintro rfl;linarith)⟩
  exact ⟨a,hi,(pulse_center ha N).trans he,center_limit hi⟩
end

section
theorem pulse_integrable (a : ℝ) : IntervalIntegrable (pulse a) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) volume := continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq : pulse a = fun x => 2*(Ioc 0 a).indicator (fun _ => (1:ℝ)) x-1 := by
    funext x; by_cases hx : x∈Ioc 0 a <;> norm_num [pulse,hx]
  rw [eq]; exact ((h.indicator measurableSet_Ioc).const_mul 2).sub h

theorem wave_integrable (s : List (ℝ × ℝ)) : IntervalIntegrable (wave s) volume 0 1 := by
  induction s with
  | nil => exact intervalIntegrable_const
  | cons e s ih => exact (ih.add (pulse_integrable e.2)).sub (pulse_integrable e.1)

theorem filter_linearity {f g h : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) (N : ℕ) (t : ℝ) :
    lowPass (fun u => f u + g u - h u) N t = lowPass f N t + lowPass g N t - lowPass h N t := by
  have lin (p : ℝ → ℝ) (hp : Continuous p) :
      (∫ u in (0:ℝ)..1, (f u+g u-h u)*p u) =
      (∫ u in (0:ℝ)..1, f u*p u)+(∫ u in (0:ℝ)..1, g u*p u)-(∫ u in (0:ℝ)..1, h u*p u) := by
    simp_rw [sub_mul,add_mul]
    rw [intervalIntegral.integral_sub ((hf.mul_continuousOn hp.continuousOn).add (hg.mul_continuousOn hp.continuousOn))
      (hh.mul_continuousOn hp.continuousOn),intervalIntegral.integral_add (hf.mul_continuousOn hp.continuousOn) (hg.mul_continuousOn hp.continuousOn)]
  unfold lowPass
  rw [intervalIntegral.integral_sub (hf.add hg) hh,intervalIntegral.integral_add hf hg]
  have co (w : ℝ) := lin (fun u => cos (w*u)) (by fun_prop)
  have si (w : ℝ) := lin (fun u => sin (w*u)) (by fun_prop)
  simp_rw [co,si]
  simp only [sub_mul,add_mul]
  have rearr (a b c d e f : ℝ) : (a+b-c)+(d+e-f) = (a+d)+(b+e)-(c+f) := by ring
  simp_rw [rearr,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem base_filter (N : ℕ) (t : ℝ) : lowPass (fun _ => -1) N t = -1 := by
  have eq : (fun _ => (-1:ℝ)) = pulse 0 := by funext x; simp [pulse]
  rw [eq,pulse_formula (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)]
  simp

theorem wave_formula (s : List (ℝ × ℝ)) (hs : ∀ e ∈ s, e.1 ∈ Icc 0 1 ∧ e.2 ∈ Icc 0 1) (N : ℕ) (t : ℝ) :
    lowPass (wave s) N t = -1 + (s.map (contribution N t)).sum := by
  induction s with
  | nil => simpa [wave] using base_filter N t
  | cons e s ih =>
    obtain ⟨ha,hb⟩ := hs e (by simp)
    change lowPass (fun u => wave s u + pulse e.2 u-pulse e.1 u) N t = _
    rw [filter_linearity (wave_integrable s) (pulse_integrable _) (pulse_integrable _),
      ih (fun v hv => hs v (by simp [hv])),pulse_formula hb,pulse_formula ha]
    simp [contribution];ring
end

section
def sawValue (d : ℝ) := if 0<d then (π-2*π*d)/2 else if d<0 then (-π-2*π*d)/2 else 0

def middle (t : ℝ) (e : ℝ × ℝ) : ℝ :=
  if t=e.1 ∨ t=e.2 then 1 else if e.1<t ∧ t<e.2 then 2 else 0

def midpoint (s : List (ℝ × ℝ)) (t : ℝ) : ℝ := -1 + (s.map (middle t)).sum

theorem saw_tracks {u : ℕ → ℝ} {x : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) (hx : x ∈ Ioo 0 (2*π)) :
    Tendsto (fun j => harmonics (n j) (u j)) atTop (𝓝 ((π-x)/2)) := by
  let l := min π (x/2)
  let r := max π ((2*π+x)/2)
  have hl : 0<l := lt_min pi_pos (by linarith [hx.1])
  have hr : r<2*π := max_lt (by linarith [pi_pos]) (by linarith [hx.2])
  obtain ⟨C,h⟩ := uniform_error hl hr ⟨min_le_left ..,le_max_left ..⟩
  have hL : l<x := lt_of_le_of_lt (min_le_right ..) (by linarith [hx.1])
  have hR : x<r := lt_of_lt_of_le (by linarith [hx.2] : x<(2*π+x)/2) (le_max_right ..)
  have hb : ∀ᶠ j in atTop, u j ∈ Icc l r := by
    filter_upwards [hu.eventually_const_lt hL,hu.eventually_lt_const hR] with j h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  have hz : Tendsto (fun j => C/((n j:ℝ)+1/2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (tendsto_natCast_atTop_atTop.comp hn).atTop_add (tendsto_const_nhds (x:=(1/2:ℝ)))
  have he : Tendsto (fun j => harmonics (n j) (u j)-(π-u j)/2) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero] using
      (squeeze_zero' (Eventually.of_forall (fun j => abs_nonneg (harmonics (n j) (u j)-(π-u j)/2)))
        (hb.mono (fun j hj => h _ _ hj)) hz)
  simpa only [zero_add,sub_add_cancel] using he.add (((tendsto_const_nhds (x:=π)).sub hu).div_const 2)

theorem scaled_tracks {d : ℝ} (hd : d ∈ Ioo (-1:ℝ) 1) (hd0 : d≠0)
    {u : ℕ → ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun j => harmonics (n j) (2*π*u j)) atTop (𝓝 (sawValue d)) := by
  rcases lt_or_gt_of_ne hd0 with h|h
  · have z := saw_tracks hn ((hu.const_mul (2*π)).neg)
      (show -(2*π*d) ∈ Ioo 0 (2*π) from ⟨by nlinarith [mul_neg_of_pos_of_neg pi_pos h],
        by nlinarith [mul_lt_mul_of_pos_left hd.1 pi_pos]⟩)
    simp_rw [harmonics_neg] at z
    convert! z.neg using 1 <;> simp [sawValue,h,h.not_gt] <;> ring
  · simpa [sawValue,h] using saw_tracks hn (hu.const_mul (2*π))
      (show 2*π*d ∈ Ioo 0 (2*π) from ⟨by positivity,by nlinarith [mul_lt_mul_of_pos_left hd.2 pi_pos]⟩)

theorem scaled_limit {d : ℝ} (hd : d ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j => harmonics j (2*π*d)) atTop (𝓝 (sawValue d)) := by
  by_cases h : d=0
  · simp [h,harmonics,sawValue]
  · exact scaled_tracks hd h tendsto_id tendsto_const_nhds

theorem edge_value {a b t : ℝ} (hab : a<b) :
    2*(b-a)+2/π*(sawValue (t-a)-sawValue (t-b)) = middle t (a,b) := by
  by_cases h₁ : t=a
  · subst t
    simp [sawValue,middle,show ¬0<a-b by linarith,show a-b<0 by linarith]
    field_simp [pi_ne_zero] <;> ring
  by_cases h₂ : t=b
  · subst t
    simp [sawValue,middle,show 0<b-a by linarith]
    field_simp [pi_ne_zero] <;> ring
  unfold sawValue middle
  simp only [h₁,h₂,false_or,if_false]
  split_ifs <;> first | (exfalso; grind) | (field_simp [pi_ne_zero] <;> ring)

theorem proper_closed {s : List (ℝ × ℝ)} (hs : proper s) :
    ∀ e ∈ s, e.1 ∈ Icc 0 1 ∧ e.2 ∈ Icc 0 1 := by
  intro e he; obtain ⟨a,b,c⟩ := hs e he; exact ⟨⟨a.le,(b.trans c).le⟩,⟨(a.trans b).le,c.le⟩⟩

theorem wave_limit (s : List (ℝ × ℝ)) (hs : proper s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun N => lowPass (wave s) N t) atTop (𝓝 (midpoint s t)) := by
  simp_rw [wave_formula s (proper_closed hs)]; unfold midpoint
  apply tendsto_const_nhds.add
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨a,b,c⟩ := hs e (by simp)
    have ha := scaled_limit (d:=t-e.1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hb := scaled_limit (d:=t-e.2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := (tendsto_const_nhds (x:=2*(e.2-e.1))).add ((ha.sub hb).const_mul (2/π))
    rw [edge_value b] at he
    exact he.add (ih (fun j hj => hs j (by simp [hj])))
end

section
theorem profile_sum (s : List (ℝ × ℝ)) (hs : proper s) (hd : separated s) (t : ℝ) :
    (s.map (middle t)).sum = if ends s t then 1 else if inside s t then 2 else 0 := by
  classical
  induction s with
  | nil => simp [ends,inside]
  | cons e s ih =>
    obtain ⟨hpair,hrest⟩ := List.pairwise_cons.mp hd
    have hs' : proper s := fun v hv => hs v (List.mem_cons_of_mem _ hv)
    have hh := ih hs' hrest
    obtain ⟨a,b,c⟩ := hs e (by simp)
    have hed : ends (e::s) t ↔ (t=e.1 ∨ t=e.2) ∨ ends s t := by simp [ends]
    have hin : inside (e::s) t ↔ (e.1<t ∧ t<e.2) ∨ inside s t := by simp [inside]
    simp only [List.map_cons,List.sum_cons,hh,hed,hin,middle]
    by_cases hx : t∈Icc e.1 e.2
    · have hn₁ : ¬ends s t := by
        rintro ⟨v,hv,h⟩; obtain ⟨_,hv',_⟩ := hs' v hv
        rcases hpair v hv with h'|h' <;> rcases h with h|h <;> linarith [hx.1,hx.2]
      have hn₂ : ¬inside s t := by
        rintro ⟨v,hv,h₁,h₂⟩
        rcases hpair v hv with h'|h' <;> linarith [hx.1,hx.2]
      simp [hn₁,hn₂]
    · have hn₁ : ¬ (t=e.1 ∨ t=e.2) := by rintro (rfl|rfl) <;> exact hx (by constructor <;> linarith)
      have hn₂ : ¬ (e.1<t ∧ t<e.2) := fun h => hx ⟨h.1.le,h.2.le⟩
      simp [hn₁,hn₂]

theorem midpoint_profile (s : List (ℝ × ℝ)) (hs : proper s) (hd : separated s) (t : ℝ) :
    midpoint s t = if ends s t then 0 else if inside s t then 1 else -1 := by
  classical
  rw [midpoint,profile_sum s hs hd]; split_ifs <;> norm_num

theorem wave_tracks (s : List (ℝ × ℝ)) (hs : proper s) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hreg : ¬ ends s t) {u : ℕ → ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun j => lowPass (wave s) (n j) (u j)) atTop (𝓝 (midpoint s t)) := by
  simp_rw [wave_formula s (proper_closed hs)]; unfold midpoint
  apply tendsto_const_nhds.add
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨a,b,c⟩ := hs e (by simp)
    have hx : t-e.1 ≠ 0 := fun h => hreg ⟨e,by simp,Or.inl (sub_eq_zero.mp h)⟩
    have hy : t-e.2 ≠ 0 := fun h => hreg ⟨e,by simp,Or.inr (sub_eq_zero.mp h)⟩
    have ha := scaled_tracks (d:=t-e.1) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hx hn (hu.sub_const e.1)
    have hb := scaled_tracks (d:=t-e.2) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hy hn (hu.sub_const e.2)
    have he := (tendsto_const_nhds (x:=2*(e.2-e.1))).add ((ha.sub hb).const_mul (2/π))
    rw [edge_value b] at he
    refine he.add (ih (fun j hj => hs j (by simp [hj])) ?_)
    rintro ⟨v,hv,h⟩; exact hreg ⟨v,List.mem_cons_of_mem _ hv,h⟩

theorem cluster_zero (s : List (ℝ × ℝ)) (hs : proper s) (hd : separated s)
    {u : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ} (ht : t ∈ Icc 0 1) (hn : Tendsto n atTop atTop)
    (hu : Tendsto u atTop (𝓝 t)) (hz : ∀ᶠ j in atTop, lowPass (wave s) (n j) (u j)=0) : ends s t := by
  by_contra h
  have h₁ := wave_tracks s hs ht h hn hu
  have h₂ : Tendsto (fun j => lowPass (wave s) (n j) (u j)) atTop (𝓝 0) := tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  have he := tendsto_nhds_unique h₁ h₂
  rw [midpoint_profile s hs hd,if_neg h] at he; split_ifs at he <;> norm_num at he

theorem lowPass_cont (f : ℝ → ℝ) (N : ℕ) : Continuous (lowPass f N) := by
  unfold lowPass; fun_prop

theorem eventual_bracket (s : List (ℝ × ℝ)) (hs : proper s) {u v : ℝ} (hu : u ∈ Icc 0 1)
    (hv : v ∈ Icc 0 1) (h : midpoint s u<0 ∧ 0 < midpoint s v) :
    ∀ᶠ N in atTop, ∃ z ∈ uIcc u v, lowPass (wave s) N z=0 := by
  filter_upwards [(wave_limit s hs hu).eventually_lt_const h.1,(wave_limit s hs hv).eventually_const_lt h.2] with N h₁ h₂
  exact intermediate_value_uIcc (lowPass_cont _ N).continuousOn (Set.Icc_subset_uIcc ⟨h₁.le,h₂.le⟩)
end

section
theorem apart {s : List (ℝ × ℝ)} (hd : separated s) {e f : ℝ × ℝ} (he : e∈s) (hf : f∈s) (hne : e≠f) :
    e.2<f.1 ∨ f.2<e.1 := by
  induction s with
  | nil => simp at he
  | cons v s ih =>
    obtain ⟨h,hd'⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp he with hev|he'
    · subst e
      rcases List.mem_cons.mp hf with hfv|hf'
      · exact False.elim (hne hfv.symm)
      · exact h _ hf'
    · rcases List.mem_cons.mp hf with hfv|hf'
      · subst f
        exact (h _ he').symm
      · exact ih hd' he' hf'

theorem near_edge_profile {s : List (ℝ × ℝ)} (hs : proper s) (hd : separated s)
    {e : ℝ × ℝ} (he : e∈s) {t : ℝ} (ht : t∈Icc e.1 e.2) :
    ∀ᶠ x in 𝓝 t, midpoint s x = if x=e.1 ∨ x=e.2 then 0 else if e.1<x ∧ x<e.2 then 1 else -1 := by
  have hnear : ∀ᶠ x in 𝓝 t, ∀ v ∈ s.toFinset, v≠e → x∉Icc v.1 v.2 := by
    apply (eventually_all_finset _).mpr
    intro v hv
    by_cases h : v=e
    · simp [h]
    · rcases apart hd he (List.mem_toFinset.mp hv) (Ne.symm h) with h'|h'
      · filter_upwards [gt_mem_nhds (ht.2.trans_lt h')] with x hx
        exact fun _ hi => (not_lt_of_ge hi.1) hx
      · filter_upwards [lt_mem_nhds (h'.trans_le ht.1)] with x hx
        exact fun _ hi => (not_lt_of_ge hi.2) hx
  filter_upwards [hnear] with x hx
  have h₁ : ends s x ↔ x=e.1 ∨ x=e.2 := by
    refine ⟨?_,fun h => ⟨e,he,h⟩⟩
    rintro ⟨v,hv,h⟩
    by_cases eq : v=e
    · simpa [eq] using h
    · obtain ⟨_,h',_⟩ := hs v hv
      exact False.elim (hx v (List.mem_toFinset.mpr hv) eq (by rcases h with rfl|rfl <;> constructor <;> linarith))
  have h₂ : inside s x ↔ e.1<x ∧ x<e.2 := by
    refine ⟨?_,fun h => ⟨e,he,h⟩⟩
    rintro ⟨v,hv,h₁,h₂⟩
    by_cases eq : v=e
    · simpa [eq] using And.intro h₁ h₂
    · exact False.elim (hx v (List.mem_toFinset.mpr hv) eq ⟨h₁.le,h₂.le⟩)
  simp only [midpoint_profile s hs hd,h₁,h₂]

theorem every_jump (s : List (ℝ × ℝ)) (hs : proper s) (hd : separated s) {t ε : ℝ}
    (ht : ends s t) (hε : 0<ε) :
    ∀ᶠ N in atTop, ∃ z ∈ Icc (0:ℝ) 1, |z-t|<ε ∧ lowPass (wave s) N z=0 := by
  obtain ⟨e,he,hte⟩ := ht
  obtain ⟨a,b,c⟩ := hs e he
  have hmem : t ∈ Icc e.1 e.2 := by rcases hte with rfl|rfl <;> constructor <;> linarith
  obtain ⟨d,hd0,hd'⟩ := Metric.eventually_nhds_iff.mp (near_edge_profile hs hd he hmem)
  have ht0 : 0<t := a.trans_le hmem.1
  have ht1 : t<1 := hmem.2.trans_lt c
  let r := min (min ε d) (min t (min (1-t) (e.2-e.1))) / 2
  have hm : 0 < min (min ε d) (min t (min (1-t) (e.2-e.1))) :=
    lt_min (lt_min hε hd0) (lt_min ht0 (lt_min (by linarith) (by linarith)))
  have bounds : 0<r ∧ r<ε ∧ r<d ∧ r<t ∧ r<1-t ∧ r<e.2-e.1 := by
    have h' : r < min (min ε d) (min t (min (1-t) (e.2-e.1))) := by dsimp [r]; linarith
    simp only [lt_min_iff] at h'
    exact ⟨by dsimp [r];linarith,h'.1.1,h'.1.2,h'.2.1,h'.2.2.1,h'.2.2.2⟩
  obtain ⟨r0,rε,rd,rt,r1,rw⟩ := bounds
  have hl := hd' (y:=t-r) (by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos r0];exact rd)
  have hr := hd' (y:=t+r) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos r0];exact rd)
  have Hl : t-r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have Hr : t+r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have H : ∀ᶠ N in atTop, ∃ z ∈ Icc (t-r) (t+r), lowPass (wave s) N z=0 := by
    rcases hte with h|h
    · have p : midpoint s (t-r)<0 ∧ 0 < midpoint s (t+r) := by
        rw [hl,hr]; split_ifs <;> grind
      simpa [uIcc_of_le (show t-r≤t+r by linarith)] using eventual_bracket s hs Hl Hr p
    · have p : midpoint s (t+r)<0 ∧ 0 < midpoint s (t-r) := by
        rw [hl,hr]; split_ifs <;> grind
      simpa [uIcc_comm (t+r) (t-r),uIcc_of_le (show t-r≤t+r by linarith)] using eventual_bracket s hs Hr Hl p
  filter_upwards [H] with N hn
  obtain ⟨z,hz,heq⟩ := hn
  exact ⟨z,⟨Hl.1.trans hz.1,hz.2.trans Hr.2⟩,abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,heq⟩
end

section
theorem wave_profile (s : List (ℝ × ℝ)) (hs : proper s) (hd : separated s) (t : ℝ) :
    wave s t = if ∃ e ∈ s, t∈Ioc e.1 e.2 then 1 else -1 := by
  induction s with
  | nil => simp [wave]
  | cons e s ih =>
    obtain ⟨hpair,hrest⟩ := List.pairwise_cons.mp hd
    obtain ⟨ha,hab,hb⟩ := hs e (by simp)
    have he : pulse e.2 t - pulse e.1 t = (if t∈Ioc e.1 e.2 then 2 else 0) := by
      simp only [pulse,mem_Ioc];split_ifs <;> grind
    change wave s t+pulse e.2 t-pulse e.1 t=_
    rw [add_sub_assoc,he,ih (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hrest]
    have hcons : (∃ v ∈ e::s, t∈Ioc v.1 v.2) ↔ t∈Ioc e.1 e.2 ∨ ∃ v ∈ s, t∈Ioc v.1 v.2 := by simp
    simp only [hcons]
    by_cases h : t∈Ioc e.1 e.2
    · have no : ¬∃ v ∈ s, t∈Ioc v.1 v.2 := by
        rintro ⟨v,hv,hx⟩
        rcases hpair v hv with h'|h' <;> linarith [h.1,h.2,hx.1,hx.2]
      rw [if_neg no,if_pos h,if_pos (Or.inl h : t∈Ioc e.1 e.2 ∨ ∃ v ∈ s, t∈Ioc v.1 v.2)];norm_num
    · simp [h]

theorem pulse_converges_everywhere {a : ℝ} (ha : a ∈ Ioo 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ v : ℝ, Tendsto (fun N => lowPass (pulse a) N t) atTop (𝓝 v) := by
  have hb := scaled_limit (d:=t-a) ⟨by linarith [ht.1,ha.2],by linarith [ht.2,ha.1]⟩
  have h : ∃ u : ℝ, Tendsto (fun N => harmonics N (2*π*t)) atTop (𝓝 u) := by
    by_cases ht1 : t=1
    · subst t
      have hzero (N : ℕ) : harmonics N (2*π*1)=0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [mul_one,show ((k:ℝ)+1)*(2*π)=((2*(k+1):ℕ):ℝ)*π by push_cast; ring,Real.sin_nat_mul_pi,zero_div]
      exact ⟨0,by simp only [hzero];exact tendsto_const_nhds⟩
    · exact ⟨_,scaled_limit ⟨by linarith [ht.1],lt_of_le_of_ne ht.2 ht1⟩⟩
  obtain ⟨u,hu⟩ := h
  refine ⟨2*a-1+2/π*(u-sawValue (t-a)),?_⟩
  simp_rw [pulse_formula (Ioo_subset_Icc_self ha)]
  exact (tendsto_const_nhds (x:=2*a-1)).add ((hu.sub hb).const_mul (2/π))

theorem full :
    (∀ (s : List (ℝ × ℝ)), (∀ e ∈ s, e.1 ∈ Icc (0:ℝ) 1 ∧ e.2 ∈ Icc (0:ℝ) 1) →
      ∀ (N : ℕ) (t : ℝ), lowPass (wave s) N t = -1 + (s.map (contribution N t)).sum) ∧
    (∀ (s : List (ℝ × ℝ)), proper s → separated s →
      (∀ t, wave s t = if ∃ e ∈ s, t∈Ioc e.1 e.2 then 1 else -1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun N => lowPass (wave s) N t) atTop
        (𝓝 (if ends s t then 0 else if inside s t then 1 else -1))) ∧
      (∀ {u : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ}, t∈Icc (0:ℝ) 1 →
        Tendsto n atTop atTop → Tendsto u atTop (𝓝 t) →
        (∀ᶠ j in atTop, lowPass (wave s) (n j) (u j)=0) → ends s t) ∧
      (∀ {t ε : ℝ}, ends s t → 0<ε → ∀ᶠ N in atTop,
        ∃ z ∈ Icc (0:ℝ) 1, |z-t|<ε ∧ lowPass (wave s) N z=0)) ∧
    (∀ a ∈ Ioo (0:ℝ) 1, (∀ t, pulse a t ∈ ({-1,1} : Set ℝ)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∃ v : ℝ, Tendsto (fun N => lowPass (pulse a) N t) atTop (𝓝 v))) ∧
    ((∀ N, lowPass (pulse (1/4)) N 0 ≠ 0) ∧
      Tendsto (fun N => lowPass (pulse (1/4)) N 0) atTop (𝓝 0)) ∧
    (∀ N, ∃ a ∈ Ioo (0:ℝ) 1, lowPass (pulse a) N (a/2)=0 ∧
      Tendsto (fun n => lowPass (pulse a) n (a/2)) atTop (𝓝 1)) := by
  refine ⟨wave_formula,?_,?_,missed_jump.2,extra_zero⟩
  · intro s hs hd
    refine ⟨wave_profile s hs hd,?_,fun ht hn hu hz => cluster_zero s hs hd ht hn hu hz,
      fun ht hε => every_jump s hs hd ht hε⟩
    intro t ht
    simpa only [midpoint_profile s hs hd] using wave_limit s hs ht
  · intro a ha
    refine ⟨?_,fun _ ht => pulse_converges_everywhere ha ht⟩
    intro t; unfold pulse;split_ifs <;> simp
end

end OMA.S_mo_229284

theorem OMA.solution : type_of% @OMA.S_mo_229284.main := by
  exact OMA.S_mo_229284.full
