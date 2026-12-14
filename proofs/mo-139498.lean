import OMAStatements.S_mo_139498

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace OMA.S_mo_139498

theorem positive {s : ℝ} (h : 0<s) : 0 < cross s ∧ cross s < diag s ∧ 0 < amp s := by
  have hs := Real.sinh_pos_iff.mpr h
  have hc := Real.one_lt_cosh.mpr h.ne'
  refine ⟨div_pos Real.pi_pos hs,?_,?_⟩
  · unfold cross diag
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hs]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hc)]
  · exact Real.sqrt_pos.2 (sub_pos.2 ((one_lt_div hs).2 (Real.sinh_lt_cosh s)))

theorem quad_lower {s : ℝ} (h : 0<s) (x y : ℝ) :
    (diag s-cross s)*(x^2+y^2) ≤ quad s x y := by
  have hb := (positive h).1
  unfold quad
  nlinarith [mul_nonneg hb.le (sq_nonneg (x-y))]

theorem box_lower {s : ℝ} (hs : 0<s) (x : ℝ) :
    2*amp s*Real.exp ((diag s-cross s)*x^2) ≤ ‖boxOutput s x‖ := by
  obtain ⟨_,hd,ha⟩ := positive hs
  let E := Real.exp ((diag s-cross s)*x^2)
  have hfun (y : ℝ) : E ≤ Real.exp (quad s x y) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (diag s-cross s)*(x^2+y^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg y)]
      _ ≤ _ := quad_lower hs x y
  have hi := intervalIntegral.integral_mono (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
    (intervalIntegrable_const (c:=E)) ((show Continuous (fun y => Real.exp (quad s x y)) by unfold quad; fun_prop).intervalIntegrable _ _) hfun
  simp only [intervalIntegral.integral_const,sub_neg_eq_add,one_add_one_eq_two,smul_eq_mul] at hi
  have he : 0<E := Real.exp_pos _
  have hn : 0 ≤ ∫ y in (-1:ℝ)..1, Real.exp (quad s x y) := by linarith
  simp only [boxOutput,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,abs_of_nonneg hn]
  change 2*amp s*E ≤ _
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hi)]

theorem box_not_L2 {s : ℝ} (hs : 0<s) : ¬ MemLp (boxOutput s) 2 := by
  intro hm
  have hp := positive hs
  have ha := hp.2.2
  have hm' : MemLp (fun _ : ℝ => 2 * amp s) 2 (volume : Measure ℝ) :=
    hm.of_le aestronglyMeasurable_const (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*amp s)]
      apply le_trans _ (box_lower hs x)
      have he : 1 ≤ Real.exp ((diag s-cross s)*x^2) := Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hp.2.1.le) (sq_nonneg _))
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2*amp s) (sub_nonneg.mpr he)])
  rcases (memLp_const_iff (by norm_num) (by norm_num)).mp hm' with h|h
  · nlinarith
  · exact (by simpa using h : False)

theorem heat_continuous {s : ℝ} (hs : 0<s) {f : ℝ → ℂ} (hf : MemLp f 2) : Continuous (heat s f) := by
  obtain ⟨_,hd,_⟩ := positive hs
  let d := diag s-cross s
  have hd' : 0<d := sub_pos.mpr hd
  let g := fun y : ℝ => Real.exp (-d*y^2)
  have hg : MemLp g 2 (volume : Measure ℝ) := by
    apply (memLp_two_iff_integrable_sq (by unfold g; fun_prop)).2
    have he : (fun x => g x ^ 2) = (fun x => Real.exp (-(2*d)*x^2)) := by
      funext x; rw [pow_two,←Real.exp_add]; congr 1; ring
    rw [he]; exact integrable_exp_neg_mul_sq (by positivity)
  unfold heat
  refine Continuous.const_smul (g := fun x : ℝ => ∫ y, Real.exp (-quad s x y) • f y) ?_ (Real.sqrt (1 + Real.cosh s / Real.sinh s))
  apply continuous_of_dominated (bound := fun y => g y * ‖f y‖)
  · intro x
    exact (show Continuous (fun y => Real.exp (-quad s x y)) by unfold quad; fun_prop).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · intro x; filter_upwards with y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hj := quad_lower hs x y
    change d*(x^2+y^2) ≤ _ at hj
    nlinarith [mul_nonneg hd'.le (sq_nonneg x)]
  · exact hg.integrable_mul hf.norm
  · filter_upwards with y
    exact (show Continuous (fun x => Real.exp (-quad s x y)) by unfold quad; fun_prop).smul continuous_const

theorem box_discontinuous_ae {g : ℝ → ℂ} (hg : Continuous g) : ¬ g =ᵐ[volume] box := by
  intro h
  have hin : EqOn g (fun _ => (1:ℂ)) (Ioo (-1:ℝ) 1) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ isOpen_Ioo hg.continuousOn continuousOn_const
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [h] with x hx hxin
    rw [hx]; exact indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨hxin.1.le,hxin.2.le⟩) _
  have hout : EqOn g (fun _ => (0:ℂ)) (Ioi (1:ℝ)) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ isOpen_Ioi hg.continuousOn continuousOn_const
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [h] with x hx hxo
    rw [hx]; exact indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun h' => (not_le.mpr hxo) h'.2) _
  have h1 := hin.closure hg continuous_const
  have h0 := hout.closure hg continuous_const
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at h1
  rw [closure_Ioi] at h0
  have a := h1 (show (1:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  have b := h0 (show (1:ℝ) ∈ Ici 1 by simp)
  exact one_ne_zero (a.symm.trans b)

theorem box_outside_range {s : ℝ} (h : 0<s) : ¬ ∃ f : ℝ → ℂ, MemLp f 2 ∧ heat s f =ᵐ[volume] box := by
  rintro ⟨f,hf,hb⟩
  exact box_discontinuous_ae (heat_continuous h hf) hb

theorem mehler_params {s : ℝ} (hs : 0<s) :
    diag s + Real.pi = 2*Real.pi/(1-decay s^2) ∧ cross s = decay s*(diag s+Real.pi) := by
  let r := Real.exp s
  have hr : 1 < r := Real.one_lt_exp_iff.mpr hs
  have hq : decay s = r⁻¹ := Real.exp_neg _
  have hsh : Real.sinh s = (r-r⁻¹)/2 := by rw [Real.sinh_eq,Real.exp_neg]
  have hch : Real.cosh s = (r+r⁻¹)/2 := by rw [Real.cosh_eq,Real.exp_neg]
  have hpos : 0<r := by linarith
  have hne : r^2-1 ≠ 0 := by nlinarith
  have hr' : r*r-1 ≠ 0 := by nlinarith
  unfold diag cross
  rw [hsh,hch,hq]
  constructor <;> field_simp <;> ring_nf <;> grind

theorem packet_square {s : ℝ} (hs : 0<s) (x y z : ℝ) :
    -quad s x y + shape z y =
      -(diag s+Real.pi)*(y-(decay s*x+(1-decay s^2)*z/2))^2 + shape (decay s*z) x := by
  obtain ⟨hd,hc⟩ := mehler_params hs
  have hq : decay s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < decay s := Real.exp_pos _
  have hne : 1-decay s^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1+decay s by linarith)]
  unfold quad shape
  rw [hc,hd,show diag s = 2*Real.pi/(1-decay s^2)-Real.pi by linarith]
  field_simp
  ring

theorem heat_packet {s : ℝ} (hs : 0<s) (z x : ℝ) :
    heat s (packet z) x = packet (decay s*z) x := by
  let A := diag s + Real.pi
  have hpos : 0 < A := add_pos ((positive hs).1.trans (positive hs).2.1) Real.pi_pos
  let m := decay s*x+(1-decay s^2)*z/2
  have hsplit (y : ℝ) : Real.exp (-quad s x y) * Real.exp (shape z y) =
      Real.exp (shape (decay s*z) x) * Real.exp (-A*(y-m)^2) := by
    rw [←Real.exp_add,←Real.exp_add,packet_square hs]; congr 1; ring
  have hi : (∫ y, Real.exp (-A*(y-m)^2)) = Real.sqrt (Real.pi/A) :=
    (integral_sub_right_eq_self (fun t : ℝ => Real.exp (-A*t^2)) m).trans (integral_gaussian A)
  have hr : 0 < 1+Real.cosh s/Real.sinh s := by
    have a := Real.sinh_pos_iff.mpr hs
    positivity
  have hnorm : Real.sqrt (1+Real.cosh s/Real.sinh s)*Real.sqrt (Real.pi/A) = 1 := by
    rw [←Real.sqrt_mul hr.le]
    suffices (1 + Real.cosh s/Real.sinh s)*(Real.pi/A) = 1 by rw [this,Real.sqrt_one]
    rw [← mul_div_assoc,div_eq_one_iff_eq hpos.ne']
    unfold A diag; ring
  unfold heat packet
  simp only [Complex.real_smul,←Complex.ofReal_mul,integral_complex_ofReal]
  apply congrArg Complex.ofReal
  simp_rw [hsplit,integral_const_mul,hi]
  linear_combination Real.exp (shape (decay s*z) x) * hnorm

theorem raw_exponent {s : ℝ} (hs : s ≠ 0) (x y : ℝ) :
    exponentAt ((s:ℂ)*Complex.I) x y = (quad s x y : ℝ) := by
  have h : (Real.sinh s : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_ne_zero.mpr hs)
  unfold exponentAt quad diag cross
  rw [Complex.cos_mul_I,Complex.sin_mul_I,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
  push_cast
  field_simp [h]

theorem raw_amplitude {s : ℝ} (hs : 0<s) :
    (Complex.I * (amp s : ℂ))^2 = amplitudeSq ((s:ℂ)*Complex.I) ∧ 0 < (Complex.I * (amp s : ℂ)).im := by
  have a := (positive hs).2.2
  have h : (Real.sinh s : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.mpr hs).ne'
  have hsq := Real.sq_sqrt (sub_nonneg.mpr ((one_lt_div (Real.sinh_pos_iff.mpr hs)).2 (Real.sinh_lt_cosh s)).le)
  constructor
  · unfold amplitudeSq
    rw [Complex.cos_mul_I,Complex.sin_mul_I,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    change (-1:ℂ)*((Real.sqrt _ ^2:ℝ):ℂ) = _
    rw [hsq]
    push_cast
    field_simp [h]; ring_nf
  · simpa [Complex.mul_im] using a

theorem negative_kernel {s : ℝ} (hs : 0<s) (x y : ℝ) :
    exponentAt ((-(s:ℂ))*Complex.I) x y = (-quad s x y : ℝ) ∧
    amplitudeSq ((-(s:ℂ))*Complex.I) = ((1 + Real.cosh s / Real.sinh s : ℝ) : ℂ) := by
  have h : (Real.sinh s : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.mpr hs).ne'
  constructor
  · rw [←Complex.ofReal_neg,raw_exponent (neg_ne_zero.mpr hs.ne')]
    apply congrArg Complex.ofReal
    simp [quad,diag,cross]; ring
  · unfold amplitudeSq
    rw [Complex.cos_mul_I,Complex.sin_mul_I,Complex.cosh_neg,Complex.sinh_neg,←Complex.ofReal_sinh,←Complex.ofReal_cosh]
    push_cast
    field_simp [h] <;> ring

theorem raw_box {s : ℝ} (hs : 0<s) (x : ℝ) :
    Complex.I*(amp s:ℂ)*(∫ y in (-1:ℝ)..1, Complex.exp (exponentAt ((s:ℂ)*Complex.I) x y)) =
      boxOutput s x := by
  simp_rw [raw_exponent hs.ne',←Complex.ofReal_exp]
  rw [intervalIntegral.integral_of_le (by norm_num),integral_complex_ofReal]
  unfold boxOutput
  rw [intervalIntegral.integral_of_le (by norm_num)]
  push_cast; ring

theorem packet_modes {s : ℝ} (hs : 0<s) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun z => heat s (packet z) x) 0 =
      decay s^n • iteratedDeriv n (fun z => packet z x) 0 := by
  have h : ContDiff ℝ n (fun z => packet z x) := by
    apply Complex.ofRealCLM.contDiff.comp (f := fun z => Real.exp (shape z x))
    unfold shape; fun_prop
  simp_rw [heat_packet hs]
  simpa using congrFun (iteratedDeriv_comp_const_smul h (decay s)) 0

theorem coeff_add (s t : ℝ) (c : ℕ → ℂ) : coeff s (coeff t c) = coeff (s+t) c := by
  funext n; unfold coeff decay
  rw [neg_add,Real.exp_add,mul_pow,smul_smul]

theorem coeff_zero (c : ℕ → ℂ) : coeff 0 c = c := by funext n; simp [coeff,decay]

theorem damped_summable {s : ℝ} (hs : 0<s) {c : ℕ → ℂ} (hc : squareSum c) :
    squareSum (coeff s c) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hc
  intro n
  have hq : decay s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < decay s := Real.exp_pos _
  have hh : decay s ^ n ≤ 1 := pow_le_one₀ hp.le hq.le
  simp only [coeff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp.le n)]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le n) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hh) 2

theorem coeff_range (s : ℝ) (c : ℕ → ℂ) : (∃ d, squareSum d ∧ coeff s d = c) ↔ squareSum (coeff (-s) c) := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    simpa only [coeff_add,neg_add_cancel,coeff_zero] using hd
  · intro h; refine ⟨coeff (-s) c,h,?_⟩
    rw [coeff_add,add_neg_cancel,coeff_zero]

theorem amplification {s : ℝ} (hs : 0<s) (C : ℝ) : ∃ n : ℕ, C < decay (-s)^n := by
  apply pow_unbounded_of_one_lt; simpa [decay] using Real.one_lt_exp_iff.mpr hs

theorem full :
    (∀ (s : ℝ), 0<s → ∀ x y, exponentAt ((-(s:ℂ))*Complex.I) x y = (-quad s x y : ℝ) ∧
       amplitudeSq ((-(s:ℂ))*Complex.I) = ((1 + Real.cosh s / Real.sinh s : ℝ) : ℂ)) ∧
    (∀ (s : ℝ), 0<s → (Complex.I*(amp s:ℂ))^2 = amplitudeSq ((s:ℂ)*Complex.I) ∧ 0 < (Complex.I*(amp s:ℂ)).im) ∧
    (∀ (s : ℝ), 0<s → ∀ x, Complex.I*(amp s:ℂ)*(∫ y in (-1:ℝ)..1, Complex.exp (exponentAt ((s:ℂ)*Complex.I) x y)) = boxOutput s x) ∧
    (∀ (s : ℝ), 0<s → ∀ z x, heat s (packet z) x = packet (decay s*z) x) ∧
    (∀ (s : ℝ), 0<s → ∀ n x, iteratedDeriv n (fun z => heat s (packet z) x) 0 =
       decay s^n • iteratedDeriv n (fun z => packet z x) 0) ∧
    (∀ s t c, coeff s (coeff t c) = coeff (s+t) c) ∧
    (∀ (s : ℝ), 0<s → ∀ c, squareSum c → squareSum (coeff s c)) ∧
    (∀ s c, (∃ d, squareSum d ∧ coeff s d = c) ↔ squareSum (coeff (-s) c)) ∧
    (∀ (s : ℝ), 0<s → ∀ C, ∃ n : ℕ, C < decay (-s)^n) ∧
    (∀ (s : ℝ), 0<s → ∀ x, 2*amp s*Real.exp ((diag s-cross s)*x^2) ≤ ‖boxOutput s x‖) ∧
    (∀ (s : ℝ), 0<s → ¬ MemLp (boxOutput s) 2) ∧
    (∀ (s : ℝ), 0<s → ∀ f : ℝ → ℂ, MemLp f 2 → Continuous (heat s f)) ∧
    (∀ (s : ℝ), 0<s → ¬ ∃ f : ℝ → ℂ, MemLp f 2 ∧ heat s f =ᵐ[volume] box) := by
  exact ⟨fun _ h => negative_kernel h,fun _ h => raw_amplitude h,fun _ h => raw_box h,fun _ h => heat_packet h,fun _ h => packet_modes h,coeff_add,fun _ h _ => damped_summable h,
    coeff_range,fun _ h => amplification h,fun _ h => box_lower h,fun _ h => box_not_L2 h,
    fun _ h _ => heat_continuous h,fun _ h => box_outside_range h⟩

end OMA.S_mo_139498

theorem OMA.solution : type_of% @OMA.S_mo_139498.main := by
  exact OMA.S_mo_139498.full
