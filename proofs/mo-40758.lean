import OMAStatements.S_mo_40758

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal
noncomputable section
namespace OMA.S_mo_40758

section
theorem translate_tail (f : ℝ → ℝ) (a b : ℝ) :
    (∫ t in Ioi b, f t) = ∫ u in Ioi (b-a), f (u+a) := by
  have hs : (fun u : ℝ => u+a) '' Ioi (b-a) = Ioi b := by
    ext t; constructor
    · rintro ⟨u,hu,rfl⟩; change b-a<u at hu; change b<u+a; linarith
    · intro h; refine ⟨t-a,?_,by ring⟩; change b-a<t-a; exact sub_lt_sub_right h a
  rw [← hs, (measurePreserving_add_right volume a).setIntegral_image_emb
    (Homeomorph.addRight a).measurableEmbedding]

theorem gamma_sub (s b : ℝ) (hb : 0 ≤ b) :
    (∫ u in Ioi b, u^s * exp (-u^2)) = gammaTail ((s+1)/2) (b^2)/2 := by
  let g := fun v : ℝ => v^((s+1)/2-1) * exp (-v)
  have h := integral_comp_rpow_Ioi_of_pos' (g:=g) (p:=2) (by norm_num) (c:=b^2) (sq_nonneg b)
  have hroot : (b^2) ^ (2:ℝ)⁻¹ = b := by rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; norm_num
  rw [hroot] at h
  have he : (∫ u in Ioi b, (2 * u ^ ((2:ℝ)-1)) • g (u ^ (2:ℝ))) =
      2 * ∫ u in Ioi b, u^s * exp (-u^2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hp : 0<u := hb.trans_lt hu
    dsimp [g]
    simp only [Real.rpow_two,Real.rpow_one,smul_eq_mul]
    have hpow : u * (u^2) ^ ((s+1)/2-1) = u^s := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hp.le]
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hp]
      congr 1
      ring
    norm_num
    linear_combination 2 * exp (-(u^2)) * hpow
  rw [he] at h
  change _ = (∫ v in Ioi (b^2), g v)/2
  linarith
end

section
def factor (n j : ℕ) (a : ℝ) := a^(n-j) * n.choose j

theorem binomial_shift (t x y : ℝ) (n : ℕ) :
    (t-x)^n * exp (-t^2) =
      ∑ j ∈ Finset.range (n+1), factor n j (y-x) * ((t-y)^j * exp (-t^2)) := by
  conv_lhs => rw [show t-x = (t-y)+(y-x) by ring,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj; unfold factor; ring

theorem power_int (x : ℝ) (n : ℕ) : Integrable (fun t : ℝ => (t-x)^n * exp (-t^2)) := by
  simp_rw [binomial_shift _ x 0 n,sub_zero]
  apply integrable_finsetSum
  intro j hj
  apply Integrable.const_mul
  simpa using integrable_rpow_mul_exp_neg_mul_sq (s:=(j:ℝ)) (b:=1) (by norm_num)
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])

theorem integer_formula (x y : ℝ) (n : ℕ) :
    moment x y n = ∑ j ∈ Finset.range (n+1),
      factor n j (y-x) * (sqrt π * j.factorial / 2) * repeatedErfc j y := by
  unfold moment
  simp_rw [binomial_shift _ x y n]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j hj
    rw [integral_const_mul,repeatedErfc]
    have hπ : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfact : (j.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  · intro j hj; exact ((power_int y j).const_mul _).integrableOn

theorem gaussian_transform (x y z : ℝ) :
    (∫ t in Ioi y, exp (z*(t-x)) * exp (-t^2)) =
      exp (z^2/4-z*x) * (sqrt π/2) * repeatedErfc 0 (y-z/2) := by
  rw [translate_tail _ (z/2) y,repeatedErfc]
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero,one_mul]
  have eq (u : ℝ) : exp (z*(u+z/2-x)) * exp (-(u+z/2)^2) =
      exp (z^2/4-z*x) * exp (-u^2) := by rw [←exp_add,←exp_add];congr 1;ring
  simp_rw [eq]; rw [integral_const_mul]
  have hπ : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
end

section
def expTerm (x z : ℝ) (j : ℕ) (t : ℝ) := (z*(t-x))^j / j.factorial * exp (-t^2)

def majorTerm (x z : ℝ) (j : ℕ) (t : ℝ) := |z*(t-x)|^j / j.factorial * exp (-t^2)

theorem exp_has (v t : ℝ) :
    HasSum (fun j : ℕ => v^j / j.factorial * exp (-t^2)) (exp v * exp (-t^2)) := by
  simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp v).mul_right (exp (-t^2))

theorem major_int (x z : ℝ) : Integrable (fun t : ℝ => exp |z*(t-x)| * exp (-t^2)) := by
  have g := (integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)).const_mul (exp (z^2/2+|z| * |x|))
  apply g.mono'
  · fun_prop
  · filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),← exp_add,← exp_add]
    apply exp_le_exp.mpr
    rw [abs_mul]
    have hs : |t-x| ≤ |t|+|x| := abs_sub _ _
    have e := mul_le_mul_of_nonneg_left hs (abs_nonneg z)
    nlinarith [sq_nonneg (|z|-|t|),sq_abs z,sq_abs t]

theorem generating (x y z : ℝ) :
    HasSum (fun j : ℕ => z^j / j.factorial * moment x y j)
      (exp (z^2/4-z*x) * (sqrt π/2) * repeatedErfc 0 (y-z/2)) := by
  have hi : HasSum (fun j => ∫ t in Ioi y, expTerm x z j t)
      (∫ t in Ioi y, exp (z*(t-x))*exp (-t^2)) := by
    apply hasSum_integral_of_dominated_convergence (majorTerm x z)
    · intro j; unfold expTerm; fun_prop
    · intro j; filter_upwards with t; simp [expTerm,majorTerm,Real.norm_eq_abs]
    · exact Eventually.of_forall fun t => (exp_has |z*(t-x)| t).summable
    · simpa only [IntegrableOn,majorTerm,(exp_has |z*(_-x)| _).tsum_eq] using (major_int x z).integrableOn (s:=Ioi y)
    · exact Eventually.of_forall fun t => exp_has (z*(t-x)) t
  rw [gaussian_transform] at hi
  apply hi.congr_fun
  intro j
  unfold moment
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht; dsimp only [expTerm]; rw [mul_pow]; ring
end

section
def term (s a : ℝ) (k : ℕ) (u : ℝ) := (a*u)^k / k.factorial * (u^s * exp (-u^2))

def tilt (s a u : ℝ) := exp (a*u) * (u^s * exp (-u^2))

theorem term_sum (s a u : ℝ) : HasSum (fun k => term s a k u) (tilt s a u) := by
  simpa [term,tilt,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (a*u)).mul_right (u^s * exp (-u^2))

theorem tilt_int (s a b : ℝ) (hs : -1<s) (hb : 0≤b) :
    IntegrableOn (tilt s a) (Ioi b) := by
  have base := (integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) hs).mono_set (Ioi_subset_Ioi hb)
  apply (base.const_mul (exp (a^2/2))).mono'
  · unfold tilt; fun_prop
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=b))] with u hu
    have hp := (Real.rpow_nonneg (hb.trans (le_of_lt (mem_Ioi.mp hu))) s)
    have e : a*u - u^2 ≤ a^2/2 + -(1/2)*u^2 := by nlinarith [sq_nonneg (u-a)]
    rw [tilt,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ = u^s * exp (a*u-u^2) := by rw [sub_eq_add_neg,exp_add]; ring
      _ ≤ u^s * exp (a^2/2 + -(1/2)*u^2) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) hp
      _ = _ := by rw [exp_add]; ring

theorem expand_tilt (s a b : ℝ) (hs : -1<s) (hb : 0≤b) :
    HasSum (fun k => ∫ u in Ioi b, term s a k u) (∫ u in Ioi b, tilt s a u) := by
  apply hasSum_integral_of_dominated_convergence (fun k u => term s |a| k u)
  · intro k; unfold term; fun_prop
  · intro k
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=b))] with u hu
    have h : 0 ≤ u := hb.trans (mem_Ioi.mp hu).le
    simp [term,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg h,
      abs_of_nonneg (Real.rpow_nonneg h s)]
  · exact Eventually.of_forall fun u => (term_sum s |a| u).summable
  · simpa only [IntegrableOn,(term_sum s |a| _).tsum_eq] using tilt_int s |a| b hs hb
  · exact Eventually.of_forall fun u => term_sum s a u

theorem term_integral (s a b : ℝ) (hb : 0≤b) (k : ℕ) :
    (∫ u in Ioi b, term s a k u) = a^k/k.factorial * (gammaTail ((s+k+1)/2) (b^2)/2) := by
  rw [← gamma_sub (s+k) b hb,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp := hb.trans_lt (mem_Ioi.mp hu)
  dsimp only
  rw [Real.rpow_add hp,Real.rpow_natCast]
  unfold term; rw [mul_pow]; ring

theorem real_formula (x y s : ℝ) (hxy : x≤y) (hs : -1<s) :
    HasSum (fun k : ℕ => exp (-x^2) * ((-2*x)^k/k.factorial * (gammaTail ((s+k+1)/2) ((y-x)^2)/2))) (realMoment x y s) := by
  have h := (expand_tilt s (-2*x) (y-x) hs (sub_nonneg.mpr hxy)).mul_left (exp (-x^2))
  simp_rw [term_integral s (-2*x) (y-x) (sub_nonneg.mpr hxy)] at h
  have eq : realMoment x y s = exp (-x^2) * ∫ u in Ioi (y-x), tilt s (-2*x) u := by
    rw [realMoment,translate_tail _ x y,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [add_sub_cancel_right,tilt]
    rw [show -(u+x)^2 = -x^2+((-2*x)*u + -u^2) by ring,exp_add,exp_add]
    ring
  rwa [eq]
end

section
theorem shift_int (x s : ℝ) (hs : -1<s) :
    IntegrableOn (fun t : ℝ => (t-x)^s*exp (-t^2)) (Ioi x) := by
  rw [← (measurePreserving_add_right volume x).integrableOn_comp_preimage (Homeomorph.addRight x).measurableEmbedding]
  have he : (fun t : ℝ => t+x) ⁻¹' Ioi x = Ioi 0 := by ext u; simp
  rw [he]
  apply IntegrableOn.congr_fun ((tilt_int s (-2*x) 0 hs le_rfl).const_mul (exp (-x^2))) _ measurableSet_Ioi
  intro u hu
  simp only [Function.comp_apply,add_sub_cancel_right,tilt]
  rw [show -(u+x)^2 = -x^2 + ((-2*x)*u + -u^2) by ring,exp_add,exp_add]
  ring

theorem pos_kernel (x s t : ℝ) (h : x≤t) :
    principalKernel x s t = (((t-x)^s*exp (-t^2):ℝ):ℂ) := by
  rw [principalKernel,← Complex.ofReal_cpow (sub_nonneg.mpr h),Complex.ofReal_mul]

theorem neg_kernel (x s t : ℝ) (h : t≤x) :
    principalKernel x s t = Complex.exp (π*Complex.I*s) * (((x-t)^s*exp (-t^2):ℝ):ℂ) := by
  rw [principalKernel,Complex.ofReal_cpow_of_nonpos (sub_nonpos.mpr h),← Complex.ofReal_neg,
    neg_sub,← Complex.ofReal_cpow (sub_nonneg.mpr h),Complex.ofReal_mul]
  ring

theorem principal_pos (x y s : ℝ) (h : x≤y) :
    (∫ t in Ioi y, principalKernel x s t) = (realMoment x y s:ℂ) := by
  unfold realMoment; rw [← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => pos_kernel x s t (h.trans (mem_Ioi.mp ht).le)

theorem principal_neg (x y s : ℝ) (h : y≤x) (hs : 0<s) :
    (∫ t in Ioi y, principalKernel x s t) =
      (realMoment x x s:ℂ) + Complex.exp (π*Complex.I*s) *
        ((realMoment (-x) (-x) s - realMoment (-x) (-y) s : ℝ):ℂ) := by
  let f := fun t : ℝ => (x-t)^s*exp (-t^2)
  have htail : IntegrableOn (principalKernel x s) (Ioi x) := by
    apply IntegrableOn.congr_fun (shift_int x s (by linarith)).ofReal _ measurableSet_Ioi
    intro t ht; exact (pos_kernel x s t (mem_Ioi.mp ht).le).symm
  have hsmall : IntervalIntegrable (principalKernel x s) volume y x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    have hc : Continuous (fun t : ℝ => Complex.exp (π*Complex.I*s) * (f t:ℂ)) := by
      unfold f
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (((Real.continuous_rpow_const hs.le).comp (continuous_const.sub continuous_id)).mul (by fun_prop)))
    apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t ht; exact (neg_kernel x s t ht.2).symm
  rw [← intervalIntegral.integral_interval_add_Ioi' hsmall htail,principal_pos x x s le_rfl,add_comm]
  congr 1
  have he : (∫ t in y..x, principalKernel x s t) =
      Complex.exp (π*Complex.I*s) * ((∫ t in y..x, f t : ℝ):ℂ) := by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,← integral_complex_ofReal,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => neg_kernel x s t ht.2
  rw [he]
  congr 2
  rw [realMoment,realMoment,intervalIntegral.integral_Ioi_sub_Ioi (shift_int (-x) s (by linarith)) (neg_le_neg h)]
  rw [← intervalIntegral.integral_comp_neg (a:=y) (b:=x)]
  apply intervalIntegral.integral_congr
  intro t ht; dsimp [f]; rw [neg_sq]; congr 2 <;> ring
end

section
theorem gaussian_moment (x y : ℝ) (n : ℕ) :
    moment x y n = sqrt π * ∫ t in Ioi y, (t-x)^n ∂(gaussianReal 0 (1/2)) := by
  have h : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  rw [← integral_indicator measurableSet_Ioi,integral_gaussianReal_eq_integral_smul h]
  have eq (t : ℝ) : gaussianPDFReal 0 (1/2) t • ((Ioi y).indicator (fun t : ℝ => (t-x)^n) t) =
      (Ioi y).indicator (fun t : ℝ => (sqrt π)⁻¹ * ((t-x)^n * exp (-t^2))) t := by
    by_cases ht : t ∈ Ioi y
    · simp [ht,gaussianPDFReal,smul_eq_mul]; ring_nf
      field_simp
    · simp [ht]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,moment]
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
end

section
theorem full :
    (∀ (x y : ℝ) (n : ℕ), moment x y n =
      sqrt π * ∫ t in Ioi y, (t-x)^n ∂(gaussianReal 0 (1/2))) ∧
    (∀ (x y : ℝ) (n : ℕ), moment x y n = ∑ j ∈ Finset.range (n+1),
      (y-x)^(n-j) * n.choose j * (sqrt π * j.factorial / 2) * repeatedErfc j y) ∧
    (∀ x y z : ℝ, HasSum (fun j : ℕ => z^j / j.factorial * moment x y j)
      (exp (z^2/4-z*x) * (sqrt π/2) * repeatedErfc 0 (y-z/2))) ∧
    (∀ x y s : ℝ, x≤y → -1<s →
      HasSum (fun k : ℕ => exp (-x^2) * ((-2*x)^k/k.factorial *
        (gammaTail ((s+k+1)/2) ((y-x)^2)/2))) (realMoment x y s)) ∧
    (∀ x y s : ℝ, x≤y →
      (∫ t in Ioi y, principalKernel x s t) = (realMoment x y s:ℂ)) ∧
    (∀ x y s : ℝ, y≤x → 0<s → (∫ t in Ioi y, principalKernel x s t) =
      (realMoment x x s:ℂ) + Complex.exp (π*Complex.I*s) *
        ((realMoment (-x) (-x) s - realMoment (-x) (-y) s:ℝ):ℂ)) := by
  exact ⟨gaussian_moment,integer_formula,generating,real_formula,principal_pos,principal_neg⟩
end

end OMA.S_mo_40758

theorem OMA.solution : type_of% @OMA.S_mo_40758.main := by
  exact OMA.S_mo_40758.full
