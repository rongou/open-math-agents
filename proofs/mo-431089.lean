import OMAStatements.S_mo_431089
import Mathlib
open MeasureTheory Complex OMA.S_mo_431089
private noncomputable abbrev a : ℂ := 1+2*I
private noncomputable abbrev b : ℂ := 1-2*I
private noncomputable def f (z : ℂ) := exp (-a*(z.re : ℂ)^2-b*(z.im : ℂ)^2)
private noncomputable def P (z : ℂ) : ℂ := 2*a*(z.re : ℂ)-2*I*a*(z.im : ℂ)
private noncomputable def Q (z : ℂ) : ℂ := 2*b*(z.im : ℂ)+2*I*a*(z.re : ℂ)
private noncomputable def D (z : ℂ) := -a*(z.re : ℂ)^2-b*(z.im : ℂ)^2
private noncomputable def C := ((Real.pi : ℂ)/(2*a))^(1/2 : ℂ) * ((Real.pi : ℂ)/2)^(1/2 : ℂ)
private noncomputable def E (z : ℂ) := D z + (P z)^2/(8*a)+(Q z)^2/8
private theorem evalT (U : ℂ → ℂ → ℂ → ℂ) (hU : ∀ t : ℂ, t ≠ 0 → U 0 1 t = 1) (z : ℂ) : T U (4*a) (4*a) f z = C * exp (E z) := by
  let F := fun x : ℝ => exp (-(2*a)*(x : ℂ)^2 + P z*x + D z)
  let G := fun y : ℝ => exp ((-2 : ℂ)*(y : ℂ)^2 + Q z*y + 0)
  have h : T U (4*a) (4*a) f z = ∫ w : ℂ, F w.re * G w.im := by
    apply integral_congr_ae
    filter_upwards [(show ∀ᵐ w : ℂ, w ≠ 0 from ae_iff.mpr (by simp))] with w hw
    have ha : a ≠ 0 := by intro he; have := congrArg Complex.re he; norm_num [a] at this
    have ht : 4*a/2*(‖w‖ : ℂ)^2 ≠ 0 := by simp [ha,hw]
    simp only [sub_self,zero_div,hU _ ht,mul_one]
    simp only [f,F,G,← exp_add,D,P,Q,sub_re,sub_im,Complex.sq_norm,Complex.normSq_apply,Complex.mul_im,conj_re,conj_im]
    push_cast
    congr 1
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]; push_cast; simp [a,b]; ring
  rw [h]
  have ht := volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => F p.1 * G p.2)
  rw [show (∫ w : ℂ, F w.re * G w.im) = ∫ p : ℝ × ℝ, F p.1 * G p.2 from ht]
  change (∫ p : ℝ × ℝ, F p.1 * G p.2) = _
  rw [show (∫ p : ℝ × ℝ, F p.1 * G p.2) = _ from integral_prod_mul (μ := volume) (ν := volume) F G]
  dsimp [F,G]
  rw [integral_cexp_quadratic (b := -(2*a)) (by norm_num [a]), integral_cexp_quadratic (b := -2) (by norm_num)]
  simp only [neg_neg,zero_sub,C,E,← exp_add]
  calc _ = ((Real.pi : ℂ)/(2*a))^(1/2 : ℂ) * ((Real.pi : ℂ)/2)^(1/2 : ℂ) * (exp (D z-P z^2/(4*-(2*a))) * exp (- (Q z^2/(4*(-2))))) := by ring
       _ = _ := by rw [← exp_add]; congr 2 <;> field_simp <;> ring
private theorem realE (z : ℂ) : (E z).re = z.re^2 + 2*z.re*z.im - 3*z.im^2 := by
  simp [E,D,P,Q,a,b,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two]; ring
private theorem hf : MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold f; fun_prop)).2
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)).mul_prod (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2))
  apply ((volume_preserving_equiv_real_prod.integrable_comp_emb measurableEquivRealProd.measurableEmbedding).2 h).congr
  filter_upwards with z
  change Real.exp _ * Real.exp _ = ‖f z‖^2
  rw [← Real.exp_add,f,norm_exp,← Real.exp_nat_mul]; congr 1
  simp [a,b,pow_two, mul_re,mul_im]; ring
 theorem OMA.solution : type_of% @OMA.S_mo_431089.main := by
  intro U hU hall
  have h := hall (4*a) (4*a) (by norm_num [a,mul_re]) (by norm_num [a,mul_im]) f hf
  have hi := (memLp_two_iff_integrable_sq_norm h.1).1 h
  let g := fun p : ℝ × ℝ => ‖C‖^2 * Real.exp (2*(p.1^2+2*p.1*p.2-3*p.2^2))
  have hg : Integrable g := by
    apply (volume_preserving_equiv_real_prod.integrable_comp_emb measurableEquivRealProd.measurableEmbedding).1
    apply hi.congr
    filter_upwards with z
    change ‖T _ _ _ _ z‖^2 = ‖C‖^2 * Real.exp _
    rw [evalT U hU,norm_mul,mul_pow,norm_exp,← Real.exp_nat_mul,realE]; rfl
  obtain ⟨y,hy⟩ := hg.prod_left_ae.exists
  have ha : a ≠ 0 := by intro he; have := congrArg Complex.re he; norm_num [a] at this
  have hn : ‖C‖^2 ≠ 0 := by simp [C,Complex.cpow_eq_zero_iff,ha,Real.pi_ne_zero]
  have hh : IntegrableOn (fun _ : ℝ => ‖C‖^2) (Set.Ici (4*|y|)) := by
    apply hy.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    change 4*|y| ≤ x at hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖C‖^2 ≤ ‖C‖^2 * Real.exp _
    apply le_mul_of_one_le_right (sq_nonneg _)
    apply Real.one_le_exp_iff.mpr
    have h₁ : 0 ≤ x-y := by linarith [le_abs_self y, neg_le_abs y, abs_nonneg y]
    have h₂ : 0 ≤ x+3*y := by linarith [le_abs_self y, neg_le_abs y, abs_nonneg y]
    nlinarith [mul_nonneg h₁ h₂]
  aesop
