import OMAStatements.S_mo_386245

/-!
Zaza asked for the regularized residue at 1/2 in MO 386245. In the original
discussion reuns grouped the double sum by the product of its two indices.
We justify this regrouping, separate the pole at degree two, and evaluate the
remaining constant term as a convergent series. The functional equation gives
the central logarithmic derivative. A fractional-part integral supplies the
nonvanishing on the real interval (0,1). A uniform estimate from the von
Mangoldt series bounds all degrees six and above. Finally the Cauchy formula
identifies the value with the residue of every regularized primitive.
-/

noncomputable section

section
open Real Finset Filter
open scoped Topology
namespace ZetaResidue

lemma half_exp_bounds : 3/5 < exp (-(1:ℝ)/2) ∧ exp (-(1:ℝ)/2) < 5/8 := by
  have e := Real.exp_one_gt_d9
  have f := Real.exp_one_lt_d9
  have sq : exp (-(1:ℝ)/2)^2 * exp 1 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add];norm_num
  have pos := Real.exp_pos (-(1:ℝ)/2)
  constructor
  · by_contra! h
    have h' := mul_self_le_mul_self pos.le h
    nlinarith [mul_le_mul_of_nonneg_left h' (Real.exp_pos 1).le]
  · by_contra! h
    have h' := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/8) h
    nlinarith [mul_le_mul_of_nonneg_left h' (Real.exp_pos 1).le]

lemma log_linear {t:ℝ} (ht : 0 < t) : Real.log t ≤ 3/8*t := by
  have en := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos ht en)
  rw [Real.log_div ht.ne' en.ne',Real.log_exp] at h
  have h' : t / exp 1 ≤ 3/8*t := by
    apply (div_le_iff₀ en).mpr
    nlinarith [mul_pos ht (sub_pos.mpr Real.exp_one_gt_d9)]
  linarith

lemma main_contribution {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    49/40 < exp (-(1:ℝ)/2)/2*(Real.log π+3*Real.log 2+π/2) +
      (exp (-(1:ℝ)/2)^2-exp (-(1:ℝ)/2))*γ/2 := by
  let x := exp (-(1:ℝ)/2)
  have hx : 3/5 < x := half_exp_bounds.1
  have hpi : Real.exp 1 < π := Real.exp_one_lt_three.trans Real.pi_gt_three
  have hlog := (Real.lt_log_iff_exp_lt Real.pi_pos).mpr hpi
  have hv : 9/2 < Real.log π+3*Real.log 2+π/2 := by linarith [Real.log_two_gt_d9,Real.pi_gt_three]
  have m := mul_lt_mul_of_pos_left hv (by linarith : 0<x)
  have n := mul_nonneg (sq_nonneg (x-1/2)) hγ
  change 49/40 < x/2*_+(x^2-x)*γ/2
  nlinarith

end ZetaResidue
end

section
open scoped Topology BigOperators
open Filter Real Finset
namespace ZetaResidue

lemma inverse_sq_partial (M:ℕ) :
    (∑ n ∈ range (M+1), 1/((n:ℝ)+2)^2) ≤ 3/4 - 1/((M:ℝ)+2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1/((M:ℝ)+1+2)^2 ≤ 1/((M:ℝ)+2) - 1/((M:ℝ)+1+2) := by
      field_simp; nlinarith
    linarith

lemma inverse_sq_majorant :
    Summable (fun n:ℕ => 1/((n:ℝ)+2)^2) ∧
      (∑' n:ℕ, 1/((n:ℝ)+2)^2) ≤ 3/4 := by
  have hs : Summable (fun n:ℕ => 1/((n:ℝ)+2)^2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 2).2 h
  refine ⟨hs,?_⟩
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards with n
  cases n with
  | zero => norm_num
  | succ M => exact (inverse_sq_partial M).trans (sub_le_self _ (by positivity))

lemma log_cube_sum :
    Summable (fun n:ℕ => log ((n:ℝ)+2)/((n:ℝ)+2)^3) ∧
      (∑' n:ℕ, log ((n:ℝ)+2)/((n:ℝ)+2)^3) ≤ 9/32 := by
  have h (n:ℕ) : log ((n:ℝ)+2)/((n:ℝ)+2)^3 ≤ (3/8:ℝ)*(1/((n:ℝ)+2)^2) := by
    have l := log_linear (by positivity : 0 < (n:ℝ)+2)
    calc _ ≤ ((3/8:ℝ)*((n:ℝ)+2))/((n:ℝ)+2)^3 := div_le_div_of_nonneg_right l (by positivity)
         _ = _ := by field_simp
  have hn (n:ℕ) : 0 ≤ log ((n:ℝ)+2)/((n:ℝ)+2)^3 :=
    div_nonneg (log_nonneg (by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])) (by positivity)
  have b := inverse_sq_majorant.1.mul_left (3/8:ℝ)
  have s := Summable.of_nonneg_of_le hn h b
  refine ⟨s,(s.tsum_le_tsum h b).trans ?_⟩
  rw [tsum_mul_left]
  linarith [inverse_sq_majorant.2]

lemma geometric_ratio {t:ℝ} (ht : 2 ≤ t) : 1 / (1 - 1 / √t) ≤ 7/2 := by
  have h' := Real.sq_sqrt (by linarith : 0 ≤ t)
  have hs := Real.sqrt_nonneg t
  have hb : 7/5 < √t := by nlinarith
  have hr : 1/√t ≤ 5/7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply (div_le_iff₀ (by linarith)).mpr;linarith

end ZetaResidue
end

section
open Real Finset Filter
namespace ZetaResidue

lemma coeff_dom (x:ℝ) (hx : 0 ≤ x) (hl : x ≤ 5/8) :
    Summable (fun n:ℕ => x^(n+1)/((n:ℝ)+1)) ∧
      (∑' n:ℕ, x^(n+1)/((n:ℝ)+1)) ≤ 7/6 := by
  let f (n:ℕ) := x^(n+1)/((n:ℝ)+1)
  have geo := hasSum_geometric_of_lt_one hx (by linarith : x<1)
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le (fun n => by dsimp [f];positivity) _ (geo.summable.mul_right x)
    intro n;dsimp [f];rw [pow_succ]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg n (α:=ℝ)])
  refine ⟨hs,?_⟩
  have tail := (summable_nat_add_iff (f:=f) 1).2 hs
  have maj (n:ℕ) : f (n+1) ≤ (x^2/2)*x^n := by
    dsimp [f];push_cast
    rw [show n+1+1 = n+2 by omega,pow_add]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (pow_nonneg hx n)) (Nat.cast_nonneg n (α:=ℝ))]
  have upper := tail.tsum_le_tsum maj (geo.mul_left (x^2/2)).summable
  rw [(geo.mul_left (x^2/2)).tsum_eq] at upper
  change (∑' n, f n) ≤ _
  rw [←hs.sum_add_tsum_nat_add 1]
  simp only [sum_range_one,show f 0=x by simp [f]]
  have b : (x^2/2)*(1-x)⁻¹ ≤ 13/24 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by linarith)]
    nlinarith [mul_self_le_mul_self hx hl]
  linarith

end ZetaResidue
end

section
open Filter Finset Real
open scoped ArithmeticFunction.Moebius
namespace ZetaResidue
noncomputable def weight (x:ℝ) (d:ℕ) : ℝ :=
  ∑ n ∈ d.divisors, ((μ (d/n):ℤ):ℝ)*x^n/n

lemma absolute_weight {x:ℝ} (hx : 0 ≤ x) (hl : x ≤ 5/8) (d:ℕ) :
    ∑ n ∈ d.divisors, |((μ (d/n):ℤ):ℝ)*x^n/n| ≤ 7/6 := by
  let f (n:ℕ) := x^n/(n:ℝ)
  have hs : Summable f := (summable_nat_add_iff (f:=f) 1).mp (by
    simpa only [f,Nat.cast_add,Nat.cast_one] using (coeff_dom x hx hl).1)
  have all : ∑' n, f n ≤ 7/6 := by
    rw [←hs.sum_add_tsum_nat_add 1]
    simpa only [sum_range_one,f,Nat.cast_zero,div_zero,zero_add,Nat.cast_add,Nat.cast_one] using
      (coeff_dom x hx hl).2
  calc
    ∑ n ∈ d.divisors, |((μ (d/n):ℤ):ℝ)*x^n/n| ≤ ∑ n ∈ d.divisors, f n := by
      apply sum_le_sum;intro n _
      have hm : |((μ (d/n):ℤ):ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/n))
      rw [abs_div,abs_mul, abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg hx _) hm) (Nat.cast_nonneg _)
    _ ≤ ∑' n, f n := hs.sum_le_tsum _ (fun n _ => by dsimp [f];positivity)
    _ ≤ _ := all

lemma uniform_weight {x:ℝ} (hx : 0 ≤ x) (hl : x ≤ 5/8) (d:ℕ) :
    |weight x d| ≤ 7/6 :=
  (abs_sum_le_sum_abs ..).trans (absolute_weight hx hl d)

lemma small_weights (x:ℝ) :
    weight x 1=x ∧ weight x 2=x^2/2-x ∧ weight x 3=x^3/3-x ∧
    weight x 4=x^4/4-x^2/2 ∧ weight x 5=x^5/5-x := by
  have h2 : (2:ℕ).divisors={1,2} := by decide
  have h3 : (3:ℕ).divisors={1,3} := by decide
  have h4 : (4:ℕ).divisors={1,2,4} := by decide
  have h5 : (5:ℕ).divisors={1,5} := by decide
  have m2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have m3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have m4 : μ 4 = 0 := by simpa using ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  have m5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [weight,h2,h3,h4,h5,m2,m3,m4,m5] <;> ring

end ZetaResidue
end

section
open scoped Topology
open Filter Set Complex
namespace ZetaResidue

private lemma rate_mul {f g : ℂ → ℂ} {s a b:ℂ}
    (h : HasDerivAt f (a*f s) s) (k : HasDerivAt g (b*g s) s) :
    HasDerivAt (fun z => f z * g z) ((a+b)*(f s*g s)) s := by
  apply (h.mul k).congr_deriv;ring

lemma central {h : riemannZeta (1/2:ℂ) ≠ 0} :
    logDeriv riemannZeta (1/2:ℂ) =
      (Complex.log (2*(Real.pi:ℂ)) + 2*Complex.log 2 + Real.eulerMascheroniConstant + Real.pi/2)/2 := by
  let s := (1/2:ℂ)
  let u := (Real.pi:ℂ)
  let A (z:ℂ) := 2*(2*u)^(-z)*Gamma z*cos (u*z/2)
  have heq : (fun z => riemannZeta (1-z)) =ᶠ[𝓝 s] (fun z => A z * riemannZeta z) := by
    have hs : s ∈ {z:ℂ | 0<z.re ∧ z.re<1} := by norm_num [s]
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds hs] with z hz
    change 0 < z.re ∧ z.re < 1 at hz
    apply riemannZeta_one_sub
    · intro n eq;have e := congrArg Complex.re eq
      simp only [neg_re,natCast_re] at e
      linarith [hz.1,Nat.cast_nonneg n (α:=ℝ)]
    · intro eq;subst z;norm_num at hz
  have one : A s = 1 := by
    have e := heq.self_of_nhds
    have H : 1-s=s := by dsimp [s];ring
    change riemannZeta (1-s)=A s*riemannZeta s at e
    rw [H] at e
    exact (mul_right_cancel₀ h (e.symm.trans (one_mul _).symm))
  have powd : HasDerivAt (fun z:ℂ => (2*u)^(-z))
      ((-Complex.log (2*u))*((2*u)^(-s))) s := by
    have nz : 2*u ≠ 0 := by dsimp [u]; exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')
    apply ((Complex.hasStrictDerivAt_const_cpow (x:=2*u) (y:=-s) (Or.inl nz)).hasDerivAt.comp s
      (hasDerivAt_id s).neg).congr_deriv
    ring
  have gd : HasDerivAt Gamma ((-2*Complex.log 2-Real.eulerMascheroniConstant)*Gamma s) s := by
    have d := Complex.hasDerivAt_Gamma_one_half
    apply d.congr_deriv
    dsimp [s];rw [Gamma_one_half_eq,Real.sqrt_eq_rpow,ofReal_cpow Real.pi_nonneg];push_cast;ring
  have trig : sin (u*s/2) = cos (u*s/2) := by
    have pi4 : u*s/2 = ((Real.pi/4:ℝ):ℂ) := by dsimp [u,s];push_cast;ring
    rw [pi4,←ofReal_sin,←ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have cd : HasDerivAt (fun z:ℂ => cos (u*z/2)) ((-u/2)*cos (u*s/2)) s := by
    apply (((hasDerivAt_id s).const_mul u |>.div_const 2).ccos).congr_deriv
    simp only [id_eq,trig];ring
  have p2 : HasDerivAt (fun z:ℂ => 2*(2*u)^(-z)) ((-Complex.log (2*u))*(2*(2*u)^(-s))) s := by
    apply (powd.const_mul 2).congr_deriv;ring
  have da := rate_mul (rate_mul p2 gd) cd
  have zder := (differentiableAt_riemannZeta (s:=s) (by norm_num [s])).hasDerivAt
  have rhs := da.mul zder
  have H : 1-s=s := by dsimp [s];ring
  have zd' : HasDerivAt riemannZeta (deriv riemannZeta s) (1-s) := by rw [H];exact zder
  have inner : HasDerivAt (fun z:ℂ => 1-z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1:ℂ)
  have lhs' : HasDerivAt (fun z:ℂ => riemannZeta (1-z)) (deriv riemannZeta s*(-1)) s :=
    zd'.comp s inner
  have e := lhs'.unique (rhs.congr_of_eventuallyEq heq)
  change _ = (-Complex.log (2*u)+(-2*Complex.log 2-Real.eulerMascheroniConstant)+ -u/2)*
      A s*riemannZeta s + A s*deriv riemannZeta s at e
  rw [one] at e
  change deriv riemannZeta s / riemannZeta s = _
  apply (div_eq_iff h).mpr
  dsimp [u] at e
  linear_combination (-1/2:ℂ)*e

end ZetaResidue
end

section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace ZetaResidue

def fracCut (x : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => (↑(Int.fract t : ℝ) : ℂ)) x

lemma measurable_fracCut : Measurable fracCut :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

lemma norm_fracCut (x : ℝ) : ‖fracCut x‖ ≤ 1 := by
  by_cases h : 1 < x
  · simpa [fracCut, h, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      using (Int.fract_lt_one x).le
  · simp [fracCut, h]

lemma fracCut_local : LocallyIntegrableOn fracCut (Ioi 0) :=
  (locallyIntegrableOn_const (1:ℝ)).mono measurable_fracCut.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using norm_fracCut t)

lemma fracCut_top : fracCut =O[atTop] fun x:ℝ => x ^ (-(0:ℝ)) :=
  isBigO_of_le _ fun x => by simpa using norm_fracCut x

lemma fracCut_zero (b : ℝ) : fracCut =O[𝓝[>] 0] fun x:ℝ => x ^ (-b) := by
  apply IsBigO.of_bound 1
  filter_upwards [((gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with x hx
  simp [fracCut,not_lt.mpr hx.le]

def fracM (s : ℂ) : ℂ := mellin fracCut (-s)

lemma fracM_diff {s:ℂ} (hs : 0<s.re) : DifferentiableAt ℂ fracM s := by
  exact (mellin_differentiableAt_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)).comp s differentiableAt_id.neg

lemma fracM_integrand (s : ℂ) (t : ℝ) :
    (t:ℂ)^(-s-1) • fracCut t =
      (Ioi (1:ℝ)).indicator (fun x:ℝ => (↑(Int.fract x : ℝ) : ℂ)*(x:ℂ)^(-s-1)) t := by
  by_cases h : 1<t <;> simp [fracCut,h, mul_comm]

lemma fracM_eq (s : ℂ) : fracM s = ∫ t:ℝ in Ioi 1, (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1) := by
  simp_rw [fracM,mellin,fracM_integrand]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]

lemma fracM_integrable {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun t:ℝ => (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1)) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)
  simp only [MellinConvergent,fracM_integrand,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))] at h
  exact h

end ZetaResidue
end

section
open Set Filter MeasureTheory Complex Asymptotics ArithmeticFunction
open scoped Topology
namespace ZetaResidue

lemma floor_zeta {s:ℂ} (hs : 1<s.re) :
    riemannZeta s = s * ∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1)) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  have h (n:ℕ) : (∑ _k ∈ Finset.Icc 1 n, (1:ℂ)) = n := by simp
  convert LSeries_eq_mul_integral (1:ℕ→ℂ) zero_le_one hs (LSeriesSummable_one_iff.mpr hs) ?_ using 1
  · simp [h]
  · simp only [Pi.one_apply,h,Real.rpow_one]
    exact isBigO_of_le _ fun n => by simp

lemma frac_identity_large {s:ℂ} (hs : 1<s.re) :
    riemannZeta₁ s = s - (s-1)*s*fracM s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hp : (-s).re < -1 := by simpa
  have integral_id : (∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1))) =
      (∫ t:ℝ in Ioi 1, (t:ℂ)^(-s)) - fracM s := by
    rw [fracM_eq,← integral_sub (integrableOn_Ioi_cpow_of_lt hp zero_lt_one)
      (fracM_integrable (by linarith))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h0 : 0<t := lt_trans zero_lt_one ht
    have hf : (⌊t⌋₊:ℂ) = (t:ℂ) - (Int.fract t:ℝ) := by
      exact_mod_cast (show (⌊t⌋₊:ℝ)=t-Int.fract t by
        rw [natCast_floor_eq_intCast_floor h0.le,Int.fract];ring)
    have eq : (t:ℂ)^(-s) = (t:ℂ)*(t:ℂ)^(-s-1) := by
      calc
        _ = (t:ℂ)^(1+(-s-1)) := by congr 1;ring
        _ = _ := by rw [cpow_add _ _ (ofReal_ne_zero.mpr h0.ne'),cpow_one]
    dsimp only
    rw [hf,eq,show -(s+1) = -s-1 by ring]
    ring
  rw [integral_Ioi_cpow_of_lt hp zero_lt_one] at integral_id
  simp only [ofReal_one,one_cpow] at integral_id
  have e := floor_zeta hs
  rw [integral_id,riemannZeta_eq_inv_sub_mul hs1] at e
  rw [show -s+1= -(s-1) by ring,neg_div_neg_eq] at e
  field_simp [sub_ne_zero.mpr hs1] at e
  linear_combination e

lemma frac_identity {s:ℂ} (hs : 0<s.re) :
    riemannZeta₁ s = s - (s-1)*s*fracM s := by
  let D := {z:ℂ | 0 < z.re}
  have op : IsOpen D := isOpen_lt continuous_const continuous_re
  have cv : Convex ℝ D := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have H : AnalyticOnNhd ℂ (fun z:ℂ => z-(z-1)*z*fracM z) D := by
    apply DifferentiableOn.analyticOnNhd _ op
    intro z hz
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul
      (fracM_diff hz))).differentiableWithinAt
  have H₁ : AnalyticOnNhd ℂ riemannZeta₁ D := fun z _ => differentiable_riemannZeta₁.analyticAt z
  exact H₁.eqOn_of_preconnected_of_eventuallyEq H
    cv.isPreconnected (show (2:ℂ) ∈ D by norm_num [D])
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re))
      fun _ hz => frac_identity_large hz) hs

lemma zeta_real_strip_negative {r:ℝ} (h0 : 0<r) (h1 : r<1) : (riemannZeta r).re < 0 := by
  have hm : 0 ≤ (fracM r).re := by
    rw [fracM_eq, ← RCLike.re_eq_complex_re, ← integral_re (fracM_integrable (s:=(r:ℂ)) h0)]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have hr : -(r:ℂ)-1 = ((-r-1:ℝ):ℂ) := by push_cast;rfl
    rw [RCLike.re_eq_complex_re,hr,← ofReal_cpow (le_trans zero_le_one ht.le),← ofReal_mul,ofReal_re]
    exact mul_nonneg (Int.fract_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one ht.le) _)
  have hs : (r:ℂ) ≠ 1 := ofReal_ne_one.mpr h1.ne
  rw [riemannZeta_eq_inv_sub_mul hs,frac_identity h0]
  rw [← ofReal_one,← ofReal_sub,← ofReal_inv,← ofReal_mul]
  simp only [mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  apply mul_neg_of_neg_of_pos (inv_lt_zero.mpr (sub_neg.mpr h1))
  nlinarith [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1.le) h0.le) hm]

lemma central_nonzero : riemannZeta (1/2:ℂ) ≠ 0 := by
  have h := zeta_real_strip_negative (r:=(1:ℝ)/2) (by norm_num) (by norm_num)
  have e : (((1:ℝ)/2:ℝ):ℂ) = (1:ℂ)/2 := by norm_num
  rw [e] at h
  intro he
  rw [he] at h; norm_num at h

end ZetaResidue
end

section
open Set Filter MeasureTheory Complex ArithmeticFunction
open scoped Topology ArithmeticFunction.vonMangoldt
namespace ZetaResidue

def mang (n:ℕ) : ℂ := (vonMangoldt n : ℝ)

lemma logD_eq {s:ℂ} (hs : 1<s.re) : logDeriv riemannZeta s = - LSeries mang s := by
  have e := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change _ = - deriv riemannZeta s / riemannZeta s at e
  unfold logDeriv
  change deriv riemannZeta s / riemannZeta s = - LSeries (fun n => (vonMangoldt n:ℝ)) s
  rw [e,neg_div,neg_neg]

lemma logD_nonpos {r:ℝ} (hr : 1<r) : (logDeriv riemannZeta r).re ≤ 0 := by
  have ha : Summable (LSeries.term mang (r:ℂ)) := LSeriesSummable_vonMangoldt (s:=(r:ℂ)) hr
  rw [logD_eq hr, neg_re, neg_nonpos,LSeries,re_tsum ha]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn,mang,← ofReal_natCast,← ofReal_cpow (Nat.cast_nonneg _),
    ← ofReal_div,ofReal_re]
  exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma logD_decay {s:ℂ} (hs : 3 ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ (9/32:ℝ) * 2^(3-s.re) := by
  have ha : Summable (fun n => ‖LSeries.term mang s n‖) :=
    (LSeriesSummable_vonMangoldt (s:=s) (by linarith)).norm
  rw [logD_eq (by linarith : 1<s.re),norm_neg]
  apply (norm_tsum_le_tsum_norm ha).trans
  rw [← ha.sum_add_tsum_nat_add 2, Finset.sum_range_succ,Finset.sum_range_succ]
  simp only [Finset.sum_range_zero,LSeries.term_zero,norm_zero,zero_add,
    LSeries.term_of_ne_zero one_ne_zero,mang,vonMangoldt_apply_one,ofReal_zero,zero_div,norm_zero]
  let c := (2:ℝ)^(3-s.re)
  have hc : 0≤c := by positivity
  have hh (n:ℕ) : ‖LSeries.term mang s (n+2)‖ ≤
      Real.log ((n:ℝ)+2)/((n:ℝ)+2)^3*c := by
    let t := (n:ℝ)+2
    have ht : 2 ≤ t := by dsimp [t];linarith [Nat.cast_nonneg n (α:=ℝ)]
    have pos : 0<t := by linarith
    have L : vonMangoldt (n+2) ≤ Real.log t := by
      simpa [t,Nat.cast_add] using (vonMangoldt_le_log (n:=n+2))
    have hlog := Real.log_nonneg (by linarith : 1≤t)
    rw [LSeries.norm_term_eq,if_neg (by omega),mang,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    push_cast
    change vonMangoldt (n+2) / t^s.re ≤ Real.log t / t^3 * c
    calc
      _ ≤ Real.log t / t^s.re := div_le_div_of_nonneg_right L (Real.rpow_nonneg pos.le _)
      _ = Real.log t / t^3 * t^(3-s.re) := by
        rw [Real.rpow_sub pos,show t^(3:ℝ)=t^3 by exact_mod_cast Real.rpow_natCast t 3];field_simp [pos.ne',(Real.rpow_pos_of_pos pos s.re).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by norm_num) ht (by linarith)) (div_nonneg hlog (by positivity))
  have sumle := ((summable_nat_add_iff 2).2 ha).tsum_le_tsum hh (log_cube_sum.1.mul_right c)
  rw [tsum_mul_right] at sumle
  exact sumle.trans (mul_le_mul_of_nonneg_right log_cube_sum.2 hc)

end ZetaResidue
end

section
open Set Filter Complex
open scoped Topology
namespace ZetaResidue

def layer (x:ℝ) (d:ℕ) (s:ℂ) : ℂ := (weight x d:ℂ) * logDeriv riemannZeta (d*s)

lemma analytic_logD {s:ℂ} (h : s≠1) (h' : riemannZeta s≠0) : AnalyticAt ℂ (logDeriv riemannZeta) s := by
  have H := analyticOn_riemannZeta s (show s∈({1}:Set ℂ)ᶜ from h)
  exact H.deriv.div H h'

lemma layer_diff (x:ℝ) {d:ℕ} {z:ℂ} (h : 1<(d:ℝ)*z.re) : DifferentiableAt ℂ (layer x d) z := by
  have H : 1<((d:ℂ)*z).re := by simpa [mul_re] using h
  have ha := analytic_logD (s:=(d:ℂ)*z)
    (by intro e; rw [e] at H;norm_num at H) (riemannZeta_ne_zero_of_one_lt_re H)
  exact (ha.differentiableAt.comp z (differentiableAt_id.const_mul (d:ℂ))).const_mul _

lemma layer_le {x:ℝ} (hx:0≤x) (hx':x≤5/8) {d:ℕ} {s:ℂ} (h : 3 ≤ (d:ℝ)*s.re) :
    ‖layer x d s‖ ≤ (7/6 * (9/32):ℝ) * 2^(3-d*s.re) := by
  have eq : ((d:ℂ)*s).re = (d:ℝ)*s.re := by simp [mul_re]
  have H := logD_decay (s:=(d:ℂ)*s) (eq ▸ h)
  rw [eq] at H
  rw [layer,norm_mul,norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (uniform_weight hx hx' d) H (norm_nonneg _) (by norm_num)

lemma uniform_majorant {x:ℝ} (hx:0≤x) (hx':x≤5/8) (n:ℕ) {s:ℂ} (hs : 1/3<s.re) :
    ‖layer x (n+9) s‖ ≤ (7/6 * (9/32):ℝ) * ((2:ℝ)^(-(1:ℝ)/3))^n := by
  have h : ((n+9:ℕ):ℝ)*(1/3) ≤ ((n+9:ℕ):ℝ)*s.re := mul_le_mul_of_nonneg_left hs.le (by positivity)
  push_cast at h ⊢
  apply (layer_le hx hx' (d:=n+9) (s:=s) (by push_cast;linarith [Nat.cast_nonneg n (α:=ℝ)])).trans
  gcongr
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

lemma geom_sum (r:ℝ) (hr:0<r) : Summable (fun n:ℕ => (7/6*(9/32):ℝ)*((2:ℝ)^(-r))^n) := by
  apply Summable.mul_left
  exact (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hr))).summable

def regularTail (x:ℝ) (s:ℂ) : ℂ := ∑' n:ℕ,layer x (n+3) s

lemma regularTail_summable {x:ℝ} (hx:0≤x) (hx':x≤5/8) {s:ℂ} (hs:1/3<s.re) :
    Summable (fun n:ℕ => layer x (n+3) s) := by
  apply (summable_nat_add_iff 6).mp
  change Summable (fun n:ℕ => layer x (n+9) s)
  apply Summable.of_norm_bounded (geom_sum (1/3) (by norm_num))
  exact fun n => by simpa only [neg_div] using uniform_majorant hx hx' n hs

lemma regularTail_diff {x:ℝ} (hx:0≤x) (hx':x≤5/8) {s:ℂ} (hs:1/3<s.re) :
    DifferentiableAt ℂ (regularTail x) s := by
  let D := {z:ℂ | 1/3<z.re}
  have hD : IsOpen D := isOpen_lt continuous_const continuous_re
  have diff (n:ℕ) : DifferentiableOn ℂ (layer x (n+3)) D := by
    intro z hz
    change 1/3<z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply layer_diff
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (show 0≤z.re by linarith)]
  have hi : DifferentiableOn ℂ (fun z => ∑' n:ℕ, layer x (n+9) z) D := by
    apply Complex.differentiableOn_tsum_of_summable_norm (geom_sum (1/3) (by norm_num))
      (fun n => diff (n+6)) hD
    exact fun n z hz => by simpa only [neg_div] using uniform_majorant hx hx' n hz
  have hlo : DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range 6,layer x (n+3) z) D :=
    DifferentiableOn.fun_sum fun n _ => diff n
  apply ((hlo.add hi).differentiableAt (hD.mem_nhds hs)).congr_of_eventuallyEq
  filter_upwards [hD.mem_nhds hs] with z hz
  exact ((regularTail_summable hx hx' hz).sum_add_tsum_nat_add 6).symm

end ZetaResidue
end

section
open Set Filter Complex
open scoped Topology
namespace ZetaResidue

def x0 : ℝ := Real.exp (-(1:ℝ)/2)
def center : ℂ := 1/2

lemma x0_range : 0 ≤ x0 ∧ x0 ≤ 5/8 := ⟨(Real.exp_pos _).le,half_exp_bounds.2.le⟩

lemma tail_six_bound :
    ‖∑' n:ℕ, layer x0 (n+6) center‖ ≤ 147/128 := by
  let q : ℝ := 2^(-(1:ℝ)/2)
  have sum := geom_sum (1/2) (by norm_num)
  have hb (n:ℕ) : ‖layer x0 (n+6) center‖ ≤ (7/6*(9/32):ℝ)*q^n := by
    have h : 3 ≤ ((n+6:ℕ):ℝ)*center.re := by
      norm_num [center,Nat.cast_add];linarith [Nat.cast_nonneg n (α:=ℝ)]
    apply (layer_le x0_range.1 x0_range.2 h).trans_eq
    dsimp only [q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 2
    norm_num [center,Nat.cast_add];ring
  have hq : 0 ≤ q := by positivity
  have hq' : q<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have eq : q=1/Real.sqrt 2 := by
    dsimp [q];rw [neg_div, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow];simp only [one_div]
  have sum' : Summable (fun n:ℕ => (7/6*(9/32):ℝ)*q^n) := by simpa [q,neg_div] using sum
  have normsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb sum'
  apply (norm_tsum_le_tsum_norm normsum).trans
  apply (normsum.tsum_le_tsum hb sum').trans
  rw [tsum_mul_left,(hasSum_geometric_of_lt_one hq hq').tsum_eq,eq]
  linarith only [show (1-1/Real.sqrt 2)⁻¹ ≤ 7/2 by simpa only [one_div] using geometric_ratio (t:=2) le_rfl]

lemma mid_weights (d:ℕ) (h : d∈Finset.Icc 3 5) : weight x0 d ≤ 0 := by
  obtain ⟨_,_,a,b,c⟩ := small_weights x0
  have x := x0_range
  have u : x0 ≤ 1 := by linarith [x.2]
  have P (n:ℕ) : x0^n ≤ 1 := pow_le_one₀ x.1 u
  have Q (n:ℕ) : x0^(n+1) ≤ x0 := by rw [pow_succ]; exact mul_le_of_le_one_left x.1 (P n)
  have h4 : x0^4 ≤ x0^2 := by
    rw [show 4=2+2 by decide,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (P 2)
  obtain ⟨hd,hd'⟩ := Finset.mem_Icc.mp h
  interval_cases d
  · rw [a];have k : x0^3 ≤ x0 := Q 2;linarith [x.1]
  · rw [b];linarith [sq_nonneg x0]
  · rw [c];have k : x0^5 ≤ x0 := Q 4;linarith [x.1]

lemma mid_pos (d:ℕ) (h : d∈Finset.Icc 3 5) : 0 ≤ (layer x0 d center).re := by
  have hd := (Finset.mem_Icc.mp h).1
  have hr : (1:ℝ)<(d:ℝ)/2 := by
    have hh : (2:ℝ)<d := by exact_mod_cast (show 2<d by omega)
    linarith
  have e : (d:ℂ)*center = (((d:ℝ)/2:ℝ):ℂ) := by dsimp [center];push_cast;ring
  simp only [layer,e,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (mid_weights _ h) (logD_nonpos hr)

lemma lead_center :
    49/40 < (layer x0 1 center + (weight x0 2:ℂ)*Real.eulerMascheroniConstant).re := by
  have g0 := Real.one_half_lt_eulerMascheroniConstant
  have g1 := Real.eulerMascheroniConstant_lt_two_thirds
  have main := main_contribution (γ:=Real.eulerMascheroniConstant) (by linarith) (by linarith)
  obtain ⟨a,b,_⟩ := small_weights x0
  have hep : Complex.log (2*(Real.pi:ℂ)) = ((Real.log 2 + Real.log Real.pi:ℝ):ℂ) := by
    rw [← Real.log_mul (by norm_num) Real.pi_pos.ne',ofReal_log (by positivity)]
    push_cast;rfl
  have he2 : Complex.log 2 = ((Real.log 2:ℝ):ℂ) := by norm_cast
  have e : layer x0 1 center + (weight x0 2:ℂ)*Real.eulerMascheroniConstant =
      ((x0/2*(Real.log Real.pi+3*Real.log 2+Real.pi/2) +
        (x0^2-x0)*Real.eulerMascheroniConstant/2:ℝ):ℂ) := by
    simp only [layer,Nat.cast_one,one_mul,center,central (h:=central_nonzero),hep,he2,a,b]
    push_cast
    ring
  rw [e,ofReal_re]
  exact main

def residueValue : ℂ := layer x0 1 center + (weight x0 2:ℂ)*Real.eulerMascheroniConstant +
    regularTail x0 center

lemma residue_pos : 1/16 < residueValue.re := by
  have hs := regularTail_summable x0_range.1 x0_range.2 (s:=center) (by norm_num [center])
  rw [residueValue,regularTail,← hs.sum_add_tsum_nat_add 3]
  have h0 : 0 ≤ (∑ n ∈ Finset.range 3, layer x0 (n+3) center).re := by
    simp only [re_sum];apply Finset.sum_nonneg
    intro n hn
    exact mid_pos _ (Finset.mem_Icc.mpr ⟨by omega,by have := Finset.mem_range.mp hn;omega⟩)
  let t := ∑' n:ℕ,layer x0 (n+6) center
  have hn : -(147/128:ℝ) ≤ t.re := by
    linarith [neg_abs_le t.re,abs_re_le_norm t,tail_six_bound]
  change _ < (_ + ((∑ n ∈ Finset.range 3, layer x0 (n+3) center) + t)).re
  have lead := lead_center
  simp only [add_re] at lead ⊢
  linarith only [lead,hn,h0]

end ZetaResidue
end

section
open Set Filter Complex
open scoped Topology ArithmeticFunction.Moebius
namespace ZetaResidue

def degree (p:ℕ×ℕ) : ℕ := p.1*p.2
def fiber (d:ℕ) : Set (ℕ×ℕ) := degree ⁻¹' {d}
def piece (s:ℂ) (p:ℕ×ℕ) : ℂ :=
    (((μ p.1:ℤ):ℝ)*x0^p.2/p.2:ℝ) * logDeriv riemannZeta (degree p*s)

lemma zero_piece (s:ℂ) {p:ℕ×ℕ} (h:degree p=0) : piece s p=0 := by
  rcases p with ⟨m,n⟩
  change m*n=0 at h
  rcases Nat.mul_eq_zero.mp h with rfl|rfl <;> simp [piece,degree]

lemma fiber_reduce {E:Type*} [NormedAddCommGroup E] (f:ℕ×ℕ → E)
    (hzero : ∀ p,degree p=0 → f p=0) (d:ℕ) :
    (∑' p : fiber d, f p.1) = ∑ n ∈ d.divisors, f (d/n,n) := by
  by_cases hd : d=0
  · subst d
    have hh (p:fiber 0) : f p.1=0 := hzero _ p.2
    simp [hh]
  · have eq : fiber d = (d.divisorsAntidiagonal : Set (ℕ×ℕ)) := by ext p;simp [fiber,degree,hd]
    rw [eq,Finset.tsum_subtype']
    exact Nat.sum_divisorsAntidiagonal' (fun m n => f (m,n))

lemma fiber_norm (d:ℕ) (s:ℂ) :
    (∑' p:fiber d, ‖piece s p.1‖) ≤ (7/6:ℝ)*‖logDeriv riemannZeta (d*s)‖ := by
  rw [fiber_reduce (fun p => ‖piece s p‖) (fun p hp => by simp [zero_piece s hp])]
  apply le_trans _ (mul_le_mul_of_nonneg_right (absolute_weight x0_range.1 x0_range.2 d) (norm_nonneg _))
  rw [Finset.sum_mul]
  apply le_of_eq;apply Finset.sum_congr rfl
  intro n hn
  have h : d/n*n=d := Nat.div_mul_cancel (Nat.mem_divisors.mp hn).1
  simp only [piece,degree,h,norm_mul,norm_real,Real.norm_eq_abs]

lemma fiber_value (d:ℕ) (s:ℂ) : (∑' p:fiber d, piece s p.1) = layer x0 d s := by
  rw [fiber_reduce (piece s) (fun p => zero_piece _) ,layer,weight,ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro n hn
  have h : d/n*n=d := Nat.div_mul_cancel (Nat.mem_divisors.mp hn).1
  simp only [piece,degree,h]

lemma each_fiber_summable (s:ℂ) (d:ℕ) : Summable (fun p:fiber d => ‖piece s p.1‖) := by
  by_cases h:d=0
  · subst d; simpa [show ∀ p:fiber 0, piece s p.1=0 from fun p => zero_piece s p.2] using
      (summable_zero : Summable (fun _:fiber 0 => (0:ℝ)))
  · have eq : fiber d = (d.divisorsAntidiagonal : Set (ℕ×ℕ)) := by ext p;simp [fiber,degree,h]
    rw [eq]; exact (hasSum_fintype _).summable

lemma piece_summable {s:ℂ} (hs:1/3<s.re) : Summable (piece s) := by
  apply summable_norm_iff.mp
  apply (summable_partition (f:=fun p => ‖piece s p‖) (fun _ => norm_nonneg _)
    (s:=fiber) (fun p => ⟨degree p,rfl,fun _ h => Eq.symm h⟩)).mpr
  refine ⟨each_fiber_summable s, (summable_nat_add_iff 9).mp ?_⟩
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) _
    (geom_sum (1/3) (by norm_num))
  intro n
  apply (fiber_norm (n+9) s).trans
  have h : ((n+9:ℕ):ℝ)*(1/3) ≤ ((n+9:ℕ):ℝ)*s.re := mul_le_mul_of_nonneg_left hs.le (by positivity)
  have he : (((n+9:ℕ):ℂ)*s).re = ((n:ℝ)+9)*s.re := by simp [mul_re]
  push_cast at h
  have large := logD_decay (s:=((n+9:ℕ):ℂ)*s) (by rw [he];linarith [Nat.cast_nonneg n (α:=ℝ)])
  rw [he] at large
  apply (mul_le_mul_of_nonneg_left large (by norm_num : (0:ℝ) ≤ 7/6)).trans
  rw [← mul_assoc,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  gcongr <;> linarith

def original (s:ℂ) := ∑' m:ℕ, ∑' n:ℕ, piece s (m,n)

lemma original_eq_sum {s:ℂ} (hs:1/3<s.re) : original s = ∑' d:ℕ, layer x0 d s := by
  have h := piece_summable hs
  have hf := h.hasSum.tsum_fiberwise degree
  change HasSum (fun d => ∑' p:fiber d, piece s p.1) _ at hf
  simp only [fiber_value] at hf
  exact h.tsum_prod.symm.trans hf.tsum_eq.symm

lemma original_eq_tail {s:ℂ} (hs:1/3<s.re) :
    original s = layer x0 1 s + layer x0 2 s + regularTail x0 s := by
  rw [original_eq_sum hs]
  have h : Summable (fun d => layer x0 d s) := (summable_nat_add_iff 3).mp
    (regularTail_summable x0_range.1 x0_range.2 hs)
  rw [← h.sum_add_tsum_nat_add 3]
  simp [Finset.sum_range_succ,layer,weight,regularTail,add_assoc]

end ZetaResidue
end

section
open Filter Set Complex MeasureTheory Metric
open scoped Topology Real
namespace ZetaResidue

def correction : ℂ := (weight x0 2:ℂ)/2
def regular (s:ℂ) : ℂ := layer x0 1 s + (weight x0 2:ℂ)*logDeriv riemannZeta₁ (2*s) + regularTail x0 s

lemma correction_formula : correction = 1/(4*(Real.exp 1:ℂ)) - 1/(2*(Real.sqrt (Real.exp 1):ℂ)) := by
  have eq1 : x0=1/Real.sqrt (Real.exp 1) := by
    rw [x0,neg_div,Real.exp_neg,Real.sqrt_eq_rpow,← Real.exp_mul]
    simp [one_div]
  have eq2 : x0^2=1/Real.exp 1 := by
    rw [x0,sq,← Real.exp_add,show -(1:ℝ)/2 + -1/2 = -1 by norm_num, Real.exp_neg,one_div]
  obtain ⟨_,h,_⟩ := small_weights x0
  rw [correction,h,eq2,eq1]
  push_cast
  ring

lemma regular_analytic : AnalyticAt ℂ regular center := by
  have htail : AnalyticAt ℂ (regularTail x0) center := by
    let D := {z:ℂ|1/3<z.re}
    have op : IsOpen D := isOpen_lt continuous_const continuous_re
    exact DifferentiableOn.analyticAt (s:=D) (fun z hz =>
      (regularTail_diff x0_range.1 x0_range.2 hz).differentiableWithinAt)
      (op.mem_nhds (by norm_num [D,center]))
  have H₁ : AnalyticAt ℂ (layer x0 1) center := by
    have L := analytic_logD (s:=center) (by norm_num [center]) central_nonzero
    have he : layer x0 1 = fun z:ℂ => (weight x0 1:ℂ)*logDeriv riemannZeta z := by funext z;simp [layer]
    rw [he];exact (analyticAt_const (v:=(weight x0 1:ℂ))).mul L
  have H₂ : AnalyticAt ℂ (logDeriv riemannZeta₁) (2*center) := by
    have E : 2*center=1 := by norm_num [center]
    rw [E]
    exact (differentiable_riemannZeta₁.analyticAt 1).deriv.div
      (differentiable_riemannZeta₁.analyticAt 1) (by simp)
  have h2 : AnalyticAt ℂ (fun z:ℂ => 2*z) center := analyticAt_const.mul analyticAt_id
  exact (H₁.add (analyticAt_const.mul (H₂.comp h2))).add htail

lemma regular_center : regular center = residueValue := by
  simp [regular,center,residueValue,logDeriv_apply,deriv_riemannZeta₁_one]

lemma regular_eq :
    ∀ᶠ z in 𝓝[≠] center, regular z = original z + correction/(z-center) := by
  have T : Tendsto (fun z:ℂ => 2*z) (𝓝[≠] center) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have e : 2*center=1 := by norm_num [center]
      rw [←e];exact (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      change z≠center at hz
      change 2*z≠1
      exact fun h => hz (by unfold center;linear_combination h/2)
  have high : ∀ᶠ z in 𝓝 center, 1/3<z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num [center])
  filter_upwards [T.eventually log_deriv_riemannZeta_eq_neg_inv_sub_add,
    high.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with z hz hz' hn
  change z ≠ center at hn
  change logDeriv riemannZeta (2*z) = -(2*z-1)⁻¹ + logDeriv riemannZeta₁ (2*z) at hz
  rw [original_eq_tail hz',regular,correction,layer,layer]
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,hz]
  have eq : 2*z-1=2*(z-center) := by unfold center;ring
  rw [eq,mul_inv_rev]
  ring

lemma primitive_exists : ∃ P:ℂ→ℂ, ∀ᶠ z in 𝓝 center, HasDerivAt P (regular z) z := by
  obtain ⟨r,hr,H⟩ := regular_analytic.exists_ball_analyticOnNhd
  obtain ⟨P,hP⟩ := H.differentiableOn.isExactOn_ball
  exact ⟨P,Filter.mem_of_superset (ball_mem_nhds _ hr) hP⟩

lemma circle_residue {P:ℂ→ℂ} (hP : ∀ᶠ z in 𝓝 center, HasDerivAt P (regular z) z) :
    ∀ᶠ r:ℝ in 𝓝[>] 0,
      (∮ z in C(center,r), P z/(z-center)^2) = (2*(Real.pi:ℂ)*I)*residueValue := by
  obtain ⟨R,hR,hPR⟩ := Metric.mem_nhds_iff.mp hP
  have hh := (hP.self_of_nhds).deriv
  rw [regular_center] at hh
  filter_upwards [eventually_mem_nhdsWithin,(gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hR'
  have hd : DifferentiableOn ℂ P (closedBall center r) := fun z hz =>
    (hPR (closedBall_subset_ball hR' hz)).differentiableAt.differentiableWithinAt
  have e := hd.deriv_eq_smul_circleIntegral (show 0<r from hr)
  rw [hh] at e
  have he (z:ℂ) : P z/(z-center)^2 = (1/(z-center)^2) • P z := by rw [smul_eq_mul,one_div,div_eq_mul_inv,mul_comm]
  simpa only [he,smul_eq_mul] using e

end ZetaResidue
end

section
open Complex Set Filter
open scoped Topology ArithmeticFunction.Moebius
namespace ZetaResidue
open OMA.S_mo_386245

lemma exp_power (n:ℕ) : x0^n = Real.exp (-(n:ℝ)/2) := by
  rw [x0,←Real.exp_nat_mul];congr 1;ring

lemma source_term (s:ℂ) (p:ℕ×ℕ) : term s p = piece s p := by
  simp [term,piece,degree,exp_power]

lemma source_F : F = original := by
  funext s;unfold F original;simp only [source_term]

lemma source_weight (d:ℕ) : a d = weight x0 d := by simp [a,weight,exp_power]

lemma source_value : value = residueValue := by
  have H (n:ℕ) : ((n+3:ℕ):ℂ)*center = ((n:ℂ)+3)/2 := by unfold center;push_cast;ring
  unfold value residueValue regularTail
  apply congrArg₂ (·+·)
  · simp only [source_weight,layer,Nat.cast_one,one_mul,center,central (h:=central_nonzero)];ring
  · apply tsum_congr;intro n
    rw [source_weight,layer,H]

lemma logD_real_im {r:ℝ} (hr:1<r) : (logDeriv riemannZeta r).im=0 := by
  have ha : Summable (LSeries.term mang (r:ℂ)) := ArithmeticFunction.LSeriesSummable_vonMangoldt hr
  rw [logD_eq hr,neg_im,LSeries,im_tsum ha]
  have hh (n:ℕ) : (LSeries.term mang (r:ℂ) n).im=0 := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    rw [LSeries.term_of_ne_zero hn,mang,← ofReal_natCast,← ofReal_cpow (Nat.cast_nonneg _),← ofReal_div,ofReal_im]
  simp [hh]

lemma residue_real : residueValue.im = 0 := by
  have hs := regularTail_summable x0_range.1 x0_range.2 (s:=center) (by norm_num [center])
  have H (n:ℕ) : (layer x0 (n+3) center).im=0 := by
    have h : (1:ℝ) < ((n:ℝ)+3)/2 := by linarith [Nat.cast_nonneg n (α:=ℝ)]
    have e : ((n+3:ℕ):ℂ)*center = ((((n:ℝ)+3)/2:ℝ):ℂ) := by unfold center;push_cast;ring
    rw [layer,e,mul_im,logD_real_im h];simp
  have hep : Complex.log (2*(Real.pi:ℂ)) = ((Real.log (2*Real.pi):ℝ):ℂ) := by rw [ofReal_log (by positivity)];push_cast;rfl
  have he2 : Complex.log 2 = ((Real.log 2:ℝ):ℂ) := by norm_cast
  have h1 : (layer x0 1 center).im = 0 := by
    simp only [layer,Nat.cast_one,one_mul,center,central (h:=central_nonzero),hep,he2]
    have e : (2:ℂ)=((2:ℝ):ℂ) := by norm_num
    rw [e];norm_cast
  rw [residueValue,add_im,add_im,regularTail,im_tsum hs]
  simp [H,h1,mul_im]

lemma primitive_log {P:ℂ→ℂ} (hP : ∀ᶠ z in 𝓝 center, HasDerivAt P (regular z) z) :
    ∀ᶠ z in 𝓝[≠] center, z-center∈slitPlane →
      HasDerivAt (fun w => P w - kappa*Complex.log (w-center)) (F z) z := by
  filter_upwards [hP.filter_mono nhdsWithin_le_nhds,regular_eq] with z hz he hsl
  have hl := ((hasDerivAt_id z).sub_const center).clog hsl
  apply (hz.sub (hl.const_mul kappa)).congr_deriv
  rw [he,source_F,kappa,← correction_formula]
  simp only [id_eq,div_eq_mul_inv,one_mul];ring

end ZetaResidue
end

section
open Set Filter Complex
open scoped Topology
namespace OMA.S_mo_386245

theorem complete :
    (∀ s:ℂ, 1/3<s.re → Summable (term s)) ∧
    value.im=0 ∧ 1/16<value.re ∧
    ∃ H:ℂ→ℂ, AnalyticAt ℂ H (1/2) ∧ H (1/2)=value ∧
      (∀ᶠ z in 𝓝[≠] (1/2:ℂ), H z = F z + kappa/(z-1/2)) ∧
      (∃ P:ℂ→ℂ, ∀ᶠ z in 𝓝 (1/2:ℂ), HasDerivAt P (H z) z) ∧
      ∀ P:ℂ→ℂ, (∀ᶠ z in 𝓝 (1/2:ℂ), HasDerivAt P (H z) z) →
        (∀ᶠ z in 𝓝[≠] (1/2:ℂ), z-1/2∈slitPlane →
          HasDerivAt (fun w => P w - kappa*Complex.log (w-1/2)) (F z) z) ∧
        ∀ᶠ r:ℝ in 𝓝[>] 0,
          (∮ z in C((1/2:ℂ),r), P z/(z-1/2)^2) = (2*(Real.pi:ℂ)*I)*value := by
  open ZetaResidue in
  refine ⟨?_,source_value ▸ residue_real,source_value ▸ residue_pos,regular,regular_analytic,
    regular_center.trans source_value.symm,?_,primitive_exists,?_⟩
  · intro s hs
    exact (ZetaResidue.piece_summable hs).congr fun p => (ZetaResidue.source_term s p).symm
  · simpa only [ZetaResidue.center,ZetaResidue.source_F,kappa,← ZetaResidue.correction_formula] using ZetaResidue.regular_eq
  · intro P hP
    exact ⟨ZetaResidue.primitive_log hP, ZetaResidue.source_value ▸ ZetaResidue.circle_residue hP⟩

end OMA.S_mo_386245
end

theorem OMA.solution : type_of% @OMA.S_mo_386245.main := OMA.S_mo_386245.complete
