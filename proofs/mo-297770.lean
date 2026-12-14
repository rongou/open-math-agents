import OMAStatements.S_mo_297770

/-!
# A smooth Chebyshev series with subexponential truncation error

Take r_j = 1 - 1/(j+2) and weights w_j = 2^(-j). Our response is the real
part of a convergent mixture of rational kernels B_j/(1+i A_j x), with
A_j = 2r_j/(1-r_j^2) and B_j = (1+r_j^2)/(1-r_j^2). Every derivative
converges uniformly on the entire real line. The Chebyshev recurrence
identifies the absolute size of the even coefficients, up to normalization,
as the positive sums of w_j r_j^(2n). For any q < 1 a fixed r_j > q gives
a lower bound on every sufficiently late truncation error. Completeness
follows by polynomial approximation of continuous functions on [-1,1] and
density of bounded continuous functions in the corresponding L2 space.
-/

noncomputable section
namespace OMA.S_mo_297770

section
open Filter Set Real
open scoped Topology

def r (j : ℕ) : ℝ := 1 - ((j : ℝ) + 2)⁻¹

def weight (j : ℕ) : ℝ := (1/2 : ℝ)^j

def coeff (n : ℕ) : ℝ := ∑' j, weight j * r j^(2*n)

theorem r_pos (j : ℕ) : 0 < r j := by
  unfold r
  have h : 1 < (j:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem r_lt (j : ℕ) : r j < 1 := by
  unfold r
  exact sub_lt_self _ (inv_pos.mpr (by positivity))

theorem r_limit : Tendsto r atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have u : Tendsto (fun j : ℕ => ((j:ℝ)+2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h
  have l : Tendsto (fun j : ℕ => (1:ℝ) - ((j:ℝ)+2)⁻¹) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub u
  rw [sub_zero] at l
  exact l

theorem summable_terms (n : ℕ) : Summable (fun j => weight j*r j^(2*n)) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (by unfold weight; positivity) (pow_nonneg (r_pos _).le _))
      (fun j => show weight j * r j^(2*n) ≤ weight j by
        apply mul_le_of_le_one_right (by unfold weight; positivity)
        exact pow_le_one₀ (r_pos _).le (r_lt _).le)
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem coeff_lower (j n : ℕ) : weight j*r j^(2*n) ≤ coeff n :=
  (summable_terms n).le_tsum j (fun i _ => mul_nonneg (by unfold weight; positivity) (pow_nonneg (r_pos _).le _))

end

section
open Real Filter Set
open scoped Topology ContDiff

def denom (a x : ℝ) : ℂ := 1 + (Complex.I * a) * x

theorem one_le_norm_denom (a x : ℝ) : 1 ≤ ‖denom a x‖ := by
  have h := Complex.abs_re_le_norm (denom a x)
  simpa [denom,Complex.add_re,Complex.mul_re,Complex.mul_im] using h

theorem denom_ne (a x : ℝ) : denom a x ≠ 0 := by
  intro h
  have ht := one_le_norm_denom a x
  rw [h,norm_zero] at ht
  linarith

theorem denom_hasDerivAt (a x : ℝ) : HasDerivAt (denom a) (Complex.I*a) x := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) x := Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one,id_eq] using! ((h.const_mul (Complex.I*(a:ℂ))).const_add (1:ℂ))

def kernel (a x : ℝ) : ℂ := (denom a x)⁻¹

theorem kernel_smooth (a : ℝ) : ContDiff ℝ ∞ (kernel a) := by
  unfold kernel
  apply ContDiff.inv
  · exact contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · exact denom_ne a

theorem kernel_deriv_formula (a : ℝ) (k : ℕ) :
    iteratedDeriv k (kernel a) = fun x =>
      (k.factorial:ℂ)*(-(Complex.I*a))^k / (denom a x)^(k+1) := by
  induction k with
  | zero => ext x; simp [kernel, one_div]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    have hn := denom_ne a x
    let b := Complex.I*(a:ℂ)
    have hl : HasDerivAt (fun z : ℂ => 1+b*z) b (x:ℂ) := by
      simpa only [mul_one,id_eq] using! (((hasDerivAt_id (x:ℂ)).const_mul b).const_add (1:ℂ))
    have hc := (hasDerivAt_const (x:ℂ) ((k.factorial:ℂ)*(-b)^k)).fun_div
      (hl.fun_pow (k+1)) (pow_ne_zero _ hn)
    have hd := hc.comp_ofReal
    rw [show deriv (fun x : ℝ => (k.factorial:ℂ) * (-(Complex.I*a))^k / (denom a x)^(k+1)) x = _ from hd.deriv]
    change (0 * (denom a x)^(k+1) - ((k.factorial:ℂ)*(-b)^k) * ((↑(k+1):ℂ) * denom a x^(k+1-1) * b)) / ((denom a x)^(k+1))^2 = _
    dsimp only [b]
    push_cast
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (-(Complex.I*(a:ℂ)))]
    field_simp
    ring

theorem kernel_deriv_bound (a : ℝ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (kernel a) x‖ ≤ k.factorial*|a|^k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,kernel_deriv_formula]
  simp only [norm_div,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs, Complex.norm_natCast]
  exact div_le_self (by positivity) (one_le_pow₀ (one_le_norm_denom _ _))

end

section
open Real Filter Set
open scoped Topology ContDiff

def pref (j : ℕ) := (1 + r j^2)/(1-r j^2)

def slope (j : ℕ) := (2*r j)/(1-r j^2)

def bound (j : ℕ) : ℝ := 2*((j:ℝ)+2)

def summand (j : ℕ) (x : ℝ) : ℂ := (weight j * pref j : ℝ) * kernel (slope j) x

def value (x : ℝ) : ℝ := (∑' j, summand j x).re

theorem parameters (j : ℕ) :
    0 ≤ pref j ∧ pref j ≤ bound j ∧ 0 ≤ slope j ∧ slope j ≤ bound j := by
  have hj : 0 < (j:ℝ)+2 := by positivity
  have hr := r_pos j
  have hu := r_lt j
  have hd : 0 < 1 - r j ^ 2 := by nlinarith [sq_nonneg (1-r j),mul_pos (sub_pos.mpr hu) (show 0 < 1+r j by positivity)]
  have hh : (1-r j)*((j:ℝ)+2)=1 := by unfold r; field_simp; ring
  have ge : 1 ≤ ((j:ℝ)+2)*(1-r j^2) := by
    calc
      1 ≤ 1+r j := by linarith
      _ = ((1-r j)*((j:ℝ)+2))*(1+r j) := by rw [hh,one_mul]
      _ = _ := by ring
  refine ⟨div_nonneg (by positivity) hd.le, (div_le_iff₀ hd).mpr ?_,
    div_nonneg (by positivity) hd.le, (div_le_iff₀ hd).mpr ?_⟩ <;> unfold bound <;> nlinarith

theorem envelope_summable (k : ℕ) : Summable (fun j => (k.factorial:ℝ)*weight j*bound j^(k+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (k+1) (r := (1/2:ℝ)) (by norm_num)
  have hshift := (summable_nat_add_iff 2).mpr h
  apply (hshift.mul_left ((k.factorial:ℝ)*2^(k+1)*4)).congr
  intro j
  simp [weight,bound, pow_add, mul_pow, Nat.cast_add]
  ring

theorem mixture_smooth : ContDiff ℝ ∞ value := by
  apply Complex.reCLM.contDiff.comp
  apply contDiff_tsum (v:=fun k j => (k.factorial:ℝ)*weight j*bound j^(k+1))
  · intro j
    exact contDiff_const.mul (kernel_smooth _)
  · intro k _
    exact envelope_summable k
  · intro k j x _
    obtain ⟨hp,hpb,hs,hsb⟩ := parameters j
    have hw : 0 ≤ weight j := by unfold weight; positivity
    have hb : 0 ≤ bound j := by unfold bound; positivity
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold summand
    rw [iteratedDeriv_const_mul _ ((contDiff_infty.mp (kernel_smooth _) k).contDiffAt),norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hp)]
    have hder := kernel_deriv_bound (slope j) k x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, abs_of_nonneg hs] at hder
    calc
      _ ≤ (weight j * bound j) * ((k.factorial:ℝ)*bound j^k) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpb hw) (hder.trans ?_) (norm_nonneg _) (mul_nonneg hw hb)
        gcongr
      _ = _ := by ring

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev
open scoped Topology

theorem cheb_bound (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 :=
  abs_eval_T_real_le_one _ hx

theorem cheb_rec (n : ℕ) (x : ℝ) : cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by
  simp only [cheb, Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,T_add_two,eval_sub,eval_mul,eval_ofNat,eval_X]

theorem cheb_even (n : ℕ) (x : ℝ) : cheb (2*n) x = cheb n (2*x^2-1) := by
  simp only [cheb,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (2:ℤ),T_mul,eval_comp,T_two]
  congr 1
  simp

theorem cheb_geometric {x t : ℝ} (hx : |x| ≤ 1) (ht : |t| < 1) :
    (1-2*t*x+t^2)*(∑' n : ℕ, t^n*cheb n x) = 1-t*x := by
  let f (n : ℕ) := t^n*cheb n x
  have hs : Summable f := by
    apply Summable.of_norm_bounded (g:=fun n : ℕ => |t|^n)
      (summable_geometric_of_lt_one (abs_nonneg _) ht)
    intro n
    simpa [f,abs_mul] using mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) n) (cheb_bound n hx)
  have h1 := (summable_nat_add_iff 1).mpr hs
  have h2 := (summable_nat_add_iff 2).mpr hs
  have hrec (n : ℕ) : f (n+2)= (2*t*x)*f (n+1)-t^2*f n := by
    simp only [f,cheb_rec,pow_add,pow_one]
    ring
  have hsum : (∑' n, f (n+2)) = (2*t*x)*(∑' n, f (n+1))-t^2*(∑' n,f n) := by
    simp_rw [hrec]
    rw [((h1.mul_left _).tsum_sub (hs.mul_left _)),tsum_mul_left,tsum_mul_left]
  have u := hs.sum_add_tsum_nat_add 1
  have v := hs.sum_add_tsum_nat_add 2
  have hzero : f 0 = 1 := by simp [f,cheb]
  have hone : f 1 = t*x := by simp [f,cheb]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hzero,hone] at u v
  change (1-2*t*x+t^2)*(∑' n, f n)=1-t*x
  linear_combination hsum - v + (2*t*x)*u

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev
open scoped Topology

def mass (j n : ℕ) : ℝ := weight j * (r j^2)^n

def component (j n : ℕ) (x : ℝ) : ℝ := mass j n * (-1:ℝ)^n * cheb (2*n) x

theorem mass_nonneg (j n : ℕ) : 0 ≤ mass j n := by unfold mass weight; positivity

theorem parameter_square_lt (j : ℕ) : r j^2 < 1 := by
  have hr := r_pos j
  nlinarith [mul_pos (sub_pos.mpr (r_lt j)) (show 0 < 1+r j by positivity)]

theorem mass_summable : Summable (fun p : ℕ × ℕ => mass p.1 p.2) := by
  apply (summable_prod_of_nonneg (f:=fun p : ℕ × ℕ => mass p.1 p.2) (fun p => mass_nonneg p.1 p.2)).mpr
  constructor
  · intro j
    exact (summable_geometric_of_lt_one (sq_nonneg (r j)) (parameter_square_lt j)).mul_left (weight j)
  have h := envelope_summable 0
  apply Summable.of_nonneg_of_le (fun j => tsum_nonneg (mass_nonneg j)) _ h
  intro j
  unfold mass
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) (parameter_square_lt j)]
  simp only [Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,pow_one]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  refine le_trans ?_ (parameters j).2.1
  unfold pref
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (r j)]) (sub_nonneg.mpr (parameter_square_lt j).le)

theorem component_abs {x : ℝ} (hx : |x| ≤ 1) (j n : ℕ) : |component j n x| ≤ mass j n := by
  simpa [component,abs_mul,abs_of_nonneg (mass_nonneg j n)] using
    mul_le_of_le_one_right (mass_nonneg j n) (cheb_bound (2*n) hx)

theorem component_summable {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun p : ℕ × ℕ => component p.1 p.2 x) :=
  Summable.of_norm_bounded mass_summable fun p => component_abs hx p.1 p.2

theorem kernel_real (a x : ℝ) : (kernel a x).re = 1/(1+(a*x)^2) := by
  simp [kernel,denom,Complex.inv_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,sq]

theorem fiber_sum (j : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (summand j x).re = 2*(∑' n, component j n x)-weight j := by
  let u := r j
  have hu : 0 < 1-u^2 := sub_pos.mpr (parameter_square_lt j)
  have hy : |2*x^2-1| ≤ 1 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+x by linarith)]⟩
  have ht : |-(u^2)| < 1 := by simpa [abs_of_nonneg (sq_nonneg u)] using parameter_square_lt j
  have series := cheb_geometric hy ht
  let A := ∑' n : ℕ, (-(u^2))^n * cheb n (2*x^2-1)
  have hs : (1-2*(-u^2)*(2*x^2-1)+(-u^2)^2)*A = 1-(-u^2)*(2*x^2-1) := series
  have combine : (∑' n, component j n x)=weight j*A := by
    rw [show weight j*A=∑' n : ℕ, weight j*((-(u^2))^n*cheb n (2*x^2-1)) from (tsum_mul_left).symm]
    apply tsum_congr
    intro n
    rw [← cheb_even]
    rw [show -(u^2) = (-1 : ℝ)*u^2 by ring,mul_pow]
    unfold component mass u
    ring
  rw [combine]
  simp only [summand,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,zero_add,sub_zero,kernel_real]
  change weight j * ((1+u^2)/(1-u^2)) * (1/(1+(2*u/(1-u^2)*x)^2)) = _
  have hden : 0 < (1-u^2)^2+(2*u*x)^2 := by positivity
  have hxden : 0 < 1+(2*u/(1-u^2)*x)^2 := by positivity
  field_simp [hu.ne', hxden.ne']
  linear_combination (norm := ring_nf) -(weight j)*2*hs

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev
open scoped Topology

def amplitude (n : ℕ) : ℝ := if n = 0 then coeff 0 else 2*(-1:ℝ)^n*coeff n

def partialSum (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, amplitude n * cheb (2*n) x

theorem coeff_eq_mass (n : ℕ) : coeff n = ∑' j, mass j n := by simp only [coeff,mass,pow_mul]

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by rw [coeff_eq_mass]; exact tsum_nonneg fun j => mass_nonneg j n

theorem summable_coeff : Summable coeff := by
  apply mass_summable.prod_symm.prod.congr
  intro n
  exact (coeff_eq_mass n).symm

theorem amp_abs (n : ℕ) : |amplitude n| ≤ 2*coeff n := by
  by_cases hn : n=0
  · subst n; simp only [amplitude,if_true,abs_of_nonneg (coeff_nonneg 0)]; linarith [coeff_nonneg 0]
  · simp [amplitude,hn,abs_mul,abs_of_nonneg (coeff_nonneg n)]

theorem summable_amp : Summable (fun n => |amplitude n|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) amp_abs (summable_coeff.mul_left 2)

theorem summable_complex (x : ℝ) : Summable (fun j => summand j x) := by
  apply Summable.of_norm_bounded (envelope_summable 0)
  intro j
  have hw : 0 ≤ weight j := by unfold weight; positivity
  have hn : ‖kernel (slope j) x‖ ≤ 1 := by
    rw [kernel,norm_inv]
    exact inv_le_one_of_one_le₀ (one_le_norm_denom _ _)
  simp only [summand,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hw, abs_of_nonneg (parameters j).1,
    Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,pow_one]
  exact (mul_le_of_le_one_right (mul_nonneg hw (parameters j).1) hn).trans (mul_le_mul_of_nonneg_left (parameters j).2.1 hw)

theorem point_series {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => amplitude n * cheb (2*n) x) (value x) := by
  let a (n : ℕ) := (-1:ℝ)^n * cheb (2*n) x
  have hcomp := component_summable hx
  have hcol (n : ℕ) : (∑' j, component j n x) = a n * coeff n := by
    rw [coeff_eq_mass,← tsum_mul_left]
    apply tsum_congr; intro j
    unfold component a
    ring
  have hsw : (∑' j, ∑' n, component j n x) = ∑' n, a n*coeff n := by
    calc
      _ = ∑' n, ∑' j, component j n x := (Summable.tsum_comm (f:=fun j n => component j n x) hcomp).symm
      _ = _ := tsum_congr hcol
  have hv : value x = 2*(∑' n, a n*coeff n)-coeff 0 := by
    rw [value,Complex.re_tsum (summable_complex x)]
    simp_rw [fiber_sum _ hx]
    have hw : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [(hcomp.prod.mul_left 2).tsum_sub hw,tsum_mul_left,hsw]
    simp [coeff]
  have hc : Summable (fun n => a n*coeff n) := hcomp.prod_symm.prod.congr hcol
  rw [hv]
  apply ((hc.hasSum.mul_left 2).sub (hasSum_ite_eq 0 (coeff 0))).congr_fun
  intro n
  by_cases hn : n=0
  · subst n; simp [amplitude,a,cheb]; ring
  · simp only [amplitude,hn,if_false,sub_zero,a]
    ring

end

section
open Real Set MeasureTheory Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal

theorem law_prob : IsProbabilityMeasure law := by
  apply isProbabilityMeasure_iff_real.mpr
  have hh : ∫ x : ℝ, (1:ℝ) ∂measureT = π := by simpa using integral_eval_T_real_measureT_zero
  have hn : ∫ x : ℝ, (1:ℝ) ∂law = 1 := by
    rw [law,integral_smul_measure,hh,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_mul_cancel₀ pi_ne_zero]
  simpa using hn

theorem law_ac : law ≪ volume :=
  Measure.smul_absolutelyContinuous.trans (Measure.restrict_le_self.absolutelyContinuous.trans
    (withDensity_absolutelyContinuous _ _))

theorem law_support : ∀ᵐ x ∂law, |x| ≤ 1 := by
  apply Measure.smul_absolutelyContinuous.ae_le
  unfold measureT
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact abs_le.mpr ⟨hx.1.le,hx.2⟩

theorem law_integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable f law :=
  (integrable_measureT hf.continuousOn).smul_measure ENNReal.ofReal_ne_top

theorem cheb_cont (n : ℕ) : Continuous (cheb n) := (T ℝ n).continuous

theorem basis_cont (n : ℕ) : Continuous (basis n) := continuous_const.mul (cheb_cont _)

theorem orthogonal_raw (m n : ℕ) :
    (∫ x, cheb m x * cheb n x ∂law) =
      if m=n then (if n=0 then 1 else 1/2) else 0 := by
  rw [law,integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  by_cases he : m=n
  · subst m
    by_cases hn : n=0
    · subst n; simp only [ite_true]; rw [show (∫ x, cheb 0 x * cheb 0 x ∂measureT) = π from integral_eval_T_real_mul_self_measureT_zero,inv_mul_cancel₀ pi_ne_zero]
    · rw [if_pos rfl,if_neg hn,show (∫ x, cheb n x * cheb n x ∂measureT)=π/2 from integral_T_real_mul_self_measureT_of_ne_zero hn]
      field_simp
  · rw [if_neg he,show (∫ x, cheb m x * cheb n x ∂measureT)=0 from integral_eval_T_real_mul_eval_T_real_measureT_of_ne he,mul_zero]

theorem orthonormal (m n : ℕ) :
    (∫ x, basis m x * basis n x ∂law) = if m=n then 1 else 0 := by
  simp only [basis,mul_mul_mul_comm (if m=0 then (1:ℝ) else √2) _ (if n=0 then (1:ℝ) else √2),
    integral_const_mul,orthogonal_raw]
  split_ifs <;> simp_all [Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ))] <;> norm_num

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory
open scoped Topology

theorem raw_integral (m : ℕ) : (∫ x, value x * cheb m x ∂law) =
    ∑' n : ℕ, amplitude n * (if 2*n=m then (if m=0 then 1 else 1/2) else 0) := by
  haveI := law_prob
  let F (n : ℕ) (x : ℝ) := amplitude n * (cheb (2*n) x * cheb m x)
  have hc (n : ℕ) : Continuous (F n) := continuous_const.mul ((cheb_cont _).mul (cheb_cont _))
  have hf (n : ℕ) : Integrable (F n) law := law_integrable (hc n)
  have bound (n : ℕ) : (∫ x, ‖F n x‖ ∂law) ≤ |amplitude n| := by
    calc
      _ ≤ ∫ _ : ℝ, |amplitude n| ∂law := by
        apply integral_mono_ae (hf n).norm (integrable_const _)
        filter_upwards [law_support] with x hx
        have hprod := mul_le_mul (cheb_bound (2*n) hx) (cheb_bound m hx) (abs_nonneg _) zero_le_one
        simpa only [F,Real.norm_eq_abs,abs_mul,one_mul,mul_one] using
          mul_le_mul_of_nonneg_left hprod (abs_nonneg (amplitude n))
      _ = _ := by simp
  have hs := Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg (F n x))) bound summable_amp
  calc
    _ = ∫ x, ∑' n, F n x ∂law := by
      apply integral_congr_ae
      filter_upwards [law_support] with x hx
      exact ((point_series hx).mul_right (cheb m x) |>.congr_fun (fun n => (mul_assoc _ _ _).symm)).tsum_eq.symm
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hf hs]
      apply tsum_congr
      intro n
      simp only [F,integral_const_mul,orthogonal_raw]

theorem even_pair (n : ℕ) (x : ℝ) :
    coordinate value (2*n) * basis (2*n) x = amplitude n * cheb (2*n) x := by
  have h := raw_integral (2*n)
  have h' : (∫ y, value y * cheb (2*n) y ∂law) =
      amplitude n * (if 2*n=0 then 1 else 1/2) := by
    rw [h,tsum_eq_single n]
    · simp
    · intro b hb
      rw [if_neg (show 2*b ≠ 2*n by omega),mul_zero]
  unfold coordinate basis
  simp_rw [show ∀ y, value y * ((if 2*n=0 then (1:ℝ) else √2) * cheb (2*n) y) =
    (if 2*n=0 then (1:ℝ) else √2) * (value y * cheb (2*n) y) from fun y => by ring]
  rw [integral_const_mul,h']
  split_ifs
  · ring
  · linear_combination (amplitude n * cheb (2*n) x / 2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem odd_coordinate (n : ℕ) : coordinate value (2*n+1)=0 := by
  have h := raw_integral (2*n+1)
  have hz : (∫ y, value y * cheb (2*n+1) y ∂law) = 0 := by
    rw [h]
    have hne (b : ℕ) : 2*b ≠ 2*n+1 := by omega
    simp [hne]
  unfold coordinate basis
  simp_rw [show ∀ y, value y * ((if 2*n+1=0 then (1:ℝ) else √2) * cheb (2*n+1) y) =
    (if 2*n+1=0 then (1:ℝ) else √2) * (value y * cheb (2*n+1) y) from fun y => by ring]
  rw [integral_const_mul,hz,mul_zero]

theorem projection_even (n : ℕ) (x : ℝ) : projection value (2*n) x = partialSum n x := by
  induction n with
  | zero => simp [projection,partialSum]
  | succ n ih =>
    simp only [Nat.mul_succ,projection,partialSum, Finset.sum_range_succ] at ih ⊢
    rw [ih,odd_coordinate,zero_mul,add_zero,even_pair]

theorem projection_odd (n : ℕ) (x : ℝ) : projection value (2*n+1) x = partialSum (n+1) x := by
  rw [← projection_even]
  simp [projection, Nat.mul_succ,Finset.sum_range_succ,odd_coordinate]

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory
open scoped Topology

theorem projection_cont (g : ℝ → ℝ) (N : ℕ) : Continuous (projection g N) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (basis_cont k)

theorem partialSum_bound (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |partialSum n x| ≤ ∑' j, |amplitude j| := by
  unfold partialSum
  calc
    _ ≤ ∑ k ∈ Finset.range n, |amplitude k * cheb (2*k) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, |amplitude k| := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bound _ hx)
    _ ≤ _ := summable_amp.sum_le_tsum _ (fun i _ => abs_nonneg _)

theorem projection_repr (N : ℕ) (x : ℝ) : projection value N x = partialSum ((N+1)/2) x := by
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · have he : N = 2*(N/2) := by omega
    conv_lhs => rw [he,projection_even]
    congr 1; omega
  · have he : N = 2*(N/2)+1 := by omega
    conv_lhs => rw [he,projection_odd]
    congr 1; omega

theorem error_converges : Tendsto (fun N => rms (fun x => value x-projection value N x)) atTop (𝓝 0) := by
  haveI := law_prob
  let A := ∑' n, |amplitude n|
  have hp {x : ℝ} (hx : |x| ≤ 1) : Tendsto (fun N => projection value N x) atTop (𝓝 (value x)) := by
    simp_rw [projection_repr]
    apply ((point_series hx).tendsto_sum_nat).comp
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with t ht
    change b ≤ (t+1)/2
    omega
  have hv {x : ℝ} (hx : |x| ≤ 1) : |value x| ≤ A :=
    le_of_tendsto' ((point_series hx).tendsto_sum_nat.abs) (fun n => partialSum_bound n hx)
  have he : Tendsto (fun N => ∫ x, (value x-projection value N x)^2 ∂law) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂law)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun N => ((mixture_smooth.continuous.sub (projection_cont value N)).pow 2).aestronglyMeasurable
    · refine ⟨(A+A)^2, Eventually.of_forall fun N => ?_⟩
      filter_upwards [law_support] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add (hv hx) (by rw [projection_repr]; exact partialSum_bound _ hx)
    · filter_upwards [law_support] with x hx
      simpa using (tendsto_const_nhds (x:=value x) |>.sub (hp hx)).pow 2
  simpa only [rms,integral_zero,sqrt_zero] using! (continuous_sqrt.tendsto _).comp he

theorem coordinate_le_rms (g : ℝ → ℝ) (hg : Continuous g) (m : ℕ) : |coordinate g m| ≤ rms g := by
  let a := coordinate g m
  let e := basis m
  have he : Continuous e := basis_cont _
  have hp : 0 ≤ ∫ x, (g x - a*e x)^2 ∂law := integral_nonneg fun x => sq_nonneg _
  have hr (x : ℝ) : (g x-a*e x)^2 = (g x)^2-(2*a)*(g x*e x)+(a^2)*(e x*e x) := by ring
  simp_rw [hr] at hp
  rw [integral_add (f:=fun x => (g x)^2 - (2*a)*(g x*e x)) (g:=fun x => a^2*(e x*e x)) (law_integrable ((hg.pow 2).sub (continuous_const.mul (hg.mul he))))
       (law_integrable (continuous_const.mul (he.mul he))),
    integral_sub (f:=fun x => (g x)^2) (g:=fun x => (2*a)*(g x*e x)) (law_integrable (hg.pow 2)) (law_integrable (continuous_const.mul (hg.mul he))),
    integral_const_mul,integral_const_mul] at hp
  have hnorm : ∫ x, e x * e x ∂law = 1 := by simpa [e] using orthonormal m m
  rw [hnorm,mul_one] at hp
  change 0 ≤ (∫ x, (g x)^2 ∂law) - 2*a*a + a^2 at hp
  apply (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).2
  rw [sq_abs]
  change a^2 ≤ _
  linarith only [hp,show 2*a*a=2*a^2 by ring]

theorem omitted_coordinate (g : ℝ → ℝ) (hg : Continuous g) (m : ℕ) :
    coordinate (fun x => g x - projection g m x) m = coordinate g m := by
  unfold coordinate
  simp_rw [sub_mul]
  rw [integral_sub (f:=fun x => g x * basis m x) (g:=fun x => projection g m x * basis m x) (law_integrable (hg.mul (basis_cont m))) (law_integrable ((projection_cont g m).mul (basis_cont m)))]
  suffices (∫ x, projection g m x * basis m x ∂law) = 0 by rw [this,sub_zero]
  simp only [projection,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum (f:=fun k x => coordinate g k * (basis k x * basis m x)) (Finset.range m) fun i _ => law_integrable (continuous_const.mul ((basis_cont i).mul (basis_cont m)))]
  apply Finset.sum_eq_zero
  intro i hi
  rw [integral_const_mul,orthonormal,if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi)),mul_zero]

theorem coeff_le_coord (n : ℕ) : coeff n ≤ |coordinate value (2*n)| := by
  have h := congrArg abs (even_pair n 1)
  have he : cheb (2*n) 1=1 := by simp [cheb]
  simp only [basis,he,mul_one,abs_mul] at h
  by_cases hn : n=0
  · subst n
    simp only [Nat.mul_zero,ite_true,abs_one,mul_one,amplitude,abs_of_nonneg (coeff_nonneg 0)] at h
    exact h.ge
  · have hz : 2*n ≠ 0 := by omega
    simp only [amplitude,if_neg hn,if_neg hz,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
      abs_of_nonneg (coeff_nonneg n),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    have h2 : √2 ≤ (2:ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (coordinate value (2*n)))]

end

section
open Filter Set Real Polynomial Polynomial.Chebyshev MeasureTheory
open scoped Topology

theorem exponential_exceeded (q : ℝ) (hq : 0 < q) (hu : q < 1) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C*q^N < rms (fun x => value x-projection value N x) := by
  obtain ⟨j,hj⟩ := (r_limit.eventually (lt_mem_nhds hu)).exists
  have hw : 0 < weight j := by unfold weight; positivity
  have h0 : 0 ≤ q/r j := div_nonneg hq.le (r_pos _).le
  have h1 : q/r j < 1 := (div_lt_one (r_pos j)).mpr hj
  have lim : Tendsto (fun N : ℕ => C*(q/r j)^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C
  filter_upwards [lim.eventually (gt_mem_nhds (mul_pos hw (r_pos j)))] with N hN
  let n := (N+1)/2
  have heq : (fun x => value x-projection value N x) = (fun x => value x-projection value (2*n) x) := by
    ext x
    rw [projection_even,projection_repr]
  have hb := coordinate_le_rms (fun x => value x - projection value (2*n) x)
    (mixture_smooth.continuous.sub (projection_cont value (2*n))) (2*n)
  rw [omitted_coordinate value mixture_smooth.continuous] at hb
  rw [heq]
  apply lt_of_lt_of_le _ ((coeff_lower j n).trans ((coeff_le_coord n).trans hb))
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos (r_pos j) _)] at hN
  calc
    _ < weight j * r j * r j ^ N := hN
    _ = weight j * r j^(N+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (r_pos _).le (r_lt _).le (show 2*n ≤ N+1 by dsimp [n]; omega)) hw.le

theorem basis_degrees (n : ℕ) : ∃ p : ℝ[X], p.natDegree=n ∧ ∀ x, p.eval x=basis n x := by
  let c : ℝ := if n=0 then 1 else √2
  have hc : c ≠ 0 := by unfold c; split_ifs <;> positivity
  refine ⟨Polynomial.C c * T ℝ n,?_,fun x => by simp [basis,cheb,c]⟩
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc),natDegree_T]
  simp

end

section
open Filter
open scoped InnerProductSpace Topology

theorem coordinate_residual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (v : H) (N k : ℕ) :
    b.repr (v-truncate b v N) k = if k<N then 0 else b.repr v k := by
  classical
  have ho := orthonormal_iff_ite.mp b.orthonormal
  rw [b.repr_apply_apply,inner_sub_right,truncate,inner_sum]
  simp_rw [real_inner_smul_right,ho]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range, ← b.repr_apply_apply]
  split_ifs <;> simp_all

theorem hilbert_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (v : H) (N : ℕ) :
    ‖v-truncate b v N‖^2 = ∑' k, if k<N then 0 else (b.repr v k)^2 := by
  let u := v-truncate b v N
  calc
    ‖u‖^2 = inner ℝ u u := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [← b.tsum_inner_mul_inner u u]
      apply tsum_congr
      intro k
      rw [real_inner_comm (b k) u,← b.repr_apply_apply,← pow_two]
      change (b.repr (v-truncate b v N) k)^2 = _
      rw [coordinate_residual]; split_ifs <;> simp

theorem geometric_from_coefficients {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (v : H) {q C : ℝ} (hq : 0 ≤ q) (hu : q < 1) (hC : 0 ≤ C)
    (hc : ∀ k, |b.repr v k| ≤ C*q^k) (N : ℕ) :
    ‖v-truncate b v N‖^2 ≤ C^2*(q^2)^N/(1-q^2) := by
  have hq2 : q^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+q by positivity)]
  have hs := (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (C^2)
  let a (k : ℕ) := if k<N then (0:ℝ) else (b.repr v k)^2
  have ha (k : ℕ) : a k ≤ C^2*(q^2)^k := by
    by_cases hk : k<N
    · simp only [a,if_pos hk]; positivity
    · simp only [a,if_neg hk]
      calc
        _ = |b.repr v k|^2 := (sq_abs _).symm
        _ ≤ (C*q^k)^2 := pow_le_pow_left₀ (abs_nonneg _) (hc k) _
        _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2]
  have hsa : Summable a := Summable.of_nonneg_of_le (fun k => by unfold a; split_ifs <;> positivity) ha hs
  have htail := hsa.sum_add_tsum_nat_add N
  have hz : ∑ k ∈ Finset.range N, a k = 0 := Finset.sum_eq_zero fun k hk => if_pos (Finset.mem_range.mp hk)
  rw [hz,zero_add] at htail
  rw [hilbert_tail]
  change ∑' k, a k ≤ _
  rw [← htail]
  calc
    _ ≤ ∑' k : ℕ, C^2*(q^2)^(k+N) :=
      ((summable_nat_add_iff N).mpr hsa).tsum_le_tsum (fun k => ha (k+N)) ((summable_nat_add_iff N).mpr hs)
    _ = _ := by
      simp_rw [pow_add,← mul_assoc]
      rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) hq2]
      ring

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory Submodule

theorem poly_span (p : ℝ[X]) : (fun x => p.eval x) ∈ span ℝ (range basis) := by
  let V := span ℝ (range basis)
  have mem (n : ℕ) : cheb n ∈ V := by
    let c : ℝ := if n=0 then 1 else √2
    have hc : c ≠ 0 := by unfold c; split_ifs <;> positivity
    have h : basis n ∈ V := subset_span ⟨n,rfl⟩
    have h' := V.smul_mem c⁻¹ h
    have he : c⁻¹ • basis n = cheb n := by
      ext x; change c⁻¹*(c*cheb n x) = _; rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    rwa [he] at h'
  have xmul (f : ℝ → ℝ) (hf : f ∈ span ℝ (range cheb)) :
      (fun x => x*f x) ∈ span ℝ (range cheb) := by
    let U := span ℝ (range cheb)
    have gen (n : ℕ) : cheb n ∈ U := subset_span ⟨n,rfl⟩
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n,rfl⟩ := hf
      cases n with
      | zero =>
        convert gen 1 using 1
        ext x; simp [cheb]
      | succ n =>
        have hh := U.smul_mem (1/2:ℝ) (U.add_mem (gen (n+2)) (gen n))
        convert hh using 1
        ext x
        change x*cheb (n+1) x = 1/2*(cheb (n+2) x+cheb n x)
        rw [cheb_rec]; ring
    | zero =>
      convert U.zero_mem using 1
      ext x; simp
    | add f g _ _ hf hg =>
      convert U.add_mem hf hg using 1
      ext x; simp [mul_add]
    | smul a f _ hf =>
      convert U.smul_mem a hf using 1
      ext x; change x*(a*f x) = a*(x*f x); ring
  have mon (n : ℕ) : (fun x : ℝ => x^n) ∈ span ℝ (range cheb) := by
    induction n with
    | zero =>
      have hh : cheb 0 ∈ span ℝ (range cheb) := subset_span ⟨0,rfl⟩
      convert hh using 1
      ext x; simp [cheb]
    | succ n ih => simpa [pow_succ,mul_comm] using xmul _ ih
  have hsub : span ℝ (range cheb) ≤ V := span_le.mpr fun _ ⟨n,hn⟩ => hn ▸ mem n
  apply hsub
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert (span ℝ (range cheb)).add_mem hp hq using 1
    ext x; simp
  | monomial n a =>
    convert (span ℝ (range cheb)).smul_mem a (mon n) using 1
    ext x; simp [eval_monomial]

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory Submodule
open scoped Topology ContDiff ENNReal

theorem density_L2 (f : ℝ → ℝ) (hf : MemLp f 2 law) {ε : ℝ} (hp : 0 < ε) :
    ∃ v ∈ span ℝ (range basis), rms (fun x => f x-v x) < ε := by
  haveI := law_prob
  have hfm : MemLp f (ENNReal.ofReal (2:ℝ)) law := by simpa using hf
  obtain ⟨g,he,hgm⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le (by norm_num : (0:ℝ)<2)
    hfm (show 0 < ε^2/16 by positivity)
  have hgm' : MemLp (g : ℝ → ℝ) 2 law := by simpa using hgm
  have hfg : Integrable (fun x => (f x-g x)^2) law := (hf.sub hgm').integrable_sq
  have herr : (∫ x, (f x-g x)^2 ∂law) ≤ ε^2/16 := by simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using he
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g g.continuous.continuousOn (ε/4) (by positivity)
  refine ⟨fun x => p.eval x,poly_span p,(Real.sqrt_lt' hp).mpr ?_⟩
  have gi : Integrable (fun x => 2*(f x-g x)^2 + 2*(ε/4)^2) law :=
    (hfg.const_mul _).add (integrable_const _)
  calc
    _ ≤ ∫ x, 2*(f x-g x)^2 + 2*(ε/4)^2 ∂law := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) gi
      filter_upwards [law_support] with x hx
      have hh := (hp' x (abs_le.mp hx)).le
      have hh' : (p.eval x-g x)^2 ≤ (ε/4)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
      nlinarith [sq_nonneg ((f x-g x)+(p.eval x-g x))]
    _ = 2*(∫ x, (f x-g x)^2 ∂law)+2*(ε/4)^2 := by
      rw [integral_add (f:=fun x => 2*(f x-g x)^2) (g:=fun _ => 2*(ε/4)^2)
        (hfg.const_mul _) (integrable_const _),integral_const_mul]
      simp
    _ < _ := by nlinarith [sq_pos_of_pos hp]

theorem complete_result :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
       (b : HilbertBasis ℕ ℝ H) (v : H) (N : ℕ),
       ‖v-truncate b v N‖^2 = ∑' k, if k<N then 0 else (b.repr v k)^2) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
       (b : HilbertBasis ℕ ℝ H) (v : H) (q C : ℝ), 0 ≤ q → q<1 → 0 ≤ C →
       (∀ k, |b.repr v k| ≤ C*q^k) → ∀ N, ‖v-truncate b v N‖^2 ≤ C^2*(q^2)^N/(1-q^2)) ∧
    IsProbabilityMeasure law ∧ law ≪ volume ∧
    (∀ n : ℕ, ∃ p : ℝ[X], p.natDegree=n ∧ ∀ x, p.eval x=basis n x) ∧
    (∀ m n : ℕ, (∫ x, basis m x*basis n x ∂law) = if m=n then 1 else 0) ∧
    (∀ (f : ℝ → ℝ), MemLp f 2 law → ∀ ε : ℝ, 0<ε →
       ∃ v ∈ span ℝ (range basis), rms (fun x => f x-v x)<ε) ∧
    (∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ MemLp g 2 law ∧
       Tendsto (fun N => rms (fun x => g x-projection g N x)) atTop (𝓝 0) ∧
       ∀ q : ℝ, 0<q → q<1 → ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
         C*q^N < rms (fun x => g x-projection g N x)) := by
  refine ⟨fun b v N => hilbert_tail b v N, fun b v _ _ hq hu hC hc N => geometric_from_coefficients b v hq hu hC hc N,
    law_prob,law_ac,basis_degrees,orthonormal,fun f hf _ hε => density_L2 f hf hε,
    value,mixture_smooth,?_,error_converges,fun q hq hu C => exponential_exceeded q hq hu C⟩
  exact (memLp_two_iff_integrable_sq mixture_smooth.continuous.aestronglyMeasurable).mpr
    (law_integrable (mixture_smooth.continuous.pow 2))

end

end OMA.S_mo_297770

theorem OMA.solution : type_of% @OMA.S_mo_297770.main :=
  OMA.S_mo_297770.complete_result
