import OMAStatements.S_mo_453921

/-!
For a concrete nonnegative weight on [1,2], logarithmic coordinates turn
the Mellin integrals into ordinary oscillatory integrals on [0,log 2].
The twist with α = −1/2 reverses the sign of one endpoint. Two integrations
by parts give a uniform bound on the remainder. Evaluating the endpoint
phase along the even and odd progressions gives the opposite cancellations.
-/

noncomputable section

section
open Set Filter MeasureTheory Complex intervalIntegral
open scoped Topology
namespace OscMellin

def b : ℝ := Real.log 2
lemma bpos : 0<b := Real.log_pos (by norm_num)
def freq (t:ℝ) : ℂ := (t:ℂ)*I
def wave (t u:ℝ) : ℂ := exp (freq t * (u:ℂ))
def J (f:ℝ→ℂ) (t:ℝ) : ℂ := ∫ u:ℝ in 0..b, f u * wave t u

lemma wave_zero (t:ℝ) : wave t 0 = 1 := by simp [wave]
lemma wave_norm (t u:ℝ) : ‖wave t u‖ = 1 := by simp [wave,freq,norm_exp,mul_re,mul_im]
lemma wave_deriv (t u:ℝ) : HasDerivAt (wave t) (freq t * wave t u) u := by
  have h := (hasDerivAt_id u).ofReal_comp
  change HasDerivAt (fun v:ℝ => exp (freq t*(v:ℂ))) _ u
  simpa only [wave,one_mul,mul_one,ofReal_one,id_eq,mul_comm (exp _)] using (h.const_mul (freq t)).cexp
lemma wave_cont (t:ℝ) : Continuous (wave t) :=
  continuous_iff_continuousAt.mpr fun u => (wave_deriv t u).continuousAt

lemma integration_parts {f g:ℝ→ℂ} (hd:∀ u,HasDerivAt f (g u) u) (cg:Continuous g) (t:ℝ) :
    freq t * J f t = f b * wave t b - f 0 - J g t := by
  have h := integral_mul_deriv_eq_deriv_mul (a:=0) (b:=b) (fun x _ => hd x)
    (fun x _ => wave_deriv t x) (cg.intervalIntegrable _ _) (((wave_cont t).const_mul (freq t)).intervalIntegrable _ _)
  rw [wave_zero,mul_one] at h
  unfold J
  rw [←intervalIntegral.integral_const_mul]
  convert h using 1
  congr 1;funext u;ring

lemma J_bound (f:ℝ→ℂ) (t:ℝ) : ‖J f t‖ ≤ ∫ u:ℝ in 0..b, ‖f u‖ := by
  simpa only [J,norm_mul,wave_norm,mul_one] using
    (intervalIntegral.norm_integral_le_integral_norm (f:=fun u => f u * wave t u) bpos.le)

lemma end_bound {f g h:ℝ→ℂ} (hf:∀ u,HasDerivAt f (g u) u)
    (hg:∀ u,HasDerivAt g (h u) u) (ch:Continuous h) (t:ℝ) :
    ‖freq t * (freq t * J f t - (f b*wave t b-f 0))‖ ≤
      ‖g b‖+‖g 0‖+∫ u:ℝ in 0..b, ‖h u‖ := by
  have cg := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
  rw [integration_parts hf cg,sub_sub_cancel_left, mul_neg, norm_neg, integration_parts hg ch]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (by rw [norm_mul,wave_norm,mul_one])) (J_bound _ _))

end OscMellin
end

section
open Set Filter MeasureTheory Complex intervalIntegral
open scoped Topology
namespace OscMellin

def eta (x:ℝ) : ℝ := (Ioc (1:ℝ) 2).indicator (fun y => Real.exp (-(Real.log y)/2)) x
def F (a t:ℝ) : ℂ := mellin (fun x:ℝ => (eta x:ℂ)*exp (((2*Real.pi*a*x:ℝ):ℂ)*I)) (1/2+freq t)
def ph (a u:ℝ) : ℂ := exp (((2*Real.pi*a*Real.exp u:ℝ):ℂ)*I)
lemma eta_nonneg (x:ℝ) : 0≤eta x := by
  unfold eta;by_cases h:x∈Ioc (1:ℝ) 2 <;> simp [h,(Real.exp_pos _).le]
lemma eta_compact : HasCompactSupport eta := by
  apply HasCompactSupport.intro (K:=Icc (1:ℝ) 2) isCompact_Icc
  intro x hx;exact indicator_of_notMem (fun h => hx ⟨h.1.le,h.2⟩) _
lemma eta_exp (u:ℝ) (hu:u∈Ioc 0 b) : eta (Real.exp u)=Real.exp (-u/2) := by
  have h : Real.exp u ∈ Ioc (1:ℝ) 2 := ⟨Real.one_lt_exp_iff.mpr hu.1,
    (Real.le_log_iff_exp_le (by norm_num)).mp hu.2⟩
  simp [eta,h]

lemma change_var (a t:ℝ) : F a t = J (ph a) t := by
  let G := fun x:ℝ => (x:ℂ)^((1/2:ℂ)+freq t-1) *
    ((Real.exp (-Real.log x/2):ℂ)*exp (((2*Real.pi*a*x:ℝ):ℂ)*I))
  have e (x:ℝ) : (x:ℂ)^((1/2:ℂ)+freq t-1) • ((eta x:ℂ)*exp (((2*Real.pi*a*x:ℝ):ℂ)*I)) =
      (Ioc (1:ℝ) 2).indicator G x := by
    by_cases h:x∈Ioc (1:ℝ) 2 <;> simp [eta,G,h,smul_eq_mul]
  rw [F,mellin];simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc (1:ℝ) 2 ⊆ Ioi 0 by
    intro x hx;exact lt_trans zero_lt_one hx.1)]
  rw [← intervalIntegral.integral_of_le (show (1:ℝ)≤2 by norm_num)]
  have H := intervalIntegral.integral_deriv_smul_comp' (a:=0) (b:=b)
    (f:=Real.exp) (f':=Real.exp) (g:=G) (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn
    (by
      intro x hx
      have hp : 0<x := by obtain ⟨v,_,rfl⟩ := hx;exact Real.exp_pos v
      dsimp [G]
      apply ContinuousAt.continuousWithinAt
      apply (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hp.ne')).mul
      fun_prop (disch := positivity))
  simp only [Real.exp_zero,b,Real.exp_log (by norm_num : (0:ℝ)<2)] at H
  rw [←H,J]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [G, Function.comp_apply]
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ←Complex.ofReal_log (Real.exp_pos u).le,Real.log_exp,Complex.ofReal_exp u,Complex.ofReal_exp (-u/2)]
  have ex : exp (u:ℂ) * exp ((u:ℂ)*((1/2:ℂ)+freq t-1)) * exp ((-u/2:ℝ):ℂ) = wave t u := by
    rw [←exp_add,←exp_add,wave];congr 1;push_cast;ring
  unfold ph
  linear_combination exp (((2*Real.pi*a*Real.exp u:ℝ):ℂ)*I) * ex

end OscMellin
end

section
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace OscMellin

def A (u:ℝ) : ℂ := -((Real.pi:ℂ)*I) * (Real.exp u:ℂ)
def h (u:ℝ) : ℂ := exp (A u)
def h₁ (u:ℝ) : ℂ := A u * h u
def h₂ (u:ℝ) : ℂ := A u*h u + A u*(A u*h u)

lemma A_deriv (u:ℝ) : HasDerivAt A (A u) u := by
  unfold A
  exact (Real.hasDerivAt_exp u).ofReal_comp.const_mul (-((Real.pi:ℂ)*I))
lemma h_deriv (u:ℝ) : HasDerivAt h (h₁ u) u := by
  unfold h₁ h
  simpa only [mul_comm (Complex.exp _)] using (A_deriv u).cexp
lemma h₁_deriv (u:ℝ) : HasDerivAt h₁ (h₂ u) u := by
  exact (A_deriv u).mul (h_deriv u)
lemma h₂_cont : Continuous h₂ := by unfold h₂ h A;fun_prop
lemma phase_special (u:ℝ) : ph (-1/2) u = h u := by
  unfold ph h A;congr 1;push_cast;ring
lemma h0 : h 0 = -1 := by
  simp [h,A,Complex.exp_neg,exp_pi_mul_I]
lemma hb : h b = 1 := by
  rw [h,A,b,Real.exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [show -((Real.pi:ℂ)*I)*2= -(2*((Real.pi:ℂ)*I)) by ring,Complex.exp_neg,
    show exp (2*((Real.pi:ℂ)*I)) = (exp ((Real.pi:ℂ)*I))^2 by simpa using Complex.exp_nat_mul ((Real.pi:ℂ)*I) 2,
    exp_pi_mul_I]
  norm_num
def C : ℝ := ‖h₁ b‖+‖h₁ 0‖+∫ u:ℝ in 0..b, ‖h₂ u‖
lemma C_nonneg : 0 ≤ C := add_nonneg (by positivity)
  (intervalIntegral.integral_nonneg bpos.le (fun x _ => norm_nonneg _))
lemma phase_bound (t:ℝ) :
    ‖freq t*(freq t*F (-1/2) t-(wave t b+1))‖ ≤ C := by
  have e : ph (-1/2) = h := funext phase_special
  rw [change_var,e]
  simpa only [hb,h0,one_mul,sub_neg_eq_add,C] using end_bound h_deriv h₁_deriv h₂_cont t

lemma untwisted (t:ℝ) : freq t*F 0 t = wave t b-1 := by
  rw [change_var]
  have e : ph 0 = fun _:ℝ => (1:ℂ) := by funext; simp [ph]
  rw [e,integration_parts (fun u => hasDerivAt_const u (1:ℂ)) continuous_const]
  simp [J]

def T (n:ℕ) : ℝ := n*Real.pi/b
lemma T_limit : Tendsto T atTop atTop := by
  apply Tendsto.atTop_div_const bpos
  exact tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
lemma wave_T (n:ℕ) : wave (T n) b = (-1:ℂ)^n := by
  have eq : freq (T n)*(b:ℂ) = (n:ℂ)*((Real.pi:ℂ)*I) := by
    unfold freq T;push_cast;field_simp [ofReal_ne_zero.mpr bpos.ne']
  rw [wave,eq,Complex.exp_nat_mul,exp_pi_mul_I]

end OscMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace OscMellin

def remainder (t:ℝ) : ℂ := freq t*F (-1/2) t - (wave t b+1)
lemma norm_freq (t:ℝ) : ‖freq t‖ = |t| := by simp [freq,Real.norm_eq_abs]
lemma remainder_decay : Tendsto remainder atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (g0:=show Tendsto (fun t:ℝ => C/t) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with t ht
  apply (le_div_iff₀ ht).mpr
  have h := phase_bound t
  rw [norm_mul,norm_freq,abs_of_pos ht] at h
  simpa only [remainder, mul_comm _ t] using h
lemma wave_even (n:ℕ) : wave (T (2*n)) b = 1 := by rw [wave_T,pow_mul];norm_num
lemma wave_odd (n:ℕ) : wave (T (2*n+1)) b = -1 := by rw [wave_T,pow_succ,pow_mul];norm_num
lemma even_limit : Tendsto (fun n:ℕ => T (2*n)) atTop atTop :=
  T_limit.comp (tendsto_atTop_mono (fun n => show n≤2*n by omega) tendsto_id)
lemma odd_limit : Tendsto (fun n:ℕ => T (2*n+1)) atTop atTop :=
  T_limit.comp (tendsto_atTop_mono (fun n => show n≤2*n+1 by omega) tendsto_id)

lemma even_comparison : (∀ n, F 0 (T (2*(n+1)))=0) ∧
    Tendsto (fun n:ℕ => freq (T (2*n))*F (-1/2) (T (2*n))) atTop (𝓝 2) := by
  constructor
  · intro n
    have h := untwisted (T (2*(n+1)))
    rw [wave_even,sub_self,mul_eq_zero] at h
    exact h.resolve_left (mul_ne_zero (ofReal_ne_zero.mpr (by unfold T;exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero) bpos.ne')) I_ne_zero)
  · have hh := (remainder_decay.comp even_limit).add_const (2:ℂ)
    simpa [Function.comp_def,remainder,wave_even,show (1:ℂ)+1=2 by norm_num] using hh
lemma odd_comparison : (∀ n, freq (T (2*n+1))*F 0 (T (2*n+1))= -2) ∧
    Tendsto (fun n:ℕ => freq (T (2*n+1))*F (-1/2) (T (2*n+1))) atTop (𝓝 0) := by
  constructor
  · intro n;rw [untwisted,wave_odd];norm_num
  · simpa [Function.comp_def,remainder,wave_odd] using remainder_decay.comp odd_limit

end OscMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace OscMellin

lemma vertical_decay (f:ℝ→ℂ) (σ:ℝ) :
    Tendsto (fun t:ℝ => mellin f ((σ:ℂ)+freq t)) atTop (𝓝 0) := by
  have dr : ∀ t:ℝ, ((σ:ℂ)+freq t).re=σ := by intro t;simp [freq,mul_re]
  have di : ∀ t:ℝ, ((σ:ℂ)+freq t).im=t := by intro t;simp [freq,mul_im]
  simp_rw [mellin_eq_fourier f,dr,di]
  apply (Real.zero_at_infty_fourier _).comp
  exact (tendsto_id.atTop_div_const (show (0:ℝ)<2*Real.pi by positivity)).mono_right atTop_le_cocompact

lemma converges (a t:ℝ) : MellinConvergent (fun x:ℝ => (eta x:ℂ)*Complex.exp (((2*Real.pi*a*x:ℝ):ℂ)*I)) (1/2+freq t) := by
  let G := fun x:ℝ => (x:ℂ)^((1/2:ℂ)+freq t-1) *
    ((Real.exp (-Real.log x/2):ℂ)*Complex.exp (((2*Real.pi*a*x:ℝ):ℂ)*I))
  have e (x:ℝ) : (x:ℂ)^((1/2:ℂ)+freq t-1) • ((eta x:ℂ)*Complex.exp (((2*Real.pi*a*x:ℝ):ℂ)*I)) =
      (Ioc (1:ℝ) 2).indicator G x := by
    by_cases h:x∈Ioc (1:ℝ) 2 <;> simp [eta,G,h,smul_eq_mul]
  have cg : ContinuousOn G (Icc 1 2) := by
    intro x hx;have hp := zero_lt_one.trans_le hx.1
    dsimp [G];apply ContinuousAt.continuousWithinAt
    apply (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hp.ne')).mul
    fun_prop (disch := positivity)
  have H : IntegrableOn G (Ioc 1 2) := cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold MellinConvergent;simp_rw [e]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr H).integrableOn

end OscMellin
end

section
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_453921

lemma F_eq (a t:ℝ) : M weight (1/2) a t = OscMellin.F a t := by
  unfold M OscMellin.F
  congr 1
  norm_num [OscMellin.freq]
lemma tw (t:ℝ) : twisted t = OscMellin.F (-1/2) t := F_eq _ _
lemma un (t:ℝ) : ordinary t = OscMellin.F 0 t := F_eq _ _

theorem complete :
    (∀ (η:ℝ→ℝ) (σ α:ℝ), MellinConvergent (twist η α) (σ:ℂ) →
        Tendsto (M η σ α) atTop (𝓝 0)) ∧
    (∀ x, 0 ≤ weight x) ∧ HasCompactSupport weight ∧
    (∀ α t:ℝ, MellinConvergent (twist weight α) (1/2+(t:ℂ)*I)) ∧
    (∃ C:ℝ, 0≤C ∧ ∀ t:ℝ,
      ‖((t:ℂ)*I)*(((t:ℂ)*I)*twisted t - (Complex.exp (((t:ℂ)*I)*(Real.log 2:ℝ))+1))‖ ≤ C) ∧
    (∀ t:ℝ, ((t:ℂ)*I)*ordinary t = Complex.exp (((t:ℂ)*I)*(Real.log 2:ℝ)) - 1) ∧
    Tendsto frequency atTop atTop ∧
    (∀ n:ℕ, ordinary (frequency (2*(n+1)))=0) ∧
    Tendsto (fun n:ℕ => ((frequency (2*n):ℂ)*I)*twisted (frequency (2*n))) atTop (𝓝 2) ∧
    (∀ n:ℕ, ((frequency (2*n+1):ℂ)*I)*ordinary (frequency (2*n+1))= -2) ∧
    Tendsto (fun n:ℕ => twisted (frequency (2*n+1))/ordinary (frequency (2*n+1))) atTop (𝓝 0) := by
  refine ⟨fun η σ α _ => OscMellin.vertical_decay (twist η α) σ,
    OscMellin.eta_nonneg,OscMellin.eta_compact,OscMellin.converges,?_,?_,OscMellin.T_limit,?_,?_,?_,?_⟩
  · exact ⟨OscMellin.C,OscMellin.C_nonneg,fun t => by rw [tw];exact OscMellin.phase_bound t⟩
  · intro t;rw [un];exact OscMellin.untwisted t
  · intro n;rw [un];exact OscMellin.even_comparison.1 n
  · simp_rw [tw];exact OscMellin.even_comparison.2
  · intro n;rw [un];exact OscMellin.odd_comparison.1 n
  · have he (n:ℕ) : twisted (frequency (2*n+1))/ordinary (frequency (2*n+1)) =
        (OscMellin.freq (OscMellin.T (2*n+1)) * OscMellin.F (-1/2) (OscMellin.T (2*n+1)))/(-2) := by
      rw [tw,un,←OscMellin.odd_comparison.1 n]
      have hn : OscMellin.freq (OscMellin.T (2*n+1)) ≠ 0 := by
        intro hz;have h := OscMellin.odd_comparison.1 n;rw [hz,zero_mul] at h;norm_num at h
      exact (mul_div_mul_left _ _ hn).symm
    simp_rw [he]
    simpa using OscMellin.odd_comparison.2.div_const (-2:ℂ)

end OMA.S_mo_453921
end

theorem OMA.solution : type_of% @OMA.S_mo_453921.main := OMA.S_mo_453921.complete
