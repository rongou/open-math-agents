import OMAStatements.S_arxiv_1911_00339
open Filter Set MeasureTheory Real
open scoped Topology
namespace D
noncomputable section
def p1 : OMA.S_arxiv_1911_00339.Params where
 d := 1
 C_V := 1
 R := 1
 κ := 1
 μ := 1 / 2
 lam := 0
 hd := le_rfl
 hC_V:=by norm_num
 hR:=by norm_num
 hκ:=by norm_num
 hμ:=by norm_num
 hlame:=by norm_num
 hvisc:=by norm_num
def del : ℝ := (10 : ℝ)⁻¹ ^ 6
def eps : ℝ := del ^ 8
def aq : ℝ := del ^ 2
def au : ℝ := del ^ 9
def cT : ℝ := 2000
def at_ : ℝ := 400 * eps ^ 2
lemma dP : 0 < del:=by unfold del; positivity
lemma eP : 0 < eps:=by unfold eps; exact pow_pos dP 8
lemma aqP : 0 < aq:=by unfold aq; exact pow_pos dP 2
lemma auP : 0 < au:=by unfold au; exact pow_pos dP 9
lemma atP : 0 < at_:=by unfold at_; exact mul_pos (by norm_num) (pow_pos eP 2)
abbrev R:=ℝ
abbrev em (s:R):R:=exp (-(s^2/4))
abbrev ep (s:R):R:=exp (s^2/4)
lemma cEm:Continuous em:=continuous_exp.comp ((continuous_pow 2).div_const 4).neg
lemma cEp:Continuous ep:=continuous_exp.comp ((continuous_pow 2).div_const 4)
abbrev K1 (s:R):R:=1/((1+s)*(s/2+eps/(2*(1+s))))
abbrev K2 (s:R):R:=1/((1+s)*(1+s^2)*(s/2+eps/(2*(1+s)))^2)
abbrev mIoi {a:R}:=measurableSet_Ioi (a:=a)
abbrev mIoc {a b:R}:=measurableSet_Ioc (a:=a) (b:=b)
abbrev cC {s:Set R} {c:R}:=continuousOn_const (s:=s) (c:=c)
abbrev cId {s:Set R}:=continuousOn_id (s:=s)
abbrev IoiC {a:R}:=Ioi_subset_Ici_self (a:=a)
abbrev IocI {a b:R}:=Ioc_subset_Ioi_self (a:=a) (b:=b)
abbrev aP {x:R}:=abs_of_pos (a:=x)
abbrev aN {x:R}:=abs_of_nonneg (a:=x)
abbrev aA (x y:R):=abs_add_le x y
abbrev aI {s:Set R} {f:R→R}:=abs_integral_le_integral_abs (μ:=volume.restrict s) (f:=f)
abbrev aeM {s:Set R}:=ae_restrict_mem (μ:=volume) (s:=s)
abbrev evGe (a:R):=eventually_ge_atTop a
abbrev iiLe {f:R→R} {a b:R}:=intervalIntegral.integral_of_le (μ:=volume) (f:=f) (a:=a) (b:=b)
abbrev lL {a b:R}:=le_of_lt (a:=a) (b:=b)
abbrev nG {a b:R}:=ne_of_gt (a:=a) (b:=b)
abbrev lT {a b c:R}:=le_trans (a:=a) (b:=b) (c:=c)
abbrev aL {a b c d:R}:=add_le_add (a:=a) (b:=b) (c:=c) (d:=d)
abbrev eNn (x:R):=exp_nonneg x
abbrev ePs (x:R):=exp_pos x
abbrev sM {s:Set R} {f g:R→R}:=setIntegral_mono_on (μ:=volume) (s:=s) (f:=f) (g:=g)
abbrev mLl {a b c:R}:=mul_le_mul_of_nonneg_left (a:=a) (b:=b) (c:=c)
abbrev mLr {a b c:R}:=mul_le_mul_of_nonneg_right (a:=a) (b:=b) (c:=c)
lemma iSub {f:R→R} (hf:IntegrableOn f (Ioi 0)) {r:R} (hr:0≤ r):∫ s in Ioi r,f s=(∫ s in Ioi (0:R),f s) - ∫ s in (0:R)..r,f s:=by
 have hsp:Ioi (0:R)=Ioc 0 r ∪ Ioi r:=(Ioc_union_Ioi_eq_Ioi hr).symm;have hdisj:Disjoint (Ioc (0:R) r) (Ioi r):=Ioc_disjoint_Ioi_same;have hf1:IntegrableOn f (Ioc 0 r):=hf.mono_set IocI;have hf2:IntegrableOn f (Ioi r):=hf.mono_set (Ioi_subset_Ioi hr);have hadd:∫ s in Ioi (0:R),f s=(∫ s in Ioc 0 r,f s) + ∫ s in Ioi r,f s:=by rw [hsp,setIntegral_union hdisj mIoi hf1 hf2]
 rw [iiLe hr]
 linarith
lemma cInt0 {f:R→R} (hf:IntegrableOn f (Ioi 0)):ContinuousOn (fun r=>∫ s in (0:R)..r,f s) (Ici 0):=by
 intro r hr
 have hr0:(0:R)≤ r:=mem_Ici.mp hr;have hr1:(0:R)≤ r+1:=by linarith
 have hint:IntegrableOn f (uIcc 0 (r+1)):=by
   rw [uIcc_of_le hr1,integrableOn_Icc_iff_integrableOn_Ioc]
   exact hf.mono_set IocI
 have hIcc:ContinuousOn (fun y=>∫ s in (0:R)..y,f s) (Icc 0 (r+1)):=by simpa [uIcc_of_le hr1] using intervalIntegral.continuousOn_primitive_interval hint
 have hmem:Icc 0 (r+1)∈𝓝[Ici 0] r:=by
   rw [mem_nhdsWithin]
   refine ⟨Iio (r+1),isOpen_Iio,show r < r+1 by linarith, ?_⟩
   intro y ⟨hy1,hy2⟩
   exact ⟨hy2,lL hy1⟩
 exact (hIcc r ⟨hr0,by linarith⟩).mono_of_mem_nhdsWithin hmem
lemma cIntI {f:R→R} (hf:IntegrableOn f (Ioi 0)):ContinuousOn (fun r=>∫ s in Ioi r,f s) (Ici 0):=by
 have hcont:ContinuousOn (fun r=>(∫ s in Ioi (0:R),f s) - ∫ s in (0:R)..r,f s) (Ici 0) :=
   cC.sub (cInt0 hf)
 exact hcont.congr (fun r hr=>iSub hf hr)
lemma dInt0 {f:R→R} (hf:IntegrableOn f (Ioi 0)) (hfc:ContinuousOn f (Ioi 0)) {r:R} (hr:0 < r):HasDerivAt (fun x=>∫ s in (0:R)..x,f s) (f r) r:=by
 refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
 · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (lL hr)).mpr
     (hf.mono_set IocI)
 · have hsm:=hfc.stronglyMeasurableAtFilter_nhdsWithin mIoi r (μ:=volume)
   rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hr)] at hsm
 · exact hfc.continuousAt (isOpen_Ioi.mem_nhds hr)
lemma dIntI {f:R→R} (hf:IntegrableOn f (Ioi 0)) (hfc:ContinuousOn f (Ioi 0)) {r:R} (hr:0 < r):HasDerivAt (fun x=>∫ s in Ioi x,f s) (-f r) r:=by
 have h1:=dInt0 hf hfc hr;have h2:HasDerivAt (fun x=>(∫ s in Ioi (0:R),f s) - ∫ s in (0:R)..x,f s) (-f r) r:=by simpa using (hasDerivAt_const r (∫ s in Ioi (0:R),f s)).fun_sub h1
 refine h2.congr_of_eventuallyEq ?_
 filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
 exact iSub hf (lL hx)
lemma iNeg {F F':R→R} {r:R} (hderiv:∀ s≥ r,HasDerivAt F (F' s) s) (hcont:ContinuousOn F' (Ici r)) (hint:IntegrableOn F' (Ioi r)) (hlim:Tendsto F atTop (𝓝 0)):∫ s in Ioi r,F' s = -F r:=by
 have h1:Tendsto (fun b=>∫ s in r..b,F' s) atTop (𝓝 (∫ s in Ioi r,F' s)) :=
   intervalIntegral_tendsto_integral_Ioi r hint tendsto_id
 have h2:Tendsto (fun b=>F b - F r) atTop (𝓝 (0 - F r)) :=
   hlim.sub tendsto_const_nhds
 have heq:(fun b=>∫ s in r..b,F' s) =ᶠ[atTop] (fun b=>F b - F r):=by
   filter_upwards [evGe r] with b hb
   refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>?_) ?_
   · rw [uIcc_of_le hb] at hx
     exact hderiv x hx.1
   · exact (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
 have h3:=h1.congr' heq
 simpa using tendsto_nhds_unique h3 h2
lemma iExp:Integrable (fun s:R=>em s) volume:=by
 have h:Integrable (fun s:R=>exp (-(1/4:R)*s^2)) volume :=
   integrable_exp_neg_mul_sq (by norm_num:(0:R) < 1/4)
 exact h.congr (Eventually.of_forall fun s=>by unfold em;ring_nf)
lemma iExpI (r:R):IntegrableOn (fun s:R=>em s) (Ioi r):=iExp.integrableOn
lemma iEmSq {r:R} (hr:0 < r):IntegrableOn (fun s:R=>em s/s^2) (Ioi r):=by
 refine Integrable.mono' ((iExpI r).div_const (r^2)) ?_ ?_
 · exact (cEm.continuousOn.div (continuous_pow 2).continuousOn (fun s hs=>pow_ne_zero 2 (nG (lt_trans hr hs)))).aestronglyMeasurable mIoi
 · filter_upwards [aeM mIoi] with s hs;have hsr:r < s:=hs;have hsp:0 < s:=lt_trans hr hsr;rw [norm_eq_abs,aP (by positivity)];exact div_le_div_of_nonneg_left (eNn _) (by positivity) (by nlinarith)
lemma iMExp {r:R} (hr:0≤ r):IntegrableOn (fun s:R=>s*em s) (Ioi r):=by
 have h:Integrable (fun s:R=>exp (-(1/8:R)*s^2)) volume :=
   integrable_exp_neg_mul_sq (by norm_num:(0:R) < 1/8)
 refine Integrable.mono' (h.const_mul 4).integrableOn ?_ ?_
 · exact (continuous_id.mul cEm).aestronglyMeasurable
 · filter_upwards [aeM mIoi] with s hs
   have hs0:0≤ s:=lT hr (lL hs)
   rw [norm_eq_abs,aN (mul_nonneg hs0 (eNn _))]
   have h1:s≤ 4*exp (s^2/8):=by
     have hexp:1+s^2/8≤ exp (s^2/8):=by linarith [add_one_le_exp (s^2/8)]
     nlinarith [sq_nonneg (s - 2)]
   calc s*em s
       ≤ (4*exp (s^2/8))*em s:=by gcongr
     _=4*exp (-(1/8:R)*s^2):=by rw [mul_assoc, ← exp_add];congr 2;ring
lemma dNExp (s:R):HasDerivAt (fun x:R=>-em x) (em s*(s/2)) s:=by
 have h1:HasDerivAt (fun x:R=>-(x^2/4)) (-(s/2)) s:=by
   refine (((hasDerivAt_pow 2 s).div_const 4).neg).congr_deriv ?_
   ring
 refine (h1.exp.neg).congr_deriv ?_
 ring
def g (r:R):R:=ep r * ∫ s in Ioi r,em s
def t1 (r:R):R:=1 - (r/2)*g r
lemma cg:ContinuousOn g (Ici 0):=by
 refine cEp.continuousOn.mul ?_
 exact cIntI (iExpI 0)
lemma ct1:ContinuousOn t1 (Ici 0) :=
 cC.sub ((cId.div_const 2).mul cg)
lemma dgP {r:R} (hr:0 < r):HasDerivAt g (r/2*g r - 1) r:=by
 have hI:HasDerivAt (fun x=>∫ s in Ioi x,em s) (-em r) r :=
   dIntI (iExpI 0)
     cEm.continuousOn hr
 have hexp:HasDerivAt (fun x=>ep x) (ep r*(r/2)) r:=by
   have h1:HasDerivAt (fun x:R=>x^2/4) (r/2) r :=
     ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
   exact h1.exp
 refine (hexp.fun_mul hI).congr_deriv ?_
 unfold g
 rw [mul_neg, ← exp_add]
 have h0:r^2/4 + -(r^2/4)=0:=by ring
 rw [h0,exp_zero]
 ring
lemma dt1P {r:R} (hr:0 < r):HasDerivAt t1 (r/2*t1 r - g r/2) r:=by
 have h1:HasDerivAt (fun x=>x/2) (1/2) r:=by simpa using (hasDerivAt_id r).div_const 2
 refine ((hasDerivAt_const r (1:R)).fun_sub (h1.fun_mul (dgP hr))).congr_deriv ?_
 unfold t1
 ring
lemma dt1pP {r:R} (hr:0 < r):HasDerivAt (fun x=>x/2*t1 x - g x/2) (t1 r+r/2*(r/2*t1 r - g r/2)) r:=by
 have h1:HasDerivAt (fun x=>x/2) (1/2) r:=by simpa using (hasDerivAt_id r).div_const 2
 refine ((h1.fun_mul (dt1P hr)).fun_sub ((dgP hr).div_const 2)).congr_deriv ?_
 unfold t1
 ring
lemma g0Eq:g 0 = √π:=by
 unfold g
 unfold ep;have h0:(0:R)^2/4=0:=by ring
 rw [h0,exp_zero,one_mul]
 have hgauss:=integral_gaussian_Ioi (1/4:R);have hcongr:(∫ s in Ioi (0:R),em s) =
     ∫ s in Ioi (0:R),exp (-(1/4:R)*s^2):=by
   congr 1;ext s;unfold em;congr 1;ring
 rw [hcongr,hgauss]
 have hpi:π / (1/4:R)=4 * π:=by ring
 rw [hpi,Real.sqrt_mul (by norm_num:(0:R)≤ 4)]
 have h4:√(4:R)=2:=by rw [show (4:R)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
 rw [h4];ring
lemma tExpB {C:R} {f:R→R} (hf:∀ᶠ s in atTop, |f s| ≤ C):Tendsto (fun s=>em s*f s) atTop (𝓝 0):=by
 have hexp:Tendsto (fun s:R=>em s) atTop (𝓝 0):=by
   refine tendsto_exp_atBot.comp ?_
   refine tendsto_neg_atTop_atBot.comp ?_
   exact (tendsto_pow_atTop (by norm_num:2≠ 0)).atTop_div_const (by norm_num)
 refine squeeze_zero_norm' ?_ (by simpa using hexp.mul_const (max C 0))
 filter_upwards [hf] with s hs
 rw [norm_eq_abs,abs_mul,aP (ePs _)]
 exact mLl (lT hs (le_max_left _ _)) (eNn _)
lemma mg2 {r:R} (hr:0≤ r):r*g r≤ 2:=by
 by_cases hr0:r=0
 · subst hr0;norm_num
 have hrpos:0 < r:=lt_of_le_of_ne hr (Ne.symm hr0);have hint_s:∫ s in Ioi r,s*em s=2*em r:=by
   have hF:=iNeg
     (F:=fun s=>-2*em s) (F':=fun s=>s*em s) (r:=r)
     (fun s _=>by
       have h1:HasDerivAt (fun x:R=>-(x^2/4)) (-(s/2)) s :=
         (((hasDerivAt_pow 2 s).div_const 4).neg).congr_deriv (by ring)
       exact (h1.exp.const_mul (-2:R)).congr_deriv (by ring))
     (continuous_id.mul cEm).continuousOn
     (iMExp hr)
     (by
       simpa [mul_comm] using tExpB (C:=2) (f:=fun _=>(-2:R))
         (Eventually.of_forall fun _=>by norm_num))
   linarith
 have hmono:∫ s in Ioi r,r*em s≤ ∫ s in Ioi r,s*em s:=by
   refine sM ((iExpI r).const_mul r)
     (iMExp hr) mIoi ?_
   intro s hs
   exact mLr (lL hs) (eNn _)
 rw [integral_const_mul,hint_s] at hmono
 unfold g
 have:r*(ep r * ∫ s in Ioi r,em s) =
     ep r*(r * ∫ s in Ioi r,em s):=by ring
 rw [this]
 calc ep r*(r * ∫ s in Ioi r,em s)
     ≤ ep r*(2*em r):=by gcongr
   _=2:=by
     rw [mul_left_comm, ← exp_add]
     have h0:r^2/4 + -(r^2/4)=0:=by ring
     rw [h0,exp_zero,mul_one]
lemma g2 {r:R} (hr:0≤ r):g r≤ 2:=by
 have hanti:AntitoneOn g (Ici 0):=by
   refine antitoneOn_of_deriv_nonpos (convex_Ici 0) cg ?_ ?_
   · intro x hx
     rw [interior_Ici] at hx
     exact (dgP hx).differentiableAt.differentiableWithinAt
   · intro x hx
     rw [interior_Ici] at hx
     rw [(dgP hx).deriv]
     linarith [mg2 (lL hx)]
 have hle:g r≤ g 0:=hanti (mem_Ici.mpr le_rfl) hr hr;have hsqrt:√π ≤ 2:=by
   rw [← Real.sqrt_sq (by norm_num:(0:R)≤ 2)]
   exact Real.sqrt_le_sqrt (by linarith [pi_lt_four])
 linarith [g0Eq]
lemma gLow1 {r:R} (_hr:0≤ r):2*r/(r^2+2)≤ g r:=by
 set F:R→R:=fun s=>-em s*(2*s/(s^2+2))
 set F':R→R:=fun s=>em s*((s^4+4*s^2 - 4)/(s^2+2)^2)
 have hpos:∀ s:R,s^2+2≠ 0:=fun s=>by positivity
 have hderiv:∀ s≥ r,HasDerivAt F (F' s) s:=by
   intro s _
   have h1:=dNExp s;have h2:HasDerivAt (fun x:R=>2*x/(x^2+2)) ((4 - 2*s^2)/(s^2+2)^2) s:=by
     have hn:HasDerivAt (fun x:R=>2*x) 2 s:=by simpa using (hasDerivAt_id s).const_mul 2
     have hd:HasDerivAt (fun x:R=>x^2+2) (2*s) s:=by simpa using (hasDerivAt_pow 2 s).add_const 2
     refine (hn.fun_div hd (hpos s)).congr_deriv ?_
     field_simp [hpos s];ring
   refine (h1.fun_mul h2).congr_deriv ?_
   dsimp only [F']
   field_simp [hpos s];ring
 have hcont:ContinuousOn F' (Ici r):=by
   refine cEm.continuousOn.mul ?_
   refine ContinuousOn.div ?_ ?_ (fun s _=>pow_ne_zero 2 (hpos s))
   · fun_prop
   · fun_prop
 have hint:IntegrableOn F' (Ioi r):=by
   refine Integrable.mono' (iExpI r)
     ((hcont.mono IoiC).aestronglyMeasurable mIoi) ?_
   filter_upwards [aeM mIoi] with s _
   dsimp only [F']
   rw [norm_eq_abs,abs_mul,aP (ePs _)]
   have hle:|(s^4+4*s^2 - 4)/(s^2+2)^2| ≤ 1:=by
     rw [abs_div,aP (by positivity:0 < (s^2+2)^2),div_le_one (by positivity)]
     rw [abs_le]
     constructor <;> nlinarith [sq_nonneg s,sq_nonneg (s^2)]
   simpa using mLl hle (eNn _)
 have hlim:Tendsto F atTop (𝓝 0):=by
   have hbd:∀ᶠ (s:R) in atTop, |-(2*s/(s^2+2))| ≤ 1:=by
     filter_upwards [evGe (0:R)] with s hs
     rw [abs_neg,aN (by positivity),div_le_one (by positivity)]
     nlinarith [sq_nonneg (s - 1)]
   have:=tExpB hbd
   simpa [F,neg_mul,mul_neg] using this
 have hI:=iNeg hderiv hcont hint hlim;have hmono:∫ s in Ioi r,F' s≤ ∫ s in Ioi r,em s:=by
   refine sM hint (iExpI r) mIoi ?_
   intro s _
   dsimp only [F']
   have hle:(s^4+4*s^2 - 4)/(s^2+2)^2≤ 1:=by
     rw [div_le_one (by positivity)]
     nlinarith [sq_nonneg s]
   simpa using mLl hle (eNn _)
 rw [hI] at hmono
 dsimp only [F] at hmono
 rw [neg_mul,neg_neg] at hmono
 unfold g
 calc 2*r/(r^2+2)
     = ep r*(em r*(2*r/(r^2+2))):=by
       rw [← mul_assoc, ← exp_add]
       have h0:r^2/4 + -(r^2/4)=0:=by ring
       rw [h0,exp_zero,one_mul]
   _≤ ep r * ∫ s in Ioi r,em s:=by gcongr
lemma gLow2 {r:R} (hr:0≤ r):2/(r+2)≤ g r:=by
 set F:R→R:=fun s=>-em s*(2/(s+2))
 set F':R→R:=fun s=>em s*((s^2+2*s+2)/(s+2)^2)
 have hpos:∀ s≥ r,s+2≠ 0:=fun s hs=>by linarith
 have hderiv:∀ s≥ r,HasDerivAt F (F' s) s:=by
   intro s hs
   have h1:=dNExp s;have h2:HasDerivAt (fun x:R=>2/(x+2)) (-2/(s+2)^2) s:=by
     have hd:HasDerivAt (fun x:R=>x+2) 1 s:=by simpa using (hasDerivAt_id s).add_const 2
     refine ((hasDerivAt_const s (2:R)).fun_div hd (hpos s hs)).congr_deriv ?_
     field_simp [hpos s hs];ring
   refine (h1.fun_mul h2).congr_deriv ?_
   dsimp only [F']
   field_simp [hpos s hs]
 have hcont:ContinuousOn F' (Ici r):=by
   refine cEm.continuousOn.mul ?_
   refine ContinuousOn.div ?_ ?_ (fun s hs=>pow_ne_zero 2 (hpos s hs))
   · fun_prop
   · fun_prop
 have hint:IntegrableOn F' (Ioi r):=by
   refine Integrable.mono' (iExpI r)
     ((hcont.mono IoiC).aestronglyMeasurable mIoi) ?_
   filter_upwards [aeM mIoi] with s hs
   dsimp only [F']
   have hs0:0≤ s:=lT hr (lL hs)
   rw [norm_eq_abs,abs_mul,aP (ePs _)]
   have hle:|(s^2+2*s+2)/(s+2)^2| ≤ 1:=by
     rw [aN (by positivity),div_le_one (by positivity)]
     nlinarith
   simpa using mLl hle (eNn _)
 have hlim:Tendsto F atTop (𝓝 0):=by
   have hbd:∀ᶠ (s:R) in atTop, |-(2/(s+2))| ≤ 1:=by
     filter_upwards [evGe (0:R)] with s hs
     rw [abs_neg,aN (by positivity),div_le_one (by linarith)]
     linarith
   have:=tExpB hbd
   simpa [F,neg_mul,mul_neg] using this
 have hI:=iNeg hderiv hcont hint hlim;have hmono:∫ s in Ioi r,F' s≤ ∫ s in Ioi r,em s:=by
   refine sM hint (iExpI r) mIoi ?_
   intro s hs
   dsimp only [F']
   have hs0:0≤ s:=lT hr (lL hs);have hle:(s^2+2*s+2)/(s+2)^2≤ 1:=by
     rw [div_le_one (by positivity)]
     nlinarith
   simpa using mLl hle (eNn _)
 rw [hI] at hmono
 dsimp only [F] at hmono
 rw [neg_mul,neg_neg] at hmono
 unfold g
 calc 2/(r+2)
     = ep r*(em r*(2/(r+2))):=by
       rw [← mul_assoc, ← exp_add]
       have h0:r^2/4 + -(r^2/4)=0:=by ring
       rw [h0,exp_zero,one_mul]
   _≤ ep r * ∫ s in Ioi r,em s:=by gcongr
lemma gLow3 {r:R} (hr:0≤ r):1/(1+r)≤ g r:=by
 have h1:1/(1+r)≤ 2/(r+2):=by
   rw [div_le_div_iff₀ (by linarith) (by linarith)]
   linarith
 exact lT h1 (gLow2 hr)
lemma gP {r:R} (hr:0≤ r):0 < g r :=
 lt_of_lt_of_le (by positivity) (gLow3 hr)
lemma gUp4 {r:R} (hr:0≤ r):(1+r)*g r≤ 4:=by linarith [g2 hr,mg2 hr]
lemma gW2 {r:R} (hr:0≤ r):(1+r^2)/(1+r)*g r≤ 2:=by
 by_cases h1:r≤ 1
 · have hq:(1+r^2)/(1+r)≤ 1:=by
     rw [div_le_one (by linarith)]
     nlinarith
   calc (1+r^2)/(1+r)*g r≤ 1*g r:=by gcongr;exact lL (gP hr)
     _≤ 2:=by linarith [g2 hr]
 · push Not at h1
   have hq:(1+r^2)/(1+r)≤ r:=by
     rw [div_le_iff₀ (by linarith)]
     nlinarith
   calc (1+r^2)/(1+r)*g r≤ r*g r:=by gcongr;exact lL (gP hr)
     _≤ 2:=mg2 hr
lemma t1Up1 {r:R} (hr:0≤ r):t1 r≤ 2/(r^2+2):=by
 unfold t1
 have h:=gLow1 hr;have h1:r/2*(2*r/(r^2+2))≤ r/2*g r:=by gcongr
 have h2:1 - r/2*(2*r/(r^2+2))=2/(r^2+2):=by field_simp [show r^2+2≠ 0 by positivity];ring
 linarith
lemma t1Up2 {r:R} (hr:0≤ r):t1 r≤ 2/(1+r^2):=by
 have h1:2/(r^2+2)≤ 2/(1+r^2):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   linarith
 exact lT (t1Up1 hr) h1
lemma t1Eq {r:R} (hr:0 < r):t1 r=r*ep r * ∫ s in Ioi r,em s/s^2:=by
 have hii:=iEmSq hr;have hIBP:∫ s in Ioi r,(em s+2*(em s/s^2)) =
     2/r*em r:=by
   have hF:=iNeg
     (F:=fun s=>-em s*(2/s))
     (F':=fun s=>em s+2*(em s/s^2)) (r:=r)
     (fun s hs=>by
       have hsne:s≠ 0:=nG (lt_of_lt_of_le hr hs);have h1:=dNExp s;have h2:HasDerivAt (fun x:R=>2/x) (-2/s^2) s:=by
         refine ((hasDerivAt_const s (2:R)).fun_div (hasDerivAt_id s) hsne).congr_deriv ?_
         simp only [id_eq];field_simp [hsne];ring
       refine (h1.fun_mul h2).congr_deriv ?_;field_simp [hsne])
     (cEm.continuousOn.add
       (cC.mul (cEm.continuousOn.div
         (continuous_pow 2).continuousOn (fun s hs=>pow_ne_zero 2 (nG (lt_of_lt_of_le hr hs))))))
     ((iExpI r).add (hii.const_mul 2))
     (by
       have hbd:∀ᶠ (s:R) in atTop, |-(2/s)| ≤ 2:=by
         filter_upwards [evGe (1:R)] with s hs
         rw [abs_neg,aN (by positivity),div_le_iff₀ (by linarith)];linarith
       simpa [neg_mul,mul_neg] using tExpB hbd)
   simpa [neg_mul,mul_comm] using hF
 rw [integral_add (iExpI r) (hii.const_mul 2),integral_const_mul] at hIBP
 unfold t1 g
 have hlin:∫ s in Ioi r,em s =
     2/r*em r - 2 * ∫ s in Ioi r,em s/s^2:=by linarith
 rw [hlin]
 have hc0:ep r*em r=1:=by
   rw [← exp_add]
   have h0:r^2/4 + -(r^2/4)=0:=by ring
   rw [h0,exp_zero]
 field_simp [nG hr];nlinarith [hc0]
lemma t1Lo1 {r:R} (hr:0≤ r):2/(r^2+6)≤ t1 r:=by
 by_cases hr0:r=0
 · subst hr0;unfold t1;norm_num
 have hrpos:0 < r:=lt_of_le_of_ne hr (Ne.symm hr0);have hii:=iEmSq hrpos;have hθeq:=t1Eq hrpos
 set F₅:R→R:=fun s=>-em s*(2/(s^3+6*s))
 set F₅':R→R:=fun s=>em s*((s^4+12*s^2+12)/(s^2*(s^2+6)^2))
 have hden:∀ s≥ r,s^3+6*s≠ 0:=fun s hs=>by
   have:0 < s:=lt_of_lt_of_le hrpos hs;positivity
 have hd5:∀ s≥ r,HasDerivAt F₅ (F₅' s) s:=by
   intro s hs
   have hspos:0 < s:=lt_of_lt_of_le hrpos hs;have h1:=dNExp s;have h2:HasDerivAt (fun x:R=>2/(x^3+6*x))
       (-2*(3*s^2+6)/(s^3+6*s)^2) s:=by
     have hd:HasDerivAt (fun x:R=>x^3+6*x) (3*s^2+6) s:=by
       refine ((hasDerivAt_pow 3 s).fun_add ((hasDerivAt_id s).const_mul 6)).congr_deriv ?_
       ring
     refine ((hasDerivAt_const s (2:R)).fun_div hd (hden s hs)).congr_deriv ?_
     field_simp [hden s hs];ring
   refine (h1.fun_mul h2).congr_deriv ?_
   dsimp only [F₅']
   have hsne:s≠ 0:=nG hspos;have h6:s^2+6≠ 0:=by positivity
   field_simp [hden s hs,hsne,h6];ring
 have hc5:ContinuousOn F₅' (Ici r):=by
   refine cEm.continuousOn.mul ?_
   refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
   intro s hs
   have hspos:0 < s:=lt_of_lt_of_le hrpos hs
   positivity
 have hi5:IntegrableOn F₅' (Ioi r):=by
   refine Integrable.mono' hii
     ((hc5.mono IoiC).aestronglyMeasurable mIoi) ?_
   filter_upwards [aeM mIoi] with s hs
   dsimp only [F₅']
   have hspos:0 < s:=lt_trans hrpos hs
   rw [norm_eq_abs,aN (by positivity)]
   have hle:(s^4+12*s^2+12)/(s^2*(s^2+6)^2)≤ 1/s^2:=by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith [sq_nonneg s]
   calc em s*((s^4+12*s^2+12)/(s^2*(s^2+6)^2))
       ≤ em s*(1/s^2):=by gcongr
     _=em s/s^2:=by ring
 have hl5:Tendsto F₅ atTop (𝓝 0):=by
   have hbd:∀ᶠ (s:R) in atTop, |-(2/(s^3+6*s))| ≤ 1:=by
     filter_upwards [evGe (1:R)] with s hs
     rw [abs_neg,aN (by positivity),div_le_one (by positivity)]
     have h1:1≤ s^3:=one_le_pow₀ hs
     linarith
   simpa [F₅,neg_mul,mul_neg] using tExpB hbd
 have hI5:=iNeg hd5 hc5 hi5 hl5;have hm5:∫ s in Ioi r,F₅' s≤ ∫ s in Ioi r,em s/s^2:=by
   refine sM hi5 hii mIoi ?_
   intro s hs
   dsimp only [F₅']
   have hspos:0 < s:=lt_trans hrpos hs;have hle:(s^4+12*s^2+12)/(s^2*(s^2+6)^2)≤ 1/s^2:=by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith [sq_nonneg s]
   calc em s*((s^4+12*s^2+12)/(s^2*(s^2+6)^2))
       ≤ em s*(1/s^2):=by gcongr
     _=em s/s^2:=by ring
 rw [hI5] at hm5
 dsimp only [F₅] at hm5
 rw [neg_mul,neg_neg] at hm5
 rw [hθeq]
 have hc0:ep r*em r=1:=by
   rw [← exp_add]
   have h0:r^2/4 + -(r^2/4)=0:=by ring
   rw [h0,exp_zero]
 calc 2/(r^2+6)
     = r*ep r*(em r*(2/(r^3+6*r))):=by
       have hfac:r^3+6*r=r*(r^2+6):=by ring
       rw [hfac]
       field_simp [nG hrpos,show r^2+6≠ 0 by positivity]
       nlinarith [hc0]
   _≤ r*ep r * ∫ s in Ioi r,em s/s^2:=by gcongr
lemma t1Lo2 {r:R} (hr:0≤ r):1/(3*(1+r^2))≤ t1 r:=by
 have h1:1/(3*(1+r^2))≤ 2/(r^2+6):=by
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith
 exact lT h1 (t1Lo1 hr)
lemma t1P {r:R} (hr:0≤ r):0 < t1 r :=
 lt_of_lt_of_le (by positivity) (t1Lo2 hr)
lemma tMg:Tendsto (fun r=>r*g r) atTop (𝓝 2):=by
 have hlow:Tendsto (fun r:R=>2*r^2/(r^2+2)) atTop (𝓝 2):=by
   have h1:(fun r:R=>2/(1+2/r^2)) =ᶠ[atTop] (fun r:R=>2*r^2/(r^2+2)):=by
     filter_upwards [eventually_gt_atTop (0:R)] with r hr
     field_simp [nG hr,show r^2+2≠ 0 by positivity]
   refine Tendsto.congr' h1 ?_
   have hinv:Tendsto (fun r:R=>2/r^2) atTop (𝓝 0) :=
     tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num:2≠ 0))
   have hlim2:Tendsto (fun r:R=>2/(1+2/r^2)) atTop (𝓝 (2/(1+0))) :=
     tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
   simpa using hlim2
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
 · filter_upwards [evGe (0:R)] with r hr
   have h:=gLow1 hr
   calc 2*r^2/(r^2+2)=r*(2*r/(r^2+2)):=by ring
     _≤ r*g r:=by gcongr
 · filter_upwards [evGe (0:R)] with r hr
   exact mg2 hr
lemma tSt1:Tendsto (fun r=>r^2*t1 r) atTop (𝓝 2):=by
 have hlim:∀ c:R,Tendsto (fun r:R=>2*r^2/(r^2+c)) atTop (𝓝 2):=by
   intro c
   have h1:(fun r:R=>2/(1+c/r^2)) =ᶠ[atTop] (fun r:R=>2*r^2/(r^2+c)):=by
     filter_upwards [eventually_gt_atTop (max 0 (-c)+1)] with r hr
     have hrpos:0 < r:=by linarith [le_max_left (0:R) (-c)]
     have hden:r^2+c≠ 0:=by nlinarith [le_max_right (0:R) (-c)]
     field_simp [nG hrpos,hden]
   refine Tendsto.congr' h1 ?_
   have hinv:Tendsto (fun r:R=>c/r^2) atTop (𝓝 0) :=
     tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num:2≠ 0))
   have hlim2:Tendsto (fun r:R=>2/(1+c/r^2)) atTop (𝓝 (2/(1+0))) :=
     tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
   simpa using hlim2
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 6) (hlim 2) ?_ ?_
 · filter_upwards [evGe (0:R)] with r hr
   calc 2*r^2/(r^2+6)=r^2*(2/(r^2+6)):=by ring
     _≤ r^2*t1 r:=by gcongr;exact t1Lo1 hr
 · filter_upwards [evGe (0:R)] with r hr
   calc r^2*t1 r≤ r^2*(2/(r^2+2)):=by gcongr;exact t1Up1 hr
     _=2*r^2/(r^2+2):=by ring
abbrev St:=BoundedContinuousFunction (Ici (0:R)) (R × R × R)
def Bl:Set St:=Metric.closedBall 0 1
lemma clBl:IsClosed Bl:=Metric.isClosed_closedBall
instance:CompleteSpace Bl:=clBl.completeSpace_coe
def b0:Bl:=⟨0,Metric.mem_closedBall_self (by norm_num)⟩
def cl (r:R):Ici (0:R):=⟨max r 0,le_max_right r 0⟩
lemma ccl:Continuous cl :=
 Continuous.subtype_mk (continuous_id.max continuous_const) _
def qn (x:St) (r:R):R:=(x (cl r)).1
def un (x:St) (r:R):R:=(x (cl r)).2.1
def tn (x:St) (r:R):R:=(x (cl r)).2.2
lemma cqn (x:St):Continuous (qn x) :=
 continuous_fst.comp (x.continuous.comp ccl)
lemma cun (x:St):Continuous (un x) :=
 continuous_fst.comp (continuous_snd.comp (x.continuous.comp ccl))
lemma ctn (x:St):Continuous (tn x) :=
 continuous_snd.comp (continuous_snd.comp (x.continuous.comp ccl))
lemma qnN (x:St) (r:R):|qn x r| ≤ ‖x‖:=by
 have h1:‖x (cl r)‖ ≤ ‖x‖:=BoundedContinuousFunction.norm_coe_le_norm x (cl r);have h2:|qn x r| ≤ ‖x (cl r)‖:=by
   unfold qn
   rw [Prod.norm_def, ← norm_eq_abs]
   exact le_max_left _ _
 exact lT h2 h1
lemma unN (x:St) (r:R):|un x r| ≤ ‖x‖:=by
 have h1:‖x (cl r)‖ ≤ ‖x‖:=BoundedContinuousFunction.norm_coe_le_norm x (cl r);have h2:|un x r| ≤ ‖x (cl r)‖:=by
   unfold un
   rw [Prod.norm_def,Prod.norm_def, ← norm_eq_abs]
   exact lT (le_max_left _ _) (le_max_right _ _)
 exact lT h2 h1
lemma tnN (x:St) (r:R):|tn x r| ≤ ‖x‖:=by
 have h1:‖x (cl r)‖ ≤ ‖x‖:=BoundedContinuousFunction.norm_coe_le_norm x (cl r);have h2:|tn x r| ≤ ‖x (cl r)‖:=by
   unfold tn
   rw [Prod.norm_def,Prod.norm_def, ← norm_eq_abs]
   exact lT (le_max_right _ _) (le_max_right _ _)
 exact lT h2 h1
lemma qn1 {x:St} (hx:x∈Bl) (r:R):|qn x r| ≤ 1:=by
 have hx1:‖x‖ ≤ 1:=by simpa [Bl,Metric.mem_closedBall,dist_zero_right] using hx
 exact lT (qnN x r) hx1
lemma un1 {x:St} (hx:x∈Bl) (r:R):|un x r| ≤ 1:=by
 have hx1:‖x‖ ≤ 1:=by simpa [Bl,Metric.mem_closedBall,dist_zero_right] using hx
 exact lT (unN x r) hx1
lemma tn1 {x:St} (hx:x∈Bl) (r:R):|tn x r| ≤ 1:=by
 have hx1:‖x‖ ≤ 1:=by simpa [Bl,Metric.mem_closedBall,dist_zero_right] using hx
 exact lT (tnN x r) hx1
lemma dqn (x y:St) (r:R):|qn x r - qn y r| ≤ dist x y:=by
 have h:qn x r - qn y r=qn (x - y) r:=rfl
 rw [h,dist_eq_norm]
 exact qnN (x - y) r
lemma dun (x y:St) (r:R):|un x r - un y r| ≤ dist x y:=by
 have h:un x r - un y r=un (x - y) r:=rfl
 rw [h,dist_eq_norm]
 exact unN (x - y) r
lemma dtn (x y:St) (r:R):|tn x r - tn y r| ≤ dist x y:=by
 have h:tn x r - tn y r=tn (x - y) r:=rfl
 rw [h,dist_eq_norm]
 exact tnN (x - y) r
lemma eSub1 {a:R} (ha:|a| ≤ 1/2):|exp a - 1| ≤ 2 * |a|:=by
 rcases le_total 0 a with h0 | h0
 · have ha1:a≤ 1/2:=by rwa [aN h0] at ha
   have hlow:1≤ exp a:=by linarith [add_one_le_exp a]
   rw [aN (by linarith),aN h0]
   have hinv:1 - a≤ exp (-a):=by linarith [add_one_le_exp (-a)]
   have hmul:(1 - a)*exp a≤ 1:=by
    calc (1 - a)*exp a≤ exp (-a)*exp a:=by gcongr
       _=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
   nlinarith
 · have ha1:-a≤ 1/2:=by rwa [abs_of_nonpos h0] at ha
   have hup:exp a≤ 1:=exp_le_one_iff.mpr h0;have hlow:1+a≤ exp a:=by linarith [add_one_le_exp a]
   rw [abs_of_nonpos (by linarith),abs_of_nonpos h0]
   linarith
lemma eLe2 {a:R} (ha:a≤ 1/2):exp a≤ 2:=by
 have hinv:1 - a≤ exp (-a):=by linarith [add_one_le_exp (-a)]
 have hmul:(1 - a)*exp a≤ 1:=by
  calc (1 - a)*exp a≤ exp (-a)*exp a:=by gcongr
     _=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
 nlinarith [ePs a]
lemma eSub {a b:R} (ha:|a| ≤ 1/4) (hb:|b| ≤ 1/4):|exp a - exp b| ≤ 4 * |a - b|:=by
 have hab:|a - b| ≤ 1/2:=by
  calc |a - b| ≤ |a| + |b|:=abs_sub a b
     _≤ 1/4+1/4:=aL ha hb
     _=1/2:=by norm_num
 have hb_le:b≤ 1/2:=by linarith [(abs_le.mp hb).2]
 have hfac:exp a - exp b=exp b*(exp (a - b) - 1):=by rw [mul_sub, ← exp_add,mul_one];ring_nf
 rw [hfac,abs_mul,aP (ePs b)]
 calc exp b * |exp (a - b) - 1|
     ≤ 2*(2 * |a - b|):=mul_le_mul (eLe2 hb_le)
       (eSub1 hab) (abs_nonneg _) (by norm_num)
   _=4 * |a - b|:=by ring
def qo (x:St) (r:R):R:=aq*qn x r/(1+r)
def Po (x:St) (r:R):R:=exp (qo x r)
def uo (x:St) (r:R):R:=au*un x r/(1+r^2)
def Uo (x:St) (r:R):R:=eps*g r+uo x r
def vo (x:St) (r:R):R:=at_*tn x r/(1+r^2)
def To (x:St) (r:R):R:=cT*eps^2*t1 r+vo x r
def Ru (x:St) (r:R):R :=
 r/2*(Po x r - 1)*Uo x r+Po x r*Uo x r^2+Po x r*To x r
def Up (x:St) (r:R):R :=
 r/2*Po x r*Uo x r+Po x r*Uo x r^2+Po x r*To x r - eps
def Eo (x:St) (r:R):R:=Uo x r^2/2+To x r
def Mo (x:St) (r:R):R:=Po x r*Eo x r - To x r
def No (x:St) (r:R):R:=Uo x r*Po x r*(Eo x r+To x r) - Uo x r*Up x r
lemma UpD (x:St) (r:R):Up x r = -(eps*t1 r)+r/2*uo x r+Ru x r:=by
 unfold Up Ru Uo t1
 ring
lemma MD (x:St) (r:R):Mo x r=Po x r*Uo x r^2/2+(Po x r - 1)*To x r:=by
 unfold Mo Eo
 ring
def Uw:R:=5*eps
def Tw:R:=4400*eps^2
def Ruw:R:=aq*Uw+2*Uw^2+4*Tw
def Upw:R:=4*eps+au+Ruw
def Mw:R:=Uw^2+2*aq*Tw
def Nw:R:=Uw*(Uw^2+8*Tw+Upw)
lemma qLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|qo x r| ≤ aq/(1+r):=by
 unfold qo
 rw [abs_div,abs_mul,aP aqP,aP (by linarith:0 < 1+r)]
 have hq0:=lL aqP
 calc aq * |qn x r| / (1+r)≤ aq*1/(1+r):=by gcongr;exact qn1 hx r
   _=aq/(1+r):=by ring
lemma qLeQ {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|qo x r| ≤ 1/4:=by
 have h1:=qLe hx hr;have h2:aq/(1+r)≤ aq:=div_le_self (lL aqP) (by linarith);have h3:aq≤ 1/4:=by unfold aq del;norm_num
 linarith
lemma PLe2 {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):Po x r≤ 2 :=
 eLe2 (by linarith [(abs_le.mp (qLeQ hx hr)).2])
lemma PPo (x:St) (r:R):0 < Po x r:=ePs _
lemma Pm1Le {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Po x r - 1| ≤ 2*aq/(1+r):=by
 have h1:=eSub1 (by linarith [qLeQ hx hr]:|qo x r| ≤ 1/2);have h2:=qLe hx hr
 unfold Po
 calc _≤ 2 * |qo x r|:=h1
   _≤ 2*(aq/(1+r)):=by linarith
   _=2*aq/(1+r):=by ring
lemma uLe {x:St} (hx:x∈Bl) {r:R}:|uo x r| ≤ au/(1+r^2):=by
 unfold uo
 rw [abs_div,abs_mul,aP auP,aP (by positivity:0 < 1+r^2)]
 have hu0:=lL auP
 calc au * |un x r| / (1+r^2)≤ au*1/(1+r^2):=by gcongr;exact un1 hx r
   _=au/(1+r^2):=by ring
lemma ULe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Uo x r| ≤ Uw/(1+r):=by
 unfold Uo Uw
 have hε0:=lL eP;have h1:|eps*g r| ≤ 4*eps/(1+r):=by
   rw [aP (mul_pos eP (gP hr)),le_div_iff₀ (by linarith)]
   calc eps*g r*(1+r)=eps*((1+r)*g r):=by ring
     _≤ eps*4:=by gcongr;exact gUp4 hr
     _=4*eps:=by ring
 have h2':|uo x r| ≤ eps/(1+r):=by
  calc |uo x r| ≤ au/(1+r^2):=uLe hx
     _≤ eps/(1+r):=by
       rw [div_le_div_iff₀ (by positivity) (by linarith)]
       have hα:2*au≤ eps:=by unfold au eps del;norm_num
       have hsq:1+r≤ 2*(1+r^2):=by nlinarith [sq_nonneg (r - 1)]
       nlinarith [auP]
 calc _≤ |eps*g r| + |uo x r|:=aA _ _
   _≤ 4*eps/(1+r)+eps/(1+r):=aL h1 h2'
   _=5*eps/(1+r):=by ring
lemma UGe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):eps/(2*(1+r))≤ Uo x r:=by
 unfold Uo
 have hε0:=lL eP;have h1:eps/(1+r)≤ eps*g r:=by
  calc eps/(1+r)=eps*(1/(1+r)):=by ring
     _≤ eps*g r:=by gcongr;exact gLow3 hr
 have h2:|uo x r| ≤ eps/(2*(1+r)):=by
  calc |uo x r| ≤ au/(1+r^2):=uLe hx
     _≤ eps/(2*(1+r)):=by
       rw [div_le_div_iff₀ (by positivity) (by linarith)]
       have hα:4*au≤ eps:=by unfold au eps del;norm_num
       have hsq:1+r≤ 2*(1+r^2):=by nlinarith [sq_nonneg (r - 1)]
       nlinarith [auP]
 have h3:=(abs_le.mp h2).1;have hhalf:eps/(2*(1+r))=eps/(1+r) - eps/(2*(1+r)):=by field_simp [show 1+r≠ 0 by linarith];ring
 linarith
lemma UPo {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):0 < Uo x r :=
 lt_of_lt_of_le (div_pos eP (by linarith)) (UGe hx hr)
lemma hUGe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):r/2+eps/(2*(1+r))≤ r/2+Uo x r:=by
 linarith [UGe hx hr]
lemma hUPos {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):0 < r/2+Uo x r :=
 lt_of_lt_of_le (add_pos_of_nonneg_of_pos (by linarith) (div_pos eP (by linarith))) (hUGe hx hr)
lemma vLe {x:St} (hx:x∈Bl) {r:R}:|vo x r| ≤ at_/(1+r^2):=by
 unfold vo
 rw [abs_div,abs_mul,aP atP,aP (by positivity:0 < 1+r^2)]
 have ht0:=lL atP
 calc at_ * |tn x r| / (1+r^2)≤ at_*1/(1+r^2):=by gcongr;exact tn1 hx r
   _=at_/(1+r^2):=by ring
lemma TLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|To x r| ≤ Tw/(1+r^2):=by
 unfold To Tw cT
 have hε2:0 < eps^2:=pow_pos eP 2;have h1:|2000*eps^2*t1 r| ≤ 4000*eps^2/(1+r^2):=by
   rw [aP (mul_pos (mul_pos (by norm_num) hε2) (t1P hr))]
   calc 2000*eps^2*t1 r≤ 2000*eps^2*(2/(1+r^2)):=by
         gcongr;exact t1Up2 hr
     _=4000*eps^2/(1+r^2):=by ring
 have h2:|vo x r| ≤ 400*eps^2/(1+r^2):=by simpa [at_] using vLe hx (r:=r)
 calc _≤ |2000*eps^2*t1 r| + |vo x r|:=aA _ _
   _≤ 4000*eps^2/(1+r^2)+400*eps^2/(1+r^2):=aL h1 h2
   _=4400*eps^2/(1+r^2):=by ring
lemma TGe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):200*eps^2/(1+r^2)≤ To x r:=by
 unfold To cT
 have h1:2000*eps^2/(3*(1+r^2))≤ 2000*eps^2*t1 r:=by
  calc 2000*eps^2/(3*(1+r^2))=2000*eps^2*(1/(3*(1+r^2))):=by ring
     _≤ 2000*eps^2*t1 r:=by gcongr;exact t1Lo2 hr
 have h2:=(abs_le.mp (vLe hx (r:=r))).1;have h3:at_/(1+r^2)=400*eps^2/(1+r^2):=rfl;have hden:(0:R) < 1+r^2:=by positivity
 have hdiff:200*eps^2/(1+r^2)≤ 2000*eps^2/(3*(1+r^2)) - 400*eps^2/(1+r^2):=by
   have:2000*eps^2/(3*(1+r^2)) - 400*eps^2/(1+r^2) =
       (800/3)*eps^2/(1+r^2):=by field_simp [nG hden];ring
   rw [this]
   gcongr
   norm_num
 linarith
lemma TPo {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):0 < To x r :=
 lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (pow_pos eP 2)) (by positivity)) (TGe hx hr)
lemma UwP:0 < Uw:=mul_pos (by norm_num) eP
lemma TwP:0 < Tw:=mul_pos (by norm_num) (pow_pos eP 2)
lemma RuwP:0 < Ruw:=by
 unfold Ruw
 have:=aqP;have:=UwP;have:=TwP
 positivity
lemma UpwP:0 < Upw:=by
 unfold Upw
 have:=eP;have:=auP;have:=RuwP
 positivity
lemma RuLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Ru x r| ≤ Ruw/(1+r):=by
 unfold Ru Ruw
 have hP:=PLe2 hx hr;have hP0:=lL (PPo x r);have hPm1:=Pm1Le hx hr;have hU:=ULe hx hr;have hT:=TLe hx hr;have hαq:=lL aqP;have hUw:=lL UwP;have hTw:=lL TwP;have hr1:0 < 1+r:=by linarith
 have h1:|r/2*(Po x r - 1)*Uo x r| ≤ aq*Uw/(1+r):=by
   rw [abs_mul,abs_mul,aN (by linarith:0≤ r/2)]
   calc r/2 * |Po x r - 1| * |Uo x r|
       ≤ r/2*(2*aq/(1+r))*(Uw/(1+r)):=by gcongr
     _=(r/(1+r))*(aq*Uw/(1+r)):=by ring
     _≤ 1*(aq*Uw/(1+r)):=by
         gcongr
         rw [div_le_one hr1];linarith
     _=aq*Uw/(1+r):=one_mul _
 have h2:|Po x r*Uo x r^2| ≤ 2*Uw^2/(1+r):=by
   rw [abs_mul,aN hP0,abs_pow]
   calc Po x r * |Uo x r| ^ 2
       ≤ 2*(Uw/(1+r))^2:=by gcongr
     _=(1/(1+r))*(2*Uw^2/(1+r)):=by field_simp [nG hr1]
     _≤ 1*(2*Uw^2/(1+r)):=by
         gcongr
         rw [div_le_one hr1];linarith
     _=2*Uw^2/(1+r):=one_mul _
 have h3:|Po x r*To x r| ≤ 4*Tw/(1+r):=by
   rw [abs_mul,aN hP0]
   have hfrac:(1+r)/(1+r^2)≤ 2:=by rw [div_le_iff₀ (by positivity)];nlinarith [sq_nonneg (r - 1)]
   calc _≤ 2*(Tw/(1+r^2)):=by gcongr
     _=((1+r)/(1+r^2))*(2*Tw/(1+r)):=by field_simp [nG hr1]
     _≤ 2*(2*Tw/(1+r)):=by gcongr
     _=4*Tw/(1+r):=by ring
 calc |r/2*(Po x r - 1)*Uo x r+Po x r*Uo x r^2+Po x r*To x r|
     ≤ |r/2*(Po x r - 1)*Uo x r+Po x r*Uo x r^2| + |Po x r*To x r|:=aA _ _
   _≤ |r/2*(Po x r - 1)*Uo x r| + |Po x r*Uo x r^2| + |Po x r*To x r|:=by gcongr;exact aA _ _
   _≤ aq*Uw/(1+r)+2*Uw^2/(1+r)+4*Tw/(1+r):=by linarith
   _=(aq*Uw+2*Uw^2+4*Tw)/(1+r):=by ring
lemma UpLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Up x r| ≤ Upw/(1+r):=by
 rw [UpD]
 unfold Upw
 have hε0:=lL eP;have hαu:=lL auP;have hr1:0 < 1+r:=by linarith
 have hfrac:(1+r)/(1+r^2)≤ 2:=by rw [div_le_iff₀ (by positivity)];nlinarith [sq_nonneg (r - 1)]
 have h1:|-(eps*t1 r)| ≤ 4*eps/(1+r):=by
   rw [abs_neg,aP (mul_pos eP (t1P hr))]
   calc eps*t1 r≤ eps*(2/(1+r^2)):=by gcongr;exact t1Up2 hr
     _=((1+r)/(1+r^2))*(2*eps/(1+r)):=by field_simp [nG hr1]
     _≤ 2*(2*eps/(1+r)):=by gcongr
     _=4*eps/(1+r):=by ring
 have h2:|r/2*uo x r| ≤ au/(1+r):=by
   rw [abs_mul,aN (by linarith:0≤ r/2)]
   calc _≤ r/2*(au/(1+r^2)):=by gcongr;exact uLe hx
     _=(r*(1+r)/(2*(1+r^2)))*(au/(1+r)):=by field_simp [nG hr1]
     _≤ 1*(au/(1+r)):=by
         gcongr
         rw [div_le_one (by positivity)];nlinarith [sq_nonneg (r - 1)]
     _=au/(1+r):=one_mul _
 have h3:=RuLe hx hr
 calc |-(eps*t1 r)+r/2*uo x r+Ru x r|
     ≤ |-(eps*t1 r)+r/2*uo x r| + |Ru x r|:=aA _ _
   _≤ |-(eps*t1 r)| + |r/2*uo x r| + |Ru x r|:=by gcongr;exact aA _ _
   _≤ 4*eps/(1+r)+au/(1+r)+Ruw/(1+r):=by linarith
   _=(4*eps+au+Ruw)/(1+r):=by ring
lemma MLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Mo x r| ≤ Mw/(1+r^2):=by
 rw [MD]
 unfold Mw
 have hP:=PLe2 hx hr;have hP0:=lL (PPo x r);have hU:=ULe hx hr;have hPm1:=Pm1Le hx hr;have hT:=TLe hx hr;have hαq:=lL aqP;have hUw:=lL UwP;have hTw:=lL TwP;have hr1:0 < 1+r:=by linarith
 have h1:|Po x r*Uo x r^2/2| ≤ Uw^2/(1+r^2):=by
   rw [abs_div,abs_mul,aN hP0,abs_pow,aP (by norm_num:(0:R) < 2)]
   calc Po x r * |Uo x r| ^ 2/2
       ≤ 2*(Uw/(1+r))^2/2:=by gcongr
     _=Uw^2/(1+r)^2:=by field_simp [nG hr1]
     _≤ Uw^2/(1+r^2):=by gcongr;nlinarith
 have h2:|(Po x r - 1)*To x r| ≤ 2*aq*Tw/(1+r^2):=by
   rw [abs_mul]
   calc |Po x r - 1| * |To x r|
       ≤ (2*aq/(1+r))*(Tw/(1+r^2)):=by gcongr
     _=(1/(1+r))*(2*aq*Tw/(1+r^2)):=by ring
     _≤ 1*(2*aq*Tw/(1+r^2)):=by
         gcongr
         rw [div_le_one hr1];linarith
     _=2*aq*Tw/(1+r^2):=one_mul _
 calc |Po x r*Uo x r^2/2+(Po x r - 1)*To x r|
     ≤ |Po x r*Uo x r^2/2| + |(Po x r - 1)*To x r|:=aA _ _
   _≤ Uw^2/(1+r^2)+2*aq*Tw/(1+r^2):=aL h1 h2
   _=(Uw^2+2*aq*Tw)/(1+r^2):=by ring
lemma NLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|No x r| ≤ Nw/(1+r)^2:=by
 unfold No Eo Nw
 have hP:=PLe2 hx hr;have hP0:=lL (PPo x r);have hU:=ULe hx hr;have hT:=TLe hx hr;have hUp:=UpLe hx hr;have hUw:=lL UwP;have hTw:=lL TwP;have hUpw:=lL UpwP;have hr1:0 < 1+r:=by linarith
 have hsq:1+r≤ 2*(1+r^2):=by nlinarith [sq_nonneg (r - 1)]
 have h1:|Po x r*(Uo x r^2/2+To x r+To x r)| ≤ (Uw^2+8*Tw)/(1+r):=by
   rw [abs_mul,aN hP0]
   have ha:|Uo x r^2/2| ≤ Uw^2/(2*(1+r)):=by
     rw [abs_div,abs_pow,aP (by norm_num:(0:R) < 2)]
     calc |Uo x r| ^ 2/2≤ (Uw/(1+r))^2/2:=by gcongr
       _=(1/(1+r))*(Uw^2/(2*(1+r))):=by field_simp [nG hr1]
       _≤ 1*(Uw^2/(2*(1+r))):=by
           gcongr
           rw [div_le_one hr1];linarith
       _=Uw^2/(2*(1+r)):=one_mul _
   have hb:|To x r| ≤ 2*Tw/(1+r):=by
    calc |To x r| ≤ Tw/(1+r^2):=hT
       _≤ 2*Tw/(1+r):=by
           rw [div_le_div_iff₀ (by positivity) hr1]
           nlinarith
   have hc:|Uo x r^2/2+To x r+To x r| ≤ Uw^2/(2*(1+r))+4*Tw/(1+r):=by
    calc |Uo x r^2/2+To x r+To x r|
         ≤ |Uo x r^2/2+To x r| + |To x r|:=aA _ _
       _≤ |Uo x r^2/2| + |To x r| + |To x r|:=by gcongr;exact aA _ _
       _≤ Uw^2/(2*(1+r))+2*Tw/(1+r)+2*Tw/(1+r):=by linarith
       _=Uw^2/(2*(1+r))+4*Tw/(1+r):=by ring
   calc Po x r * |Uo x r^2/2+To x r+To x r|
       ≤ 2*(Uw^2/(2*(1+r))+4*Tw/(1+r)):=by gcongr
     _=(Uw^2+8*Tw)/(1+r):=by field_simp [nG hr1];ring
 have hfac:Uo x r*Po x r*(Uo x r^2/2+To x r+To x r) - Uo x r*Up x r =
     Uo x r*(Po x r*(Uo x r^2/2+To x r+To x r) - Up x r):=by ring
 rw [hfac,abs_mul]
 have hdiff:|Po x r*(Uo x r^2/2+To x r+To x r) - Up x r| ≤
     (Uw^2+8*Tw+Upw)/(1+r):=by
      calc |Po x r*(Uo x r^2/2+To x r+To x r) - Up x r|
       ≤ |Po x r*(Uo x r^2/2+To x r+To x r)| + |Up x r|:=abs_sub _ _
     _≤ (Uw^2+8*Tw)/(1+r)+Upw/(1+r):=aL h1 hUp
     _=(Uw^2+8*Tw+Upw)/(1+r):=by ring
 calc |Uo x r| * |Po x r*(Uo x r^2/2+To x r+To x r) - Up x r|
     ≤ (Uw/(1+r))*((Uw^2+8*Tw+Upw)/(1+r)):=by gcongr
   _=Uw*(Uw^2+8*Tw+Upw)/(1+r)^2:=by field_simp [nG hr1]
lemma cqOf (x:St):ContinuousOn (qo x) (Ici 0) :=
 ((cC.mul (cqn x).continuousOn).div
   (cC.add cId) (fun s hs=>by linarith [mem_Ici.mp hs]))
lemma cPOf (x:St):ContinuousOn (Po x) (Ici 0) :=
 continuous_exp.comp_continuousOn (cqOf x)
lemma cuOf (x:St):ContinuousOn (uo x) (Ici 0) :=
 ((cC.mul (cun x).continuousOn).div
   (cC.add (continuous_pow 2).continuousOn) (fun s _=>by positivity))
lemma cUOf (x:St):ContinuousOn (Uo x) (Ici 0) :=
 (cC.mul cg).add (cuOf x)
lemma cvOf (x:St):ContinuousOn (vo x) (Ici 0) :=
 ((cC.mul (ctn x).continuousOn).div
   (cC.add (continuous_pow 2).continuousOn) (fun s _=>by positivity))
lemma cTOf (x:St):ContinuousOn (To x) (Ici 0) :=
 (cC.mul ct1).add (cvOf x)
lemma cRuOf (x:St):ContinuousOn (Ru x) (Ici 0) :=
 ((((cId.div_const 2).mul ((cPOf x).sub cC)).mul
   (cUOf x)).add ((cPOf x).mul ((cUOf x).pow 2))).add
   ((cPOf x).mul (cTOf x))
lemma cUpOf (x:St):ContinuousOn (Up x) (Ici 0) :=
 (((((cId.div_const 2).mul (cPOf x)).mul (cUOf x)).add
   ((cPOf x).mul ((cUOf x).pow 2))).add
   ((cPOf x).mul (cTOf x))).sub cC
lemma cEOf (x:St):ContinuousOn (Eo x) (Ici 0) :=
 (((cUOf x).pow 2).div_const 2).add (cTOf x)
lemma cMOf (x:St):ContinuousOn (Mo x) (Ici 0) :=
 ((cPOf x).mul (cEOf x)).sub (cTOf x)
lemma cNOf (x:St):ContinuousOn (No x) (Ici 0) :=
 (((cUOf x).mul (cPOf x)).mul
   ((cEOf x).add (cTOf x))).sub
   ((cUOf x).mul (cUpOf x))
lemma iInv2 (r:R) (hr:0≤ r):IntegrableOn (fun s:R=>1/(1+s)^2) (Ioi r):=by
 refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 r (f:=fun s:R=>1/(1+s)^2)
   (l:=atTop) (b:=id) ?_ tendsto_id ?_
 · intro b
   by_cases hrb:r≤ b
   · refine ((cC.div ((cC.add cId).pow 2)
       (fun s hs=>pow_ne_zero 2 (by dsimp only [Pi.add_apply,id_eq];linarith [hs.1]))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
   · push Not at hrb
     simp [Ioc_eq_empty (not_lt.mpr (lL hrb))]
 · filter_upwards [evGe r] with b hb
   have hderiv:∀ s∈uIcc r b,
       HasDerivAt (fun x:R=>-(1/(1+x))) (1/(1+s)^2) s:=by
     intro s hs
     rw [uIcc_of_le hb] at hs
     have hpos:1+s≠ 0:=by linarith [hs.1]
     have hd:HasDerivAt (fun x:R=>1+x) 1 s:=by simpa using (hasDerivAt_id s).const_add 1
     refine (((hasDerivAt_const s (1:R)).fun_div hd hpos).neg).congr_deriv ?_
     field_simp [hpos];ring
   have hcont:ContinuousOn (fun s:R=>1/(1+s)^2) (Icc r b) :=
     cC.div ((cC.add cId).pow 2)
       (fun s hs=>pow_ne_zero 2 (by linarith [hs.1]))
   have hnorm:∫ s in r..b, ‖1/(1+s)^2‖ = ∫ s in r..b,1/(1+s)^2:=by
     refine intervalIntegral.integral_congr (fun s hs=>?_)
     rw [norm_eq_abs,aN (by positivity)]
   rw [id_eq,hnorm,intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hb)]
   have h1:0≤ 1/(1+b):=div_nonneg zero_le_one (by linarith);have h2:1/(1+r)≤ 1:=by rw [div_le_one (by linarith)];linarith
   linarith
lemma vInv2 {r:R} (hr:0≤ r):∫ s in Ioi r,1/(1+s)^2=1/(1+r):=by
 have hF:=iNeg
   (F:=fun s=>-(1/(1+s))) (F':=fun s=>1/(1+s)^2) (r:=r)
   (fun s hs=>by
     have hpos:1+s≠ 0:=by linarith
     have hd:HasDerivAt (fun x:R=>1+x) 1 s:=by simpa using (hasDerivAt_id s).const_add 1
     refine (((hasDerivAt_const s (1:R)).fun_div hd hpos).neg).congr_deriv ?_
     field_simp [hpos];ring)
   (cC.div ((cC.add cId).pow 2)
     (fun s hs=>pow_ne_zero 2 (by dsimp only [Pi.add_apply,id_eq];linarith [mem_Ici.mp hs])))
   (iInv2 r hr)
   (by
     have h0:Tendsto (fun s:R=>1/(1+s)) atTop (𝓝 0) :=
       tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
     simpa using h0.neg)
 simpa using hF
lemma lEps:log (1+2/eps)≤ 170:=by
 have hle:1+2/eps≤ (2:R)^(170:ℕ):=by unfold eps del;norm_num
 have hpos:0 < 1+2/eps:=by have:=eP;positivity
 have hlog2:log 2≤ 1:=by
   rw [Real.log_le_iff_le_exp (by norm_num)]
   linarith [add_one_le_exp (1:R)]
 calc log (1+2/eps)≤ log ((2:R)^(170:ℕ)):=Real.log_le_log hpos hle
   _=170*log 2:=by rw [Real.log_pow];norm_num
   _≤ 170*1:=by gcongr
   _=170:=mul_one _
lemma kQ1 {r:R} (hr:0≤ r):IntegrableOn (fun s:R=>K1 s) (Ioi r) ∧ (1+r) * ∫ s in Ioi r,K1 s≤ 700:=by
 set k:R→R:=fun s=>K1 s
 have hdp:∀ s≥ 0,0 < (1+s)*(s/2+eps/(2*(1+s))):=fun s hs=>by
   have:=eP;positivity
 have hkc:ContinuousOn k (Ici 0):=by
   refine cC.div ?_ (fun s hs=>nG (hdp s hs))
   refine (cC.add cId).mul ?_
   refine (cId.div_const 2).add ?_
   exact cC.div (cC.mul (cC.add cId))
     (fun s hs=>by linarith [mem_Ici.mp hs])
 have hkt:∀ s≥ 1,k s≤ 4*(1/(1+s)^2):=by
   intro s hs
   dsimp only [k]
   have hε0:=lL eP;have h1:(1+s)^2/4≤ (1+s)*(s/2+eps/(2*(1+s))):=by
     have h2:(1+s)/4≤ s/2:=by linarith
     have h3:0≤ eps/(2*(1+s)):=by positivity
     nlinarith
   rw [mul_one_div,div_le_div_iff₀ (hdp s (by linarith)) (by positivity)]
   linarith
 have hk1:IntegrableOn k (Ioi 1):=by
   refine Integrable.mono' ((iInv2 1 (by norm_num)).const_mul 4)
     ((hkc.mono (fun s hs=>by have:1 < s:=hs;change 0≤ s;linarith)).aestronglyMeasurable mIoi) ?_
   filter_upwards [aeM mIoi] with s hs
   have hs1:1≤ s:=lL hs
   rw [norm_eq_abs,aP (div_pos one_pos (hdp s (by linarith)))]
   exact hkt s hs1
 have hk0:IntegrableOn k (Ioi 0):=by
   have hsp:Ioi (0:R)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
   rw [hsp]
   refine IntegrableOn.union ?_ hk1
   rw [← integrableOn_Icc_iff_integrableOn_Ioc]
   exact (hkc.mono (fun s hs=>hs.1)).integrableOn_Icc
 refine ⟨hk0.mono_set (Ioi_subset_Ioi hr), ?_⟩
 by_cases hr1:1≤ r
 · have hmono:∫ s in Ioi r,k s≤ ∫ s in Ioi r,4*(1/(1+s)^2) :=
     sM (hk0.mono_set (Ioi_subset_Ioi hr))
       ((iInv2 r hr).const_mul 4) mIoi
       (fun s hs=>hkt s (lT hr1 (lL hs)))
   rw [integral_const_mul,vInv2 hr] at hmono
   have hrpos:0 < 1+r:=by linarith
   calc (1+r) * ∫ s in Ioi r,k s≤ (1+r)*(4*(1/(1+r))):=by gcongr
     _=4:=by field_simp [nG hrpos]
     _≤ 700:=by norm_num
 · push Not at hr1
   have hle0:∫ s in Ioi r,k s≤ ∫ s in Ioi 0,k s:=by
     have hsp:Ioi (0:R)=Ioc 0 r ∪ Ioi r:=(Ioc_union_Ioi_eq_Ioi hr).symm
     rw [hsp,setIntegral_union Ioc_disjoint_Ioi_same mIoi
       (hk0.mono_set IocI) (hk0.mono_set (Ioi_subset_Ioi hr))]
     have hnn:0≤ ∫ s in Ioc 0 r,k s :=
       setIntegral_nonneg mIoc (fun s hs=>lL (div_pos one_pos (hdp s (lL hs.1))))
     linarith
   have hsp0:∫ s in Ioi (0:R),k s=(∫ s in Ioc 0 1,k s) + ∫ s in Ioi 1,k s:=by
     have hsp:Ioi (0:R)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
     rw [hsp,setIntegral_union Ioc_disjoint_Ioi_same mIoi
       (hk0.mono_set IocI) hk1]
   have htail1:∫ s in Ioi 1,k s≤ 2:=by
     have hmono:∫ s in Ioi 1,k s≤ ∫ s in Ioi 1,4*(1/(1+s)^2) :=
       sM hk1 ((iInv2 1 (by norm_num)).const_mul 4)
         mIoi (fun s hs=>hkt s (lL hs))
     rw [integral_const_mul,vInv2 (by norm_num)] at hmono
     linarith
   have hhead:∫ s in Ioc (0:R) 1,k s≤ 340:=by
     have hli:∫ s in (0:R)..1,1/(s/2+eps/4)=2*log (1+2/eps):=by
       have hpl:∀ s∈uIcc (0:R) 1,0 < s/2+eps/4:=fun s hs=>by
         rw [uIcc_of_le (by norm_num)] at hs;have:=eP;linarith [hs.1]
       have hderiv:∀ s∈uIcc (0:R) 1,
           HasDerivAt (fun x:R=>2*log (x/2+eps/4)) (1/(s/2+eps/4)) s:=by
         intro s hs
         have hlin:HasDerivAt (fun x:R=>x/2+eps/4) (1/2) s:=by simpa using ((hasDerivAt_id s).div_const 2).add_const (eps/4)
         refine ((hlin.log (nG (hpl s hs))).const_mul 2).congr_deriv ?_
         field_simp [nG (hpl s hs)]
       have hcont:ContinuousOn (fun s:R=>1/(s/2+eps/4)) (Icc 0 1) :=
         cC.div ((cId.div_const 2).add cC)
           (fun s hs=>nG (hpl s (by rwa [uIcc_of_le (by norm_num)])))
       rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by norm_num))]
       rw [← mul_sub, ← Real.log_div (by have:=eP;positivity) (by have:=eP;positivity)]
       congr 2
       have hεne:eps≠ 0:=nG eP
       field_simp [hεne];ring
     have hm0:∫ s in Ioc (0:R) 1,k s≤ ∫ s in Ioc (0:R) 1,1/(s/2+eps/4):=by
       refine sM (hk0.mono_set IocI) ?_ mIoc ?_
       · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
         refine (cC.div ((cId.div_const 2).add cC)
           (fun s hs=>by dsimp only [Pi.add_apply,id_eq];have:=eP;linarith [hs.1])).integrableOn_Icc
       · intro s hs
         dsimp only [k]
         have hε0:=lL eP;have hs0:0≤ s:=lL hs.1;have hs1:s≤ 1:=hs.2;have hlow:s/2+eps/4≤ (1+s)*(s/2+eps/(2*(1+s))):=by
           have h1:eps/4≤ eps/(2*(1+s)):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];nlinarith
           nlinarith
         exact one_div_le_one_div_of_le (by have:=eP;linarith) hlow
     rw [iiLe (by norm_num:(0:R)≤ 1)] at hli
     linarith [lEps]
   have htot:∫ s in Ioi r,k s≤ 342:=by linarith
   have hnn:0≤ ∫ s in Ioi r,k s :=
     setIntegral_nonneg mIoi (fun s hs=>lL (div_pos one_pos (hdp s (lT hr (lL hs)))))
   nlinarith
lemma kQ2 {r:R} (hr:0≤ r):IntegrableOn (fun s:R=>K2 s) (Ioi r) ∧ (1+r) * ∫ s in Ioi r,K2 s≤ 18/eps:=by
 set k:R→R:=fun s=>K2 s
 have hdp:∀ s≥ 0,0 < (1+s)*(1+s^2)*(s/2+eps/(2*(1+s)))^2:=fun s hs=>by
   have:=eP;positivity
 have hkc:ContinuousOn k (Ici 0):=by
   refine cC.div ?_ (fun s hs=>nG (hdp s hs))
   refine ((cC.add cId).mul
     (cC.add (continuous_pow 2).continuousOn)).mul ?_
   refine ((cId.div_const 2).add ?_).pow 2
   exact cC.div (cC.mul (cC.add cId))
     (fun s hs=>by linarith [mem_Ici.mp hs])
 have hkt:∀ s≥ 1,k s≤ 16*(1/(1+s)^2):=by
   intro s hs
   dsimp only [k]
   have hε0:=lL eP;have h1:(1+s)^2/16≤ (1+s)*(1+s^2)*(s/2+eps/(2*(1+s)))^2:=by
     have h2:(1+s)/4≤ s/2+eps/(2*(1+s)):=by
       have:0≤ eps/(2*(1+s)):=by positivity
       linarith
     have hsq:(1+s)^2/16≤ (s/2+eps/(2*(1+s)))^2:=by nlinarith
     have h3:(1:R)≤ (1+s)*(1+s^2):=by nlinarith
     nlinarith
   rw [mul_one_div,div_le_div_iff₀ (hdp s (by linarith)) (by positivity)]
   linarith
 have hk1:IntegrableOn k (Ioi 1):=by
   refine Integrable.mono' ((iInv2 1 (by norm_num)).const_mul 16)
     ((hkc.mono (fun s hs=>by have:1 < s:=hs;change 0≤ s;linarith)).aestronglyMeasurable mIoi) ?_
   filter_upwards [aeM mIoi] with s hs
   rw [norm_eq_abs,aP (div_pos one_pos (hdp s (by linarith [mem_Ioi.mp hs])))]
   exact hkt s (lL hs)
 have hk0:IntegrableOn k (Ioi 0):=by
   have hsp:Ioi (0:R)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
   rw [hsp]
   refine IntegrableOn.union ?_ hk1
   rw [← integrableOn_Icc_iff_integrableOn_Ioc]
   exact (hkc.mono (fun s hs=>hs.1)).integrableOn_Icc
 refine ⟨hk0.mono_set (Ioi_subset_Ioi hr), ?_⟩
 have h16_le:(16:R)≤ 18/eps:=by unfold eps del;norm_num
 by_cases hr1:1≤ r
 · have hmono:∫ s in Ioi r,k s≤ ∫ s in Ioi r,16*(1/(1+s)^2) :=
     sM (hk0.mono_set (Ioi_subset_Ioi hr))
       ((iInv2 r hr).const_mul 16) mIoi
       (fun s hs=>hkt s (lT hr1 (lL hs)))
   rw [integral_const_mul,vInv2 hr] at hmono
   have hrpos:0 < 1+r:=by linarith
   calc (1+r) * ∫ s in Ioi r,k s≤ (1+r)*(16*(1/(1+r))):=by gcongr
     _=16:=by field_simp [nG hrpos]
     _≤ 18/eps:=h16_le
 · push Not at hr1
   have hle0:∫ s in Ioi r,k s≤ ∫ s in Ioi 0,k s:=by
     have hsp:Ioi (0:R)=Ioc 0 r ∪ Ioi r:=(Ioc_union_Ioi_eq_Ioi hr).symm
     rw [hsp,setIntegral_union Ioc_disjoint_Ioi_same mIoi
       (hk0.mono_set IocI) (hk0.mono_set (Ioi_subset_Ioi hr))]
     have hnn:0≤ ∫ s in Ioc 0 r,k s :=
       setIntegral_nonneg mIoc (fun s hs=>lL (div_pos one_pos (hdp s (lL hs.1))))
     linarith
   have hsp0:∫ s in Ioi (0:R),k s=(∫ s in Ioc 0 1,k s) + ∫ s in Ioi 1,k s:=by
     have hsp:Ioi (0:R)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
     rw [hsp,setIntegral_union Ioc_disjoint_Ioi_same mIoi
       (hk0.mono_set IocI) hk1]
   have htail1:∫ s in Ioi 1,k s≤ 8:=by
     have hmono:∫ s in Ioi 1,k s≤ ∫ s in Ioi 1,16*(1/(1+s)^2) :=
       sM hk1 ((iInv2 1 (by norm_num)).const_mul 16)
         mIoi (fun s hs=>hkt s (lL hs))
     rw [integral_const_mul,vInv2 (by norm_num)] at hmono
     linarith
   have hhead:∫ s in Ioc (0:R) 1,k s≤ 8/eps:=by
     have hsi:∫ s in (0:R)..1,1/(s/2+eps/4)^2≤ 8/eps:=by
       have hpl:∀ s∈uIcc (0:R) 1,0 < s/2+eps/4:=fun s hs=>by
         rw [uIcc_of_le (by norm_num)] at hs;have:=eP;linarith [hs.1]
       have hderiv:∀ s∈uIcc (0:R) 1,
           HasDerivAt (fun x:R=>-(2/(x/2+eps/4))) (1/(s/2+eps/4)^2) s:=by
         intro s hs
         have hlin:HasDerivAt (fun x:R=>x/2+eps/4) (1/2) s:=by simpa using ((hasDerivAt_id s).div_const 2).add_const (eps/4)
         refine (((hasDerivAt_const s (2:R)).fun_div hlin (nG (hpl s hs))).neg).congr_deriv ?_
         field_simp [nG (hpl s hs)];ring
       have hcont:ContinuousOn (fun s:R=>1/(s/2+eps/4)^2) (Icc 0 1) :=
         cC.div (((cId.div_const 2).add cC).pow 2)
           (fun s hs=>pow_ne_zero 2 (nG (hpl s (by rwa [uIcc_of_le (by norm_num)]))))
       rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by norm_num))]
       have hpos1:0 < (1:R)/2+eps/4:=by have:=eP;linarith
       have hval:-(2/(0/2+eps/4)) = -(8/eps):=by field_simp [nG eP];ring
       rw [hval]
       have hneg:-(2/(1/2+eps/4))≤ 0:=neg_nonpos.mpr (by positivity)
       linarith
     have hm0:∫ s in Ioc (0:R) 1,k s≤ ∫ s in Ioc (0:R) 1,1/(s/2+eps/4)^2:=by
       refine sM (hk0.mono_set IocI) ?_ mIoc ?_
       · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
         refine (cC.div (((cId.div_const 2).add cC).pow 2)
           (fun s hs=>pow_ne_zero 2 (by dsimp only [Pi.add_apply,id_eq];have:=eP;linarith [hs.1]))).integrableOn_Icc
       · intro s hs
         dsimp only [k]
         have hε0:=lL eP;have hs0:0≤ s:=lL hs.1;have hs1:s≤ 1:=hs.2;have h1:s/2+eps/4≤ s/2+eps/(2*(1+s)):=by
           have:eps/4≤ eps/(2*(1+s)):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];nlinarith
           linarith
         have hsq:(s/2+eps/4)^2≤ (s/2+eps/(2*(1+s)))^2:=by nlinarith
         have hmul:(1:R)≤ (1+s)*(1+s^2):=by nlinarith
         exact one_div_le_one_div_of_le (by have:=eP;positivity) (by nlinarith)
     rw [iiLe (by norm_num:(0:R)≤ 1)] at hsi
     exact lT hm0 hsi
   have h8:(8:R)≤ 1/eps:=by unfold eps del;norm_num
   have htot:∫ s in Ioi r,k s≤ 9/eps:=by
     have:8/eps+8≤ 9/eps:=by
       have h9:9/eps=8/eps+1/eps:=by ring
       linarith
     linarith
   have hnn:0≤ ∫ s in Ioi r,k s :=
     setIntegral_nonneg mIoi (fun s hs=>lL (div_pos one_pos (hdp s (lT hr (lL hs)))))
   calc (1+r) * ∫ s in Ioi r,k s≤ 2*(9/eps):=by nlinarith
     _=18/eps:=by ring
lemma eTail1 {f:R→R} {C r:R} (hr:0≤ r) (hC:0≤ C) (hfc:ContinuousOn f (Ici 0)) (hfb:∀ s≥ 0, |f s| ≤ C/(1+s)):IntegrableOn (fun s=>em s*f s) (Ioi 0) ∧ (1+r^2) * |ep r * ∫ s in Ioi r,em s*f s| ≤ 2*C:=by
 have hint:IntegrableOn (fun s=>em s*f s) (Ioi 0):=by
   refine Integrable.mono' ((iExpI 0).const_mul C) ?_ ?_
   · exact (cEm.continuousOn.mul
       (hfc.mono IoiC)).aestronglyMeasurable mIoi
   · filter_upwards [aeM mIoi] with s hs
     have hs0:0≤ s:=lL hs
     rw [norm_eq_abs,abs_mul,aP (ePs _)]
     have h1:|f s| ≤ C:=lT (hfb s hs0) (div_le_self hC (by linarith))
     calc em s * |f s| ≤ em s*C:=by gcongr
       _=C*em s:=mul_comm _ _
 refine ⟨hint, ?_⟩
 have hbd:|∫ s in Ioi r,em s*f s| ≤
     (C/(1+r)) * ∫ s in Ioi r,em s:=by
      calc |∫ s in Ioi r,em s*f s|
       ≤ ∫ s in Ioi r, |em s*f s|:=aI
     _≤ ∫ s in Ioi r,(C/(1+r))*em s:=by
         refine sM (hint.mono_set (Ioi_subset_Ioi hr)).abs
           ((iExpI r).const_mul (C/(1+r))) mIoi ?_
         intro s hs
         have hsr:r < s:=hs
         rw [abs_mul,aP (ePs _)]
         have hfs:|f s| ≤ C/(1+r) :=
           lT (hfb s (lT hr (lL hsr))) (div_le_div_of_nonneg_left hC (by linarith) (by linarith))
         calc em s * |f s| ≤ em s*(C/(1+r)):=by gcongr
           _=(C/(1+r))*em s:=mul_comm _ _
     _=(C/(1+r)) * ∫ s in Ioi r,em s:=integral_const_mul _ _
 rw [abs_mul,aP (ePs _)]
 calc (1+r^2)*(ep r * |∫ s in Ioi r,em s*f s|)
     ≤ (1+r^2)*(ep r*((C/(1+r)) * ∫ s in Ioi r,em s)):=by gcongr
   _=C*((1+r^2)/(1+r)*g r):=by unfold g;ring
   _≤ C*2:=by gcongr;exact gW2 hr
   _=2*C:=mul_comm _ _
lemma eTail2 {f:R→R} {C r:R} (hr:0≤ r) (hC:0≤ C) (hfc:ContinuousOn f (Ici 0)) (hfb:∀ s≥ 0, |f s| ≤ C/(1+s^2)):IntegrableOn (fun s=>em s*f s) (Ioi 0) ∧ (1+r^2) * |r/2*ep r * ∫ s in Ioi r,em s*f s| ≤ C:=by
 have hint:IntegrableOn (fun s=>em s*f s) (Ioi 0):=by
   refine Integrable.mono' ((iExpI 0).const_mul C) ?_ ?_
   · exact (cEm.continuousOn.mul
       (hfc.mono IoiC)).aestronglyMeasurable mIoi
   · filter_upwards [aeM mIoi] with s hs
     have hs0:0≤ s:=lL hs
     rw [norm_eq_abs,abs_mul,aP (ePs _)]
     have h1:|f s| ≤ C:=lT (hfb s hs0) (div_le_self hC (by nlinarith))
     calc em s * |f s| ≤ em s*C:=by gcongr
       _=C*em s:=mul_comm _ _
 refine ⟨hint, ?_⟩
 have hbd:|∫ s in Ioi r,em s*f s| ≤
     (C/(1+r^2)) * ∫ s in Ioi r,em s:=by
      calc |∫ s in Ioi r,em s*f s|
       ≤ ∫ s in Ioi r, |em s*f s|:=aI
     _≤ ∫ s in Ioi r,(C/(1+r^2))*em s:=by
         refine sM (hint.mono_set (Ioi_subset_Ioi hr)).abs
           ((iExpI r).const_mul (C/(1+r^2))) mIoi ?_
         intro s hs
         have hsr:r < s:=hs
         rw [abs_mul,aP (ePs _)]
         have hfs:|f s| ≤ C/(1+r^2) :=
           lT (hfb s (lT hr (lL hsr)))
             (div_le_div_of_nonneg_left hC (by positivity) (by nlinarith))
         calc em s * |f s| ≤ em s*(C/(1+r^2)):=by gcongr
           _=(C/(1+r^2))*em s:=mul_comm _ _
     _=(C/(1+r^2)) * ∫ s in Ioi r,em s:=integral_const_mul _ _
 rw [abs_mul,abs_mul,aN (by linarith:0≤ r/2),aP (ePs _)]
 calc (1+r^2)*(r/2*ep r * |∫ s in Ioi r,em s*f s|)
     ≤ (1+r^2)*(r/2*ep r*((C/(1+r^2)) * ∫ s in Ioi r,em s)):=by gcongr
   _=C*(r*g r/2):=by unfold g;field_simp [show 1+r^2≠ 0 by positivity]
   _≤ C*(2/2):=by gcongr;exact mg2 hr
   _=C:=by ring
lemma iQInt {x:St} (hx:x∈Bl):IntegrableOn (fun s=>Up x s/(s/2+Uo x s)) (Ioi 0):=by
 have hk:=(kQ1 (r:=0) le_rfl).1
 refine Integrable.mono' (hk.const_mul Upw) ?_ ?_
 · exact (((cUpOf x).div ((cId.div_const 2).add (cUOf x))
     (fun s hs=>nG (hUPos hx hs))).mono IoiC).aestronglyMeasurable mIoi
 · filter_upwards [aeM mIoi] with s hs
   have hs0:0≤ s:=lL hs
   rw [norm_eq_abs,abs_div,aP (hUPos hx hs0)]
   have hUp:=UpLe hx hs0;have hden:=hUGe hx hs0;have hdp:0 < s/2+eps/(2*(1+s)):=by have:=eP;positivity
   calc |Up x s| / (s/2+Uo x s)
       ≤ (Upw/(1+s))/(s/2+eps/(2*(1+s))) :=
         div_le_div₀ (div_nonneg (lL UpwP) (by linarith)) hUp hdp hden
     _=Upw*(K1 s):=by field_simp [show 1+s≠ 0 by linarith,nG hdp]
lemma iNOf {x:St} (hx:x∈Bl):IntegrableOn (No x) (Ioi 0):=by
 have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
 refine Integrable.mono' ((iInv2 0 le_rfl).const_mul Nw)
   (((cNOf x).mono IoiC).aestronglyMeasurable mIoi) ?_
 filter_upwards [aeM mIoi] with s hs
 rw [norm_eq_abs]
 simpa [div_eq_mul_inv] using NLe hx (lL hs)
lemma NIntLe {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|∫ s in (0:R)..r,No x s| ≤ Nw:=by
 have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
 rw [iiLe hr]
 calc _≤ ∫ s in Ioc 0 r,|No x s|:=aI
   _≤ ∫ s in Ioc 0 r,Nw*(1/(1+s)^2):=sM ((iNOf hx).mono_set IocI).abs (((iInv2 0 le_rfl).mono_set IocI).const_mul Nw) mIoc (fun s hs=>by simpa [div_eq_mul_inv] using NLe hx (lL hs.1))
   _≤ ∫ s in Ioi 0,Nw*(1/(1+s)^2):=setIntegral_mono_set ((iInv2 0 le_rfl).const_mul Nw) (by filter_upwards [aeM mIoi] with s _;positivity) (Eventually.of_forall IocI)
   _=Nw:=by rw [integral_const_mul,vInv2 le_rfl];norm_num
lemma MNLe {x:St} (hx:x∈Bl) {s:R} (hs:0≤ s):|Mo x s+g s*No x s| ≤ (Mw+2*Nw)/(1+s^2):=by
 have hM:=MLe hx hs;have hN:=NLe hx hs;have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
 have hgN:|g s*No x s| ≤ 2*Nw/(1+s^2):=by
   rw [abs_mul,aP (gP hs)]
   calc _≤ 2*(Nw/(1+s)^2):=by gcongr;exact g2 hs
     _=2*Nw/(1+s)^2:=by ring
     _≤ 2*Nw/(1+s^2):=by gcongr;nlinarith
 calc _≤ |Mo x s|+|g s*No x s|:=aA _ _
   _≤ Mw/(1+s^2)+2*Nw/(1+s^2):=aL hM hgN
   _=(Mw+2*Nw)/(1+s^2):=by ring
lemma iMNT {x:St} (hx:x∈Bl):IntegrableOn (fun s=>em s*(Mo x s+g s*No x s)) (Ioi 0):=by
 have hC:0≤ Mw+2*Nw:=by unfold Mw Nw;have:=UwP;have:=TwP;have:=UpwP;have:=aqP;positivity
 refine (eTail2 (r:=0) (C:=Mw+2*Nw) le_rfl hC
   ((cMOf x).add (cg.mul (cNOf x))) ?_).1
 intro s hs
 have hM:=MLe hx hs;have hN:=NLe hx hs;have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
 have hgN:|g s*No x s| ≤ 2*Nw/(1+s^2):=by
   rw [abs_mul,aP (gP hs)]
   calc _≤ 2*(Nw/(1+s)^2):=by gcongr;exact g2 hs
     _=2*Nw/(1+s)^2:=by ring
     _≤ 2*Nw/(1+s^2):=by gcongr;nlinarith
 calc _≤ |Mo x s| + |g s*No x s|:=aA _ _
   _≤ Mw/(1+s^2)+2*Nw/(1+s^2):=aL hM hgN
   _=(Mw+2*Nw)/(1+s^2):=by ring
def Fq (x:St) (r:R):R :=
 (1+r)/aq * ∫ s in Ioi r,Up x s/(s/2+Uo x s)
def Fu (x:St) (r:R):R :=
 -((1+r^2)/au)*(ep r * ∫ s in Ioi r,em s*Ru x s)
def Ft (x:St) (r:R):R :=
 (1+r^2)/at_ *
   (t1 r*(∫ s in (0:R)..r,No x s) -
     r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s))
lemma Fq1 {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Fq x r| ≤ 1:=by
 unfold Fq
 have hk:=kQ1 hr;have hint:=(iQInt hx).mono_set (Ioi_subset_Ioi hr);have habs:|∫ s in Ioi r,Up x s/(s/2+Uo x s)| ≤
     Upw * ∫ s in Ioi r,K1 s:=by
      calc |∫ s in Ioi r,Up x s/(s/2+Uo x s)|
       ≤ ∫ s in Ioi r, |Up x s/(s/2+Uo x s)|:=aI
     _≤ ∫ s in Ioi r,Upw*(K1 s):=by
         refine sM hint.abs (hk.1.const_mul Upw) mIoi ?_
         intro s hs
         have hs0:0≤ s:=lT hr (lL hs)
         rw [abs_div,aP (hUPos hx hs0)]
         have hdp:0 < s/2+eps/(2*(1+s)):=by have:=eP;positivity
         calc |Up x s| / (s/2+Uo x s)
             ≤ (Upw/(1+s))/(s/2+eps/(2*(1+s))) :=
               div_le_div₀ (div_nonneg (lL UpwP) (by linarith)) (UpLe hx hs0)
                 hdp (hUGe hx hs0)
           _=Upw*(K1 s):=by field_simp [show 1+s≠ 0 by linarith,nG hdp]
     _=Upw * ∫ s in Ioi r,K1 s:=integral_const_mul _ _
 have hαq:=aqP;have hUpw:=lL UpwP
 rw [abs_mul,aP (div_pos (by linarith) hαq)]
 have hnum:700*Upw≤ aq:=by
   unfold Upw Ruw Uw Tw aq au eps del
   norm_num
 calc (1+r)/aq * |∫ s in Ioi r,Up x s/(s/2+Uo x s)|
     ≤ (1+r)/aq*(Upw * ∫ s in Ioi r,K1 s):=by gcongr
   _=Upw/aq*((1+r) * ∫ s in Ioi r,K1 s):=by ring
   _≤ Upw/aq*700:=by gcongr;exact hk.2
   _=700*Upw/aq:=by ring
   _≤ 1:=by rw [div_le_one hαq];exact hnum
lemma Fu1 {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Fu x r| ≤ 1:=by
 unfold Fu
 have hbd:=(eTail1 hr (lL RuwP) (cRuOf x)
   (fun s hs=>RuLe hx hs)).2
 have hαu:=auP
 rw [abs_mul,abs_neg,aP (div_pos (by positivity) hαu)]
 have hnum:2*Ruw≤ au:=by
   unfold Ruw Uw Tw aq au eps del
   norm_num
 calc (1+r^2)/au * |ep r * ∫ s in Ioi r,em s*Ru x s|
     = ((1+r^2) * |ep r * ∫ s in Ioi r,em s*Ru x s|)/au:=by ring
   _≤ (2*Ruw)/au:=by gcongr
   _≤ 1:=by rw [div_le_one hαu];exact hnum
lemma Ft1 {x:St} (hx:x∈Bl) {r:R} (hr:0≤ r):|Ft x r| ≤ 1:=by
 unfold Ft
 have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
 have hMw:0≤ Mw:=by unfold Mw;have:=UwP;have:=TwP;have:=aqP;positivity
 have hNint:=NIntLe hx hr;have ht1:(1+r^2) * |t1 r * ∫ s in (0:R)..r,No x s| ≤ 2*Nw:=by
   rw [abs_mul,aP (t1P hr)]
   calc (1+r^2)*(t1 r * |∫ s in (0:R)..r,No x s|)
       ≤ (1+r^2)*(2/(1+r^2)*Nw):=by gcongr;exact t1Up2 hr
     _=2*Nw:=by field_simp [show 1+r^2≠ 0 by positivity]
 have ht2:=(eTail2 (r:=r) (C:=Mw+2*Nw) hr (by linarith) ((cMOf x).add (cg.mul (cNOf x))) (fun _ hs=>MNLe hx hs)).2;have hαt:=atP;have hnum:Mw+4*Nw≤ at_:=by
   unfold Mw Nw Upw Ruw Uw Tw at_ aq au eps del
   norm_num
 rw [abs_mul,aP (div_pos (by positivity) hαt)]
 have hterm2':(1+r^2) * |r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s)| ≤ Mw+2*Nw:=ht2
 calc (1+r^2)/at_ *
       |t1 r*(∫ s in (0:R)..r,No x s) -
         r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s)|
     ≤ (1+r^2)/at_ *
       (|t1 r*(∫ s in (0:R)..r,No x s)| +
         |r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s)|):=by
       gcongr;exact abs_sub _ _
   _=((1+r^2) * |t1 r * ∫ s in (0:R)..r,No x s| +
         (1+r^2) * |r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s)|)/at_:=by
       ring
   _≤ (2*Nw+(Mw+2*Nw))/at_:=by gcongr
   _=(Mw+4*Nw)/at_:=by ring
   _≤ 1:=by rw [div_le_one hαt];exact hnum
def FSt (x:Bl):St :=
 BoundedContinuousFunction.mkOfBound
   ⟨fun r:Ici (0:R)=>(Fq x.1 r.1,Fu x.1 r.1,Ft x.1 r.1),by
     have hq:Continuous (fun r:Ici (0:R)=>Fq x.1 r.1):=by
       have hc:ContinuousOn (Fq x.1) (Ici 0) :=
         ((cC.add cId).div_const aq).mul
           (cIntI (iQInt x.2))
       exact hc.comp_continuous continuous_subtype_val (fun r=>r.2)
     have hu:Continuous (fun r:Ici (0:R)=>Fu x.1 r.1):=by
       have hint:=(eTail1 (r:=0) le_rfl (lL RuwP) (cRuOf x.1)
         (fun s hs=>RuLe x.2 hs)).1
       have hc:ContinuousOn (Fu x.1) (Ici 0) :=
         (((cC.add (continuous_pow 2).continuousOn).div_const au).neg).mul
           (cEp.continuousOn.mul
             (cIntI hint))
       exact hc.comp_continuous continuous_subtype_val (fun r=>r.2)
     have ht:Continuous (fun r:Ici (0:R)=>Ft x.1 r.1):=by
       have hc:ContinuousOn (Ft x.1) (Ici 0) :=
         ((cC.add (continuous_pow 2).continuousOn).div_const at_).mul
           ((ct1.mul (cInt0 (iNOf x.2))).sub
             (((cId.div_const 2).mul
               cEp.continuousOn).mul
               (cIntI (iMNT x.2))))
       exact hc.comp_continuous continuous_subtype_val (fun r=>r.2)
     exact hq.prodMk (hu.prodMk ht)⟩
   2 (fun r s=>by
     have hbd:∀ t:Ici (0:R), ‖(Fq x.1 t.1,Fu x.1 t.1,Ft x.1 t.1)‖ ≤ 1:=fun t=>by
       rw [Prod.norm_def,Prod.norm_def,norm_eq_abs,norm_eq_abs,norm_eq_abs]
       exact max_le (Fq1 x.2 t.2) (max_le (Fu1 x.2 t.2) (Ft1 x.2 t.2))
     calc dist (Fq x.1 r.1,Fu x.1 r.1,Ft x.1 r.1) (Fq x.1 s.1,Fu x.1 s.1,Ft x.1 s.1)
         ≤ ‖(Fq x.1 r.1,Fu x.1 r.1,Ft x.1 r.1)‖ + ‖(Fq x.1 s.1,Fu x.1 s.1,Ft x.1 s.1)‖ :=
           dist_le_norm_add_norm _ _
       _≤ 1+1:=aL (hbd r) (hbd s)
       _=2:=by norm_num)
def F (x:Bl):Bl :=
 ⟨FSt x,by
   rw [Bl,Metric.mem_closedBall,dist_zero_right]
   refine BoundedContinuousFunction.norm_le (by norm_num) |>.mpr (fun r=>?_)
   change ‖(Fq x.1 r.1,Fu x.1 r.1,Ft x.1 r.1)‖ ≤ 1
   rw [Prod.norm_def,Prod.norm_def,norm_eq_abs,norm_eq_abs,norm_eq_abs]
   exact max_le (Fq1 x.2 r.2) (max_le (Fu1 x.2 r.2) (Ft1 x.2 r.2))⟩
instance:Nonempty Bl:=⟨b0⟩
def dRw:R:=2*aq*Uw+aq*au+4*aq*Uw^2+4*Uw*au+8*aq*Tw+4*at_
def dUw:R:=au+dRw
def dMw:R:=2*aq*Uw^2+2*Uw*au+4*aq*Tw+2*aq*at_
def dNw:R:=2*au*(Uw^2+8*Tw+Upw) +
 Uw*(2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)
lemma dRu0:0≤ dRw:=by unfold dRw;have:=aqP;have:=auP;have:=atP;have:=UwP;have:=TwP;positivity
lemma dUp0:0≤ dUw:=add_nonneg (lL auP) dRu0
lemma dM0:0≤ dMw:=by unfold dMw;have:=aqP;have:=auP;have:=atP;have:=UwP;have:=TwP;positivity
lemma dN0:0≤ dNw:=by
 unfold dNw;have:=aqP;have:=auP;have:=atP;have:=UwP;have:=TwP
 have:=UpwP;have:=dUp0;positivity
lemma dPLe {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Po x s - Po y s| ≤ 4*aq/(1+s)*dist x y:=by
 have h1:=eSub (qLeQ hx hs) (qLeQ hy hs);have h2:|qo x s - qo y s| ≤ aq/(1+s)*dist x y:=by
   have hsub:qo x s - qo y s=aq/(1+s)*(qn x s - qn y s):=by unfold qo;ring
   rw [hsub,abs_mul,aP (div_pos aqP (by linarith))]
   exact mLl (dqn x y s) (div_nonneg (lL aqP) (by linarith))
 unfold Po
 calc _≤ 4 * |qo x s - qo y s|:=h1
   _≤ 4*(aq/(1+s)*dist x y):=by gcongr
   _=4*aq/(1+s)*dist x y:=by ring
lemma duLe (x y:St) (s:R):|uo x s - uo y s| ≤ au/(1+s^2)*dist x y:=by
 have hsub:uo x s - uo y s=au/(1+s^2)*(un x s - un y s):=by unfold uo;ring
 rw [hsub,abs_mul,aP (div_pos auP (by positivity))]
 exact mLl (dun x y s) (div_nonneg (lL auP) (by positivity))
lemma dULe (x y:St) (s:R):|Uo x s - Uo y s| ≤ au/(1+s^2)*dist x y:=by
 have:Uo x s - Uo y s=uo x s - uo y s:=by unfold Uo;ring
 rw [this];exact duLe x y s
lemma dULin (x y:St) {s:R} (hs:0≤ s):|Uo x s - Uo y s| ≤ 2*au/(1+s)*dist x y:=by
 have hD:0≤ dist x y:=dist_nonneg;have hαu:=lL auP;have hsq:1+s≤ 2*(1+s^2):=by nlinarith [sq_nonneg (s - 1)]
 calc _≤ au/(1+s^2)*dist x y:=dULe x y s
   _≤ 2*au/(1+s)*dist x y:=by
       refine mLr ?_ hD
       rw [div_le_div_iff₀ (by positivity) (by linarith)];nlinarith
lemma dTLe (x y:St) (s:R):|To x s - To y s| ≤ at_/(1+s^2)*dist x y:=by
 have hsub:To x s - To y s=at_/(1+s^2)*(tn x s - tn y s):=by unfold To vo;ring
 rw [hsub,abs_mul,aP (div_pos atP (by positivity))]
 exact mLl (dtn x y s) (div_nonneg (lL atP) (by positivity))
lemma dPU2 {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Po x s*Uo x s^2 - Po y s*Uo y s^2| ≤ (4*aq*Uw^2+4*Uw*au)/(1+s)*dist x y:=by
 have hD:0≤ dist x y:=dist_nonneg;have hs1:0 < 1+s:=by linarith
 have hαq:=lL aqP;have hαu:=lL auP;have hUw:=lL UwP;have hPy:=PLe2 hy hs;have hPy0:=lL (PPo y s);have hUx:=ULe hx hs;have hUy:=ULe hy hs;have hdP:=dPLe hx hy hs;have hdU:=dULe x y s;have hsp:Po x s*Uo x s^2 - Po y s*Uo y s^2 =
     (Po x s - Po y s)*Uo x s^2+Po y s*(Uo x s+Uo y s)*(Uo x s - Uo y s):=by ring
 rw [hsp]
 have ha:|(Po x s - Po y s)*Uo x s^2| ≤ 4*aq*Uw^2/(1+s)*dist x y:=by
   rw [abs_mul,abs_pow]
   calc |Po x s - Po y s| * |Uo x s| ^ 2
       ≤ (4*aq/(1+s)*dist x y)*(Uw/(1+s))^2:=by gcongr
     _=(1/(1+s)^2)*(4*aq*Uw^2/(1+s)*dist x y):=by field_simp [nG hs1]
     _≤ 1*(4*aq*Uw^2/(1+s)*dist x y):=by gcongr;rw [div_le_one (by positivity)];nlinarith
     _=4*aq*Uw^2/(1+s)*dist x y:=one_mul _
 have hb:|Po y s*(Uo x s+Uo y s)*(Uo x s - Uo y s)| ≤ 4*Uw*au/(1+s)*dist x y:=by
   rw [abs_mul,abs_mul,aN hPy0]
   have hsum:|Uo x s+Uo y s| ≤ 2*Uw/(1+s):=by
    calc _≤ |Uo x s| + |Uo y s|:=aA _ _
       _≤ Uw/(1+s)+Uw/(1+s):=aL hUx hUy
       _=2*Uw/(1+s):=by ring
   calc Po y s * |Uo x s+Uo y s| * |Uo x s - Uo y s|
       ≤ 2*(2*Uw/(1+s))*(au/(1+s^2)*dist x y):=by gcongr
     _=(1/(1+s^2))*(4*Uw*au/(1+s)*dist x y):=by ring
     _≤ 1*(4*Uw*au/(1+s)*dist x y):=by gcongr;rw [div_le_one (by positivity)];nlinarith
     _=4*Uw*au/(1+s)*dist x y:=one_mul _
 calc _≤ |(Po x s - Po y s)*Uo x s^2| + |Po y s*(Uo x s+Uo y s)*(Uo x s - Uo y s)|:=aA _ _
   _≤ 4*aq*Uw^2/(1+s)*dist x y+4*Uw*au/(1+s)*dist x y:=aL ha hb
   _=(4*aq*Uw^2+4*Uw*au)/(1+s)*dist x y:=by ring
lemma dPT {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Po x s*To x s - Po y s*To y s| ≤ (8*aq*Tw+4*at_)/(1+s)*dist x y:=by
 have hD:0≤ dist x y:=dist_nonneg;have hs1:0 < 1+s:=by linarith
 have hαq:=lL aqP;have hαt:=lL atP;have hTw:=lL TwP;have hPy:=PLe2 hy hs;have hPy0:=lL (PPo y s);have hTx:=TLe hx hs;have hdP:=dPLe hx hy hs;have hdT:=dTLe x y s;have hfrac:(1+s)/(1+s^2)≤ 2:=by rw [div_le_iff₀ (by positivity)];nlinarith [sq_nonneg (s - 1)]
 have hsp:Po x s*To x s - Po y s*To y s =
     (Po x s - Po y s)*To x s+Po y s*(To x s - To y s):=by ring
 rw [hsp]
 have ha:|(Po x s - Po y s)*To x s| ≤ 8*aq*Tw/(1+s)*dist x y:=by
   rw [abs_mul]
   calc |Po x s - Po y s| * |To x s|
       ≤ (4*aq/(1+s)*dist x y)*(Tw/(1+s^2)):=by gcongr
     _=(1/(1+s^2))*(4*aq*Tw/(1+s)*dist x y):=by ring
     _≤ 2*(4*aq*Tw/(1+s)*dist x y):=by gcongr;rw [div_le_iff₀ (by positivity)];nlinarith
     _=8*aq*Tw/(1+s)*dist x y:=by ring
 have hb:|Po y s*(To x s - To y s)| ≤ 4*at_/(1+s)*dist x y:=by
   rw [abs_mul,aN hPy0]
   calc _≤ 2*(at_/(1+s^2)*dist x y):=by gcongr
     _=((1+s)/(1+s^2))*(2*at_/(1+s)*dist x y):=by field_simp [nG hs1]
     _≤ 2*(2*at_/(1+s)*dist x y):=by gcongr
     _=4*at_/(1+s)*dist x y:=by ring
 calc _≤ |(Po x s - Po y s)*To x s| + |Po y s*(To x s - To y s)|:=aA _ _
   _≤ 8*aq*Tw/(1+s)*dist x y+4*at_/(1+s)*dist x y:=aL ha hb
   _=(8*aq*Tw+4*at_)/(1+s)*dist x y:=by ring
lemma dRuLe {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Ru x s - Ru y s| ≤ dRw/(1+s)*dist x y:=by
 have hD:0≤ dist x y:=dist_nonneg;have hs1:0 < 1+s:=by linarith
 have hαq:=lL aqP;have hαu:=lL auP;have hUw:=lL UwP;have hPym1:=Pm1Le hy hs;have hUx:=ULe hx hs;have hdP:=dPLe hx hy hs;have hdU:=dULe x y s;have h1:|s/2*(Po x s - 1)*Uo x s - s/2*(Po y s - 1)*Uo y s| ≤
     (2*aq*Uw+aq*au)/(1+s)*dist x y:=by
   have hsp:s/2*(Po x s - 1)*Uo x s - s/2*(Po y s - 1)*Uo y s =
       s/2*(Po x s - Po y s)*Uo x s+s/2*(Po y s - 1)*(Uo x s - Uo y s):=by ring
   rw [hsp]
   have ha:|s/2*(Po x s - Po y s)*Uo x s| ≤ 2*aq*Uw/(1+s)*dist x y:=by
     rw [abs_mul,abs_mul,aN (by linarith:0≤ s/2)]
     calc s/2 * |Po x s - Po y s| * |Uo x s|
         ≤ s/2*(4*aq/(1+s)*dist x y)*(Uw/(1+s)):=by gcongr
       _=(s/(1+s))*(2*aq*Uw/(1+s)*dist x y):=by ring
       _≤ 1*(2*aq*Uw/(1+s)*dist x y):=by gcongr;rw [div_le_one hs1];linarith
       _=2*aq*Uw/(1+s)*dist x y:=one_mul _
   have hb:|s/2*(Po y s - 1)*(Uo x s - Uo y s)| ≤ aq*au/(1+s)*dist x y:=by
     rw [abs_mul,abs_mul,aN (by linarith:0≤ s/2)]
     calc s/2 * |Po y s - 1| * |Uo x s - Uo y s|
         ≤ s/2*(2*aq/(1+s))*(au/(1+s^2)*dist x y):=by gcongr
       _=(s/(1+s^2))*(aq*au/(1+s)*dist x y):=by ring
       _≤ 1*(aq*au/(1+s)*dist x y):=by gcongr;rw [div_le_one (by positivity)];nlinarith [sq_nonneg (s - 1)]
       _=aq*au/(1+s)*dist x y:=one_mul _
   calc _≤ |s/2*(Po x s - Po y s)*Uo x s| + |s/2*(Po y s - 1)*(Uo x s - Uo y s)|:=aA _ _
     _≤ 2*aq*Uw/(1+s)*dist x y+aq*au/(1+s)*dist x y:=aL ha hb
     _=(2*aq*Uw+aq*au)/(1+s)*dist x y:=by ring
 have h2:=dPU2 hx hy hs;have h3:=dPT hx hy hs;have htot:Ru x s - Ru y s =
     (s/2*(Po x s - 1)*Uo x s - s/2*(Po y s - 1)*Uo y s) +
     (Po x s*Uo x s^2 - Po y s*Uo y s^2) +
     (Po x s*To x s - Po y s*To y s):=by unfold Ru;ring
 rw [htot];unfold dRw
 calc _≤ |s/2*(Po x s - 1)*Uo x s - s/2*(Po y s - 1)*Uo y s| +
         |Po x s*Uo x s^2 - Po y s*Uo y s^2| +
         |Po x s*To x s - Po y s*To y s| :=
       lT (aA _ _) (by gcongr;exact aA _ _)
   _≤ (2*aq*Uw+aq*au)/(1+s)*dist x y +
         (4*aq*Uw^2+4*Uw*au)/(1+s)*dist x y +
         (8*aq*Tw+4*at_)/(1+s)*dist x y:=aL (aL h1 h2) h3
   _=_:=by ring
lemma dUpLe {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Up x s - Up y s| ≤ dUw/(1+s)*dist x y:=by
 have hsp:Up x s - Up y s=s/2*(uo x s - uo y s)+(Ru x s - Ru y s):=by rw [UpD,UpD];ring
 rw [hsp];unfold dUw
 have hs1:0 < 1+s:=by linarith
 have hD:0≤ dist x y:=dist_nonneg;have hαu:=lL auP;have h1:|s/2*(uo x s - uo y s)| ≤ au/(1+s)*dist x y:=by
   rw [abs_mul,aN (by linarith:0≤ s/2)]
   calc _≤ s/2*(au/(1+s^2)*dist x y):=by gcongr;exact duLe x y s
     _=(s*(1+s)/(2*(1+s^2)))*(au/(1+s)*dist x y):=by field_simp [nG hs1]
     _≤ 1*(au/(1+s)*dist x y):=by
         refine mLr ?_ (by positivity)
         rw [div_le_one (by positivity)];nlinarith [sq_nonneg (s - 1)]
     _=au/(1+s)*dist x y:=one_mul _
 calc _≤ |s/2*(uo x s - uo y s)| + |Ru x s - Ru y s|:=aA _ _
   _≤ au/(1+s)*dist x y+dRw/(1+s)*dist x y:=aL h1 (dRuLe hx hy hs)
   _=(au+dRw)/(1+s)*dist x y:=by ring
lemma dMLe {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|Mo x s - Mo y s| ≤ dMw/(1+s^2)*dist x y:=by
 have hsp:Mo x s - Mo y s =
     (Po x s - Po y s)*Uo x s^2/2 +
     Po y s*(Uo x s+Uo y s)*(Uo x s - Uo y s)/2 +
     (Po x s - Po y s)*To x s +
     (Po y s - 1)*(To x s - To y s):=by rw [MD,MD];ring
 rw [hsp];unfold dMw
 have hD:0≤ dist x y:=dist_nonneg;have hs1:0 < 1+s:=by linarith
 have hαq:=lL aqP;have hαu:=lL auP;have hαt:=lL atP;have hUw:=lL UwP;have hTw:=lL TwP;have hPy:=PLe2 hy hs;have hPy0:=lL (PPo y s);have hPym1:=Pm1Le hy hs;have hUx:=ULe hx hs;have hUy:=ULe hy hs;have hTx:=TLe hx hs;have hdP:=dPLe hx hy hs;have hdU:=dULe x y s;have hdT:=dTLe x y s;have h1:|(Po x s - Po y s)*Uo x s^2/2| ≤ 2*aq*Uw^2/(1+s^2)*dist x y:=by
   rw [abs_div,abs_mul,abs_pow,aP (by norm_num:(0:R) < 2)]
   calc |Po x s - Po y s| * |Uo x s| ^ 2/2
       ≤ (4*aq/(1+s)*dist x y)*(Uw/(1+s))^2/2:=by gcongr
     _=(1/(1+s))*(2*aq*Uw^2/(1+s)^2*dist x y):=by field_simp [nG hs1];ring
     _≤ 1*(2*aq*Uw^2/(1+s)^2*dist x y):=by gcongr;rw [div_le_one hs1];linarith
     _=2*aq*Uw^2/(1+s)^2*dist x y:=one_mul _
     _≤ 2*aq*Uw^2/(1+s^2)*dist x y:=by gcongr;nlinarith
 have h2:|Po y s*(Uo x s+Uo y s)*(Uo x s - Uo y s)/2| ≤
     2*Uw*au/(1+s^2)*dist x y:=by
   rw [abs_div,abs_mul,abs_mul,aN hPy0,aP (by norm_num:(0:R) < 2)]
   have hsum:|Uo x s+Uo y s| ≤ 2*Uw/(1+s):=by
    calc _≤ |Uo x s| + |Uo y s|:=aA _ _
       _≤ Uw/(1+s)+Uw/(1+s):=aL hUx hUy
       _=2*Uw/(1+s):=by ring
   calc Po y s * |Uo x s+Uo y s| * |Uo x s - Uo y s| / 2
       ≤ 2*(2*Uw/(1+s))*(au/(1+s^2)*dist x y)/2:=by gcongr
     _=(1/(1+s))*(2*Uw*au/(1+s^2)*dist x y):=by ring
     _≤ 1*(2*Uw*au/(1+s^2)*dist x y):=by gcongr;rw [div_le_one hs1];linarith
     _=2*Uw*au/(1+s^2)*dist x y:=one_mul _
 have h3:|(Po x s - Po y s)*To x s| ≤ 4*aq*Tw/(1+s^2)*dist x y:=by
   rw [abs_mul]
   calc |Po x s - Po y s| * |To x s|
       ≤ (4*aq/(1+s)*dist x y)*(Tw/(1+s^2)):=by gcongr
     _=(1/(1+s))*(4*aq*Tw/(1+s^2)*dist x y):=by ring
     _≤ 1*(4*aq*Tw/(1+s^2)*dist x y):=by gcongr;rw [div_le_one hs1];linarith
     _=4*aq*Tw/(1+s^2)*dist x y:=one_mul _
 have h4:|(Po y s - 1)*(To x s - To y s)| ≤ 2*aq*at_/(1+s^2)*dist x y:=by
   rw [abs_mul]
   calc |Po y s - 1| * |To x s - To y s|
       ≤ (2*aq/(1+s))*(at_/(1+s^2)*dist x y):=by gcongr
     _=(1/(1+s))*(2*aq*at_/(1+s^2)*dist x y):=by ring
     _≤ 1*(2*aq*at_/(1+s^2)*dist x y):=by gcongr;rw [div_le_one hs1];linarith
     _=2*aq*at_/(1+s^2)*dist x y:=one_mul _
 have habs4:∀ a b c d:R, |a+b+c+d| ≤ |a| + |b| + |c| + |d|:=fun a b c d =>
   lT (aA _ _) (by gcongr;exact lT (aA _ _) (by gcongr;exact aA _ _))
 calc _≤ _+_+_+_:=habs4 _ _ _ _
   _≤ 2*aq*Uw^2/(1+s^2)*dist x y+2*Uw*au/(1+s^2)*dist x y +
         4*aq*Tw/(1+s^2)*dist x y+2*aq*at_/(1+s^2)*dist x y :=
       aL (aL (aL h1 h2) h3) h4
   _=_:=by ring
lemma dNLe {x y:St} (hx:x∈Bl) (hy:y∈Bl) {s:R} (hs:0≤ s):|No x s - No y s| ≤ dNw/(1+s)^2*dist x y:=by
 set H:St→R:=fun z=>Po z s*(Uo z s^2/2+2*To z s) - Up z s
 have hN:∀ z,No z s=Uo z s*H z:=fun z=>by unfold No Eo;dsimp only [H];ring
 rw [hN x,hN y]
 have hsp:Uo x s*H x - Uo y s*H y=(Uo x s - Uo y s)*H x+Uo y s*(H x - H y):=by ring
 rw [hsp];unfold dNw
 have hD:0≤ dist x y:=dist_nonneg;have hs1:0 < 1+s:=by linarith
 have hαq:=lL aqP;have hαu:=lL auP;have hαt:=lL atP;have hUw:=lL UwP;have hTw:=lL TwP;have hUpw:=lL UpwP;have hHx:|H x| ≤ (Uw^2+8*Tw+Upw)/(1+s):=by
   have hP:=PLe2 hx hs;have hP0:=lL (PPo x s);have hU:=ULe hx hs;have hT:=TLe hx hs;have hUp:=UpLe hx hs;have hsq:1+s≤ 2*(1+s^2):=by nlinarith [sq_nonneg (s - 1)]
   have h1:|Po x s*(Uo x s^2/2+2*To x s)| ≤ (Uw^2+8*Tw)/(1+s):=by
     rw [abs_mul,aN hP0]
     have ha:|Uo x s^2/2| ≤ Uw^2/(2*(1+s)):=by
       rw [abs_div,abs_pow,aP (by norm_num:(0:R) < 2)]
       calc |Uo x s| ^ 2/2≤ (Uw/(1+s))^2/2:=by gcongr
         _=(1/(1+s))*(Uw^2/(2*(1+s))):=by field_simp [nG hs1]
         _≤ 1*(Uw^2/(2*(1+s))):=by gcongr;rw [div_le_one hs1];linarith
         _=Uw^2/(2*(1+s)):=one_mul _
     have hb:|2*To x s| ≤ 4*Tw/(1+s):=by
       rw [abs_mul,aP (by norm_num:(0:R) < 2)]
       calc 2 * |To x s| ≤ 2*(Tw/(1+s^2)):=by gcongr
         _≤ 4*Tw/(1+s):=by rw [mul_div_assoc',div_le_div_iff₀ (by positivity) hs1];nlinarith
     calc Po x s * |Uo x s^2/2+2*To x s|
         ≤ 2*(|Uo x s^2/2| + |2*To x s|):=by gcongr;exact aA _ _
       _≤ 2*(Uw^2/(2*(1+s))+4*Tw/(1+s)):=by gcongr
       _=(Uw^2+8*Tw)/(1+s):=by field_simp [nG hs1];ring
   dsimp only [H]
   calc _≤ |Po x s*(Uo x s^2/2+2*To x s)| + |Up x s|:=abs_sub _ _
     _≤ (Uw^2+8*Tw)/(1+s)+Upw/(1+s):=aL h1 hUp
     _=(Uw^2+8*Tw+Upw)/(1+s):=by ring
 have hdH:|H x - H y| ≤
     (2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)/(1+s)*dist x y:=by
   have hspH:H x - H y =
       (Po x s*Uo x s^2 - Po y s*Uo y s^2)/2 +
       2*(Po x s*To x s - Po y s*To y s) - (Up x s - Up y s):=by dsimp only [H];ring
   rw [hspH]
   have hPU2:=dPU2 hx hy hs;have hPT:=dPT hx hy hs;have hdUp:=dUpLe hx hy hs;have h1':|(Po x s*Uo x s^2 - Po y s*Uo y s^2)/2| ≤
       (2*aq*Uw^2+4*Uw*au)/(1+s)*dist x y:=by
     rw [abs_div,aP (by norm_num:(0:R) < 2)]
     have hpos2:0≤ 2*Uw*au/(1+s)*dist x y:=by positivity
     calc |Po x s*Uo x s^2 - Po y s*Uo y s^2| / 2
         ≤ ((4*aq*Uw^2+4*Uw*au)/(1+s)*dist x y)/2:=by gcongr
       _≤ (2*aq*Uw^2+4*Uw*au)/(1+s)*dist x y:=by
           have heq:((4*aq*Uw^2+4*Uw*au)/(1+s)*dist x y)/2 +
               2*Uw*au/(1+s)*dist x y =
               (2*aq*Uw^2+4*Uw*au)/(1+s)*dist x y:=by ring
           linarith
   have h2':|2*(Po x s*To x s - Po y s*To y s)| ≤
       (16*aq*Tw+8*at_)/(1+s)*dist x y:=by
     rw [abs_mul,aP (by norm_num:(0:R) < 2)]
     calc 2 * |Po x s*To x s - Po y s*To y s|
         ≤ 2*((8*aq*Tw+4*at_)/(1+s)*dist x y):=by gcongr
       _=(16*aq*Tw+8*at_)/(1+s)*dist x y:=by ring
   calc _≤ |(Po x s*Uo x s^2 - Po y s*Uo y s^2)/2| +
           |2*(Po x s*To x s - Po y s*To y s)| + |Up x s - Up y s| :=
         lT (abs_sub _ _) (by gcongr;exact aA _ _)
     _≤ (2*aq*Uw^2+4*Uw*au)/(1+s)*dist x y +
           (16*aq*Tw+8*at_)/(1+s)*dist x y+dUw/(1+s)*dist x y :=
         aL (aL h1' h2') hdUp
     _=_:=by ring
 have hA:|(Uo x s - Uo y s)*H x| ≤
     2*au*(Uw^2+8*Tw+Upw)/(1+s)^2*dist x y:=by
   rw [abs_mul]
   calc |Uo x s - Uo y s| * |H x|
       ≤ (2*au/(1+s)*dist x y)*((Uw^2+8*Tw+Upw)/(1+s)):=by gcongr;exact dULin x y hs
     _=2*au*(Uw^2+8*Tw+Upw)/(1+s)^2*dist x y:=by field_simp [nG hs1]
 have hB:|Uo y s*(H x - H y)| ≤
     Uw*(2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)/(1+s)^2*dist x y:=by
   rw [abs_mul]
   calc |Uo y s| * |H x - H y|
       ≤ (Uw/(1+s))*((2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)/(1+s)*dist x y):=by gcongr;exact ULe hy hs
     _=Uw*(2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)/(1+s)^2*dist x y:=by field_simp [nG hs1]
 calc _≤ |(Uo x s - Uo y s)*H x| + |Uo y s*(H x - H y)|:=aA _ _
   _≤ 2*au*(Uw^2+8*Tw+Upw)/(1+s)^2*dist x y +
         Uw*(2*aq*Uw^2+4*Uw*au+16*aq*Tw+8*at_+dUw)/(1+s)^2*dist x y :=
       aL hA hB
   _=_:=by ring
lemma dFq {x y:St} (hx:x∈Bl) (hy:y∈Bl) {r:R} (hr:0≤ r):|Fq x r - Fq y r| ≤ (1/2)*dist x y:=by
 unfold Fq
 have hD:0≤ dist x y:=dist_nonneg;have hαq:=aqP;have hintx:=(iQInt hx).mono_set (Ioi_subset_Ioi hr);have hinty:=(iQInt hy).mono_set (Ioi_subset_Ioi hr);have hk1:=kQ1 hr;have hk2:=kQ2 hr
 rw [← mul_sub, ← integral_sub hintx hinty,abs_mul,aP (div_pos (by linarith) hαq)]
 have hbd:|∫ s in Ioi r,(Up x s/(s/2+Uo x s) - Up y s/(s/2+Uo y s))| ≤
     dUw*dist x y*(∫ s in Ioi r,K1 s) +
     Upw*au*dist x y*(∫ s in Ioi r,K2 s):=by
      calc |∫ s in Ioi r,(Up x s/(s/2+Uo x s) - Up y s/(s/2+Uo y s))|
       ≤ ∫ s in Ioi r, |Up x s/(s/2+Uo x s) - Up y s/(s/2+Uo y s)|:=aI
     _≤ ∫ s in Ioi r,(dUw*dist x y*(K1 s) +
           Upw*au*dist x y*(K2 s)):=by
         refine sM (hintx.sub hinty).abs
           ((hk1.1.const_mul _).add (hk2.1.const_mul _)) mIoi ?_
         intro s hs
         have hs0:0≤ s:=lT hr (lL hs);have hdx:=hUPos hx hs0;have hdy:=hUPos hy hs0;have hdp:0 < s/2+eps/(2*(1+s)):=by have:=eP;positivity
         have hsp:Up x s/(s/2+Uo x s) - Up y s/(s/2+Uo y s) =
             (Up x s - Up y s)/(s/2+Uo x s) +
             Up y s*(Uo y s - Uo x s)/((s/2+Uo x s)*(s/2+Uo y s)):=by
           have hxne:s/2+Uo x s≠ 0:=nG hdx;have hyne:s/2+Uo y s≠ 0:=nG hdy
           rw [div_sub_div _ _ hxne hyne,div_add_div _ _ hxne (mul_ne_zero hxne hyne)]
           field_simp [hxne,hyne];ring
         rw [hsp]
         have hA:|(Up x s - Up y s)/(s/2+Uo x s)| ≤
             dUw*dist x y*(K1 s):=by
           rw [abs_div,aP hdx]
           have hnum:=dUpLe hx hy hs0
           calc |Up x s - Up y s| / (s/2+Uo x s)
               ≤ (dUw/(1+s)*dist x y)/(s/2+eps/(2*(1+s))) :=
                 div_le_div₀ (mul_nonneg (div_nonneg dUp0 (by linarith)) hD) hnum hdp (hUGe hx hs0)
             _=dUw*dist x y*(K1 s):=by field_simp [show 1+s≠ 0 by linarith,nG hdp]
         have hB:|Up y s*(Uo y s - Uo x s)/((s/2+Uo x s)*(s/2+Uo y s))| ≤
             Upw*au*dist x y*(K2 s):=by
           rw [abs_div,abs_mul,aP (mul_pos hdx hdy),abs_sub_comm]
           have hUp:=UpLe hy hs0;have hdU:=dULe x y s;have hUpw:=lL UpwP;have hαu:=lL auP;have hnum:|Up y s| * |Uo x s - Uo y s| ≤
               (Upw/(1+s))*(au/(1+s^2)*dist x y):=by gcongr
           have hden2:(s/2+eps/(2*(1+s)))^2≤ (s/2+Uo x s)*(s/2+Uo y s):=by rw [sq];exact mul_le_mul (hUGe hx hs0) (hUGe hy hs0) (lL hdp) (lL hdx)
           calc |Up y s| * |Uo x s - Uo y s| / ((s/2+Uo x s)*(s/2+Uo y s))
               ≤ ((Upw/(1+s))*(au/(1+s^2)*dist x y))/(s/2+eps/(2*(1+s)))^2 :=
                 div_le_div₀ (by positivity) hnum (pow_pos hdp 2) hden2
             _=Upw*au*dist x y*(K2 s):=by field_simp [show 1+s≠ 0 by linarith,show 1+s^2≠ 0 by positivity,nG hdp]
         exact lT (aA _ _) (aL hA hB)
     _=_:=by rw [integral_add (hk1.1.const_mul _) (hk2.1.const_mul _),integral_const_mul,integral_const_mul]
 have hUpw:=lL UpwP;have hαu:=lL auP;have hdUp:=dUp0;have hnum:(700*dUw+18/eps*Upw*au)/aq≤ 1/2:=by unfold dUw dRw Upw Ruw Uw Tw aq au at_ eps del;norm_num
 calc (1+r)/aq * |∫ s in Ioi r,(Up x s/(s/2+Uo x s) - Up y s/(s/2+Uo y s))|
     ≤ (1+r)/aq*(dUw*dist x y*(∫ s in Ioi r,K1 s) +
         Upw*au*dist x y*(∫ s in Ioi r,K2 s)):=by
       gcongr
   _=(dUw*((1+r) * ∫ s in Ioi r,K1 s) +
         Upw*au*((1+r) * ∫ s in Ioi r,K2 s))/aq*dist x y:=by
       ring
   _≤ (dUw*700+Upw*au*(18/eps))/aq*dist x y:=by gcongr;exact hk1.2;exact hk2.2
   _=(700*dUw+18/eps*Upw*au)/aq*dist x y:=by ring
   _≤ (1/2)*dist x y:=by gcongr
lemma dFu {x y:St} (hx:x∈Bl) (hy:y∈Bl) {r:R} (hr:0≤ r):|Fu x r - Fu y r| ≤ (1/2)*dist x y:=by
 unfold Fu
 have hD:0≤ dist x y:=dist_nonneg;have hαu:=auP;have hintx:=(eTail1 (r:=0) le_rfl (lL RuwP) (cRuOf x)
   (fun s hs=>RuLe hx hs)).1.mono_set (Ioi_subset_Ioi hr)
 have hinty:=(eTail1 (r:=0) le_rfl (lL RuwP) (cRuOf y)
   (fun s hs=>RuLe hy hs)).1.mono_set (Ioi_subset_Ioi hr)
 have hbd:(1+r^2) * |ep r * ∫ s in Ioi r,em s*(Ru x s - Ru y s)| ≤
     2*(dRw*dist x y) :=
   (eTail1 hr (mul_nonneg dRu0 hD)
     ((cRuOf x).sub (cRuOf y)) (fun s hs=>by
       calc _≤ dRw/(1+s)*dist x y:=dRuLe hx hy hs
         _=dRw*dist x y/(1+s):=by ring)).2
 have hsub:-((1+r^2)/au)*(ep r * ∫ s in Ioi r,em s*Ru x s) -
     -((1+r^2)/au)*(ep r * ∫ s in Ioi r,em s*Ru y s) =
     -((1+r^2)/au)*(ep r * ∫ s in Ioi r,em s*(Ru x s - Ru y s)):=by
   have h1:(∫ s in Ioi r,em s*Ru x s) - ∫ s in Ioi r,em s*Ru y s =
       ∫ s in Ioi r,em s*(Ru x s - Ru y s):=by
     rw [← integral_sub hintx hinty];congr 1;ext s;ring
   linear_combination -((1+r^2)/au)*ep r*h1
 rw [hsub,abs_mul,abs_neg,aP (div_pos (by positivity) hαu)]
 have hnum:2*dRw/au≤ 1/2:=by unfold dRw Uw Tw aq au at_ eps del;norm_num
 calc (1+r^2)/au * |ep r * ∫ s in Ioi r,em s*(Ru x s - Ru y s)|
     = ((1+r^2) * |ep r * ∫ s in Ioi r,em s*(Ru x s - Ru y s)|)/au:=by ring
   _≤ (2*(dRw*dist x y))/au:=div_le_div_of_nonneg_right hbd (lL hαu)
   _=2*dRw/au*dist x y:=by ring
   _≤ (1/2)*dist x y:=by gcongr
lemma dFt {x y:St} (hx:x∈Bl) (hy:y∈Bl) {r:R} (hr:0≤ r):|Ft x r - Ft y r| ≤ (1/2)*dist x y:=by
 unfold Ft
 have hD:0≤ dist x y:=dist_nonneg;have hαt:=atP;have hdN:=dN0;have hdM:=dM0;have hNx:=iNOf hx;have hNy:=iNOf hy;have hMNx:=(iMNT hx).mono_set (Ioi_subset_Ioi hr);have hMNy:=(iMNT hy).mono_set (Ioi_subset_Ioi hr);have hNd:(∫ s in (0:R)..r,No x s) - ∫ s in (0:R)..r,No y s =
     ∫ s in (0:R)..r,(No x s - No y s):=by
   rw [iiLe hr,iiLe hr,
       iiLe hr,
       ← integral_sub (hNx.mono_set IocI) (hNy.mono_set IocI)]
 have hMNd:(∫ s in Ioi r,em s*(Mo x s+g s*No x s)) -
     ∫ s in Ioi r,em s*(Mo y s+g s*No y s) =
     ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s)):=by
   rw [← integral_sub hMNx hMNy];congr 1;ext s;ring
 have hsub:(1+r^2)/at_ *
       (t1 r*(∫ s in (0:R)..r,No x s) -
         r/2*ep r * ∫ s in Ioi r,em s*(Mo x s+g s*No x s)) -
     (1+r^2)/at_ *
       (t1 r*(∫ s in (0:R)..r,No y s) -
         r/2*ep r * ∫ s in Ioi r,em s*(Mo y s+g s*No y s)) =
     (1+r^2)/at_ *
       (t1 r*(∫ s in (0:R)..r,(No x s - No y s)) -
         r/2*ep r *
           ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s))):=by
   linear_combination (1+r^2)/at_*t1 r*hNd -
     (1+r^2)/at_*(r/2*ep r)*hMNd
 have hNint:|∫ s in (0:R)..r,(No x s - No y s)| ≤ dNw*dist x y:=by
   rw [iiLe hr]
   calc |∫ s in Ioc 0 r,(No x s - No y s)|
       ≤ ∫ s in Ioc 0 r, |No x s - No y s|:=aI
     _≤ ∫ s in Ioc 0 r,(dNw*dist x y)*(1/(1+s)^2):=by
         refine sM ((hNx.sub hNy).mono_set IocI).abs
           (((iInv2 0 le_rfl).mono_set IocI).const_mul _)
           mIoc ?_
         intro s hs
         calc _≤ dNw/(1+s)^2*dist x y:=dNLe hx hy (lL hs.1)
           _=dNw*dist x y*(1/(1+s)^2):=by ring
     _≤ ∫ s in Ioi 0,(dNw*dist x y)*(1/(1+s)^2):=by
         refine setIntegral_mono_set ((iInv2 0 le_rfl).const_mul _) ?_
           (Eventually.of_forall IocI)
         filter_upwards [aeM mIoi] with s hs;positivity
     _=dNw*dist x y:=by rw [integral_const_mul,vInv2 le_rfl];norm_num
 have ht1:(1+r^2) * |t1 r*(∫ s in (0:R)..r,(No x s - No y s))| ≤ 2*dNw*dist x y:=by
   rw [abs_mul,aP (t1P hr)]
   calc (1+r^2)*(t1 r * |∫ s in (0:R)..r,(No x s - No y s)|)
       ≤ (1+r^2)*(2/(1+r^2)*(dNw*dist x y)):=by gcongr;exact t1Up2 hr
     _=2*dNw*dist x y:=by field_simp [show 1+r^2≠ 0 by positivity]
 have ht2:(1+r^2) * |r/2*ep r *
       ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s))| ≤
     (dMw+2*dNw)*dist x y :=
   (eTail2 (r:=r) (C:=(dMw+2*dNw)*dist x y) hr (by positivity)
     (((cMOf x).sub (cMOf y)).add
       (cg.mul ((cNOf x).sub (cNOf y)))) (fun s hs=>by
       have hM:=dMLe hx hy hs;have hN:=dNLe hx hy hs;have hgN:|g s*(No x s - No y s)| ≤ 2*dNw/(1+s^2)*dist x y:=by
         rw [abs_mul,aP (gP hs)]
         calc _≤ 2*(dNw/(1+s)^2*dist x y):=by gcongr;exact g2 hs
           _=2*dNw/(1+s)^2*dist x y:=by ring
           _≤ 2*dNw/(1+s^2)*dist x y:=by gcongr;nlinarith
       calc |(Mo x s - Mo y s)+g s*(No x s - No y s)|
           ≤ |Mo x s - Mo y s| + |g s*(No x s - No y s)|:=aA _ _
         _≤ dMw/(1+s^2)*dist x y+2*dNw/(1+s^2)*dist x y:=aL hM hgN
         _=(dMw+2*dNw)*dist x y/(1+s^2):=by ring)).2
 have hnum:(dMw+4*dNw)/at_≤ 1/2:=by unfold dMw dNw dUw dRw Upw Ruw Uw Tw at_ aq au eps del;norm_num
 rw [hsub,abs_mul,aP (div_pos (by positivity) hαt)]
 calc (1+r^2)/at_ *
       |t1 r*(∫ s in (0:R)..r,(No x s - No y s)) -
         r/2*ep r *
           ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s))|
     ≤ (1+r^2)/at_ *
       (|t1 r*(∫ s in (0:R)..r,(No x s - No y s))| +
         |r/2*ep r *
           ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s))|):=by
       gcongr;exact abs_sub _ _
   _=((1+r^2) * |t1 r*(∫ s in (0:R)..r,(No x s - No y s))| +
         (1+r^2) * |r/2*ep r *
           ∫ s in Ioi r,em s*((Mo x s - Mo y s)+g s*(No x s - No y s))|)/at_:=by
       ring
   _≤ (2*dNw*dist x y+(dMw+2*dNw)*dist x y)/at_ :=
       div_le_div_of_nonneg_right (aL ht1 ht2) (lL hαt)
   _=(dMw+4*dNw)/at_*dist x y:=by ring
   _≤ (1/2)*dist x y:=by gcongr
lemma cF:ContractingWith (1/2:NNReal) F:=by
 refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
 change dist (FSt x) (FSt y)≤ (1/2:R)*dist x.1 y.1
 rw [dist_eq_norm,BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) dist_nonneg)]
 intro r
 change ‖(Fq x.1 r.1 - Fq y.1 r.1,Fu x.1 r.1 - Fu y.1 r.1,Ft x.1 r.1 - Ft y.1 r.1)‖ ≤
   (1/2:R)*dist x.1 y.1
 rw [Prod.norm_def,Prod.norm_def,norm_eq_abs,norm_eq_abs,norm_eq_abs]
 exact max_le (dFq x.2 y.2 r.2)
   (max_le (dFu x.2 y.2 r.2) (dFt x.2 y.2 r.2))
def xS:Bl:=cF.fixedPoint F
lemma FxS:F xS=xS:=cF.fixedPoint_isFixedPt
lemma qSEq {r:R} (hr:0≤ r):qo xS.1 r = ∫ s in Ioi r,Up xS.1 s/(s/2+Uo xS.1 s):=by
 have hfix:(F xS).1 ⟨r,hr⟩ = xS.1 ⟨r,hr⟩:=congrFun (congrArg DFunLike.coe (congrArg Subtype.val FxS)) ⟨r,hr⟩;have h1:Fq xS.1 r=qn xS.1 r:=by
   have:=congrArg Prod.fst hfix
   simpa [F,FSt,qn,cl,max_eq_left hr] using this
 unfold qo Fq at *
 rw [← h1]
 generalize ∫ s in Ioi r,Up xS.1 s/(s/2+Uo xS.1 s)=I
 field_simp [nG aqP,show 1+r≠ 0 by linarith]
lemma uSEq {r:R} (hr:0≤ r):uo xS.1 r = -(ep r * ∫ s in Ioi r,em s*Ru xS.1 s):=by
 have hfix:(F xS).1 ⟨r,hr⟩ = xS.1 ⟨r,hr⟩:=congrFun (congrArg DFunLike.coe (congrArg Subtype.val FxS)) ⟨r,hr⟩;have h1:Fu xS.1 r=un xS.1 r:=by
   have:=congrArg (fun p:R × R × R=>p.2.1) hfix
   simpa [F,FSt,un,cl,max_eq_left hr] using this
 unfold uo Fu at *
 rw [← h1]
 generalize ep r * ∫ s in Ioi r,em s*Ru xS.1 s=I
 field_simp [nG auP,show 1+r^2≠ 0 by positivity]
lemma vSEq {r:R} (hr:0≤ r):vo xS.1 r=t1 r*(∫ s in (0:R)..r,No xS.1 s) - r/2*ep r * ∫ s in Ioi r,em s*(Mo xS.1 s+g s*No xS.1 s):=by
 have hfix:(F xS).1 ⟨r,hr⟩ = xS.1 ⟨r,hr⟩:=congrFun (congrArg DFunLike.coe (congrArg Subtype.val FxS)) ⟨r,hr⟩;have h1:Ft xS.1 r=tn xS.1 r:=by
   have:=congrArg (fun p:R × R × R=>p.2.2) hfix
   simpa [F,FSt,tn,cl,max_eq_left hr] using this
 unfold vo Ft at *
 rw [← h1]
 generalize t1 r*(∫ s in (0:R)..r,No xS.1 s) -
     r/2*ep r * ∫ s in Ioi r,em s*(Mo xS.1 s+g s*No xS.1 s)=I
 field_simp [nG atP,show 1+r^2≠ 0 by positivity]
def qS (r:R):R:=qo xS.1 r
def PS (r:R):R:=Po xS.1 r
def uS (r:R):R:=uo xS.1 r
def US (r:R):R:=Uo xS.1 r
def vS (r:R):R:=vo xS.1 r
def TS (r:R):R:=To xS.1 r
def RuS (r:R):R:=Ru xS.1 r
def UpS (r:R):R:=Up xS.1 r
def ES (r:R):R:=Eo xS.1 r
def MS (r:R):R:=Mo xS.1 r
def NS (r:R):R:=No xS.1 r
def J1S (r:R):R:=∫ s in (0:R)..r,NS s
def J2S (r:R):R:=∫ s in Ioi r,em s*(MS s+g s*NS s)
def TpS (r:R):R :=
 cT*eps^2*(r/2*t1 r - g r/2)+(r/2*t1 r - g r/2)*J1S r -
   (1/2+r^2/4)*ep r*J2S r+r/2*MS r+NS r
lemma iERu:IntegrableOn (fun s=>em s*RuS s) (Ioi 0) :=
 (eTail1 (r:=0) le_rfl (lL RuwP) (cRuOf xS.1)
   (fun _ hs=>RuLe xS.2 hs)).1
lemma hduS {r:R} (hr:0 < r):HasDerivAt uS (r/2*uS r+RuS r) r:=by
 have hI:HasDerivAt (fun x=>∫ s in Ioi x,em s*RuS s)
     (-(em r*RuS r)) r :=
   dIntI iERu
     (cEm.continuousOn.mul
       ((cRuOf xS.1).mono IoiC)) hr
 have hexp:HasDerivAt (fun x=>ep x) (ep r*(r/2)) r :=
   (((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)).exp
 have hmul:=(hexp.fun_mul hI).neg;have hcongr:uS =ᶠ[𝓝 r] (fun x=>-(ep x * ∫ s in Ioi x,em s*RuS s)):=by
   filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
   exact uSEq (lL hx)
 refine (hmul.congr_of_eventuallyEq hcongr).congr_deriv ?_
 have hu:=uSEq (lL hr);have hc0:ep r*em r=1:=by
   rw [← exp_add]
   have h0:r^2/4 + -(r^2/4)=0:=by ring
   rw [h0,exp_zero]
 change -(ep r*(r/2)*(∫ s in Ioi r,em s*RuS s) +
     ep r * -(em r*RuS r))=r/2*uS r+RuS r
 rw [show uS r = -(ep r * ∫ s in Ioi r,em s*RuS s) from hu]
 linear_combination RuS r*hc0
lemma hdUS {r:R} (hr:0 < r):HasDerivAt US (UpS r) r:=by
 have h:=((dgP hr).const_mul eps).fun_add (hduS hr)
 refine h.congr_deriv ?_
 unfold UpS uS RuS
 rw [UpD]
 unfold t1;ring
lemma hdqS {r:R} (hr:0 < r):HasDerivAt qS (-(UpS r/(r/2+US r))) r:=by
 have hI:HasDerivAt (fun x=>∫ s in Ioi x,UpS s/(s/2+US s))
     (-(UpS r/(r/2+US r))) r :=
   dIntI (iQInt xS.2)
     (((cUpOf xS.1).div ((cId.div_const 2).add (cUOf xS.1))
       (fun s hs=>nG (hUPos xS.2 hs))).mono IoiC) hr
 refine hI.congr_of_eventuallyEq ?_
 filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
 exact qSEq (lL hx)
lemma hdPS {r:R} (hr:0 < r):HasDerivAt PS (-(PS r*UpS r/(r/2+US r))) r:=by
 refine ((hdqS hr).exp).congr_deriv ?_
 unfold PS Po qS;ring
lemma hdJ1 {r:R} (hr:0 < r):HasDerivAt J1S (NS r) r :=
 dInt0 (iNOf xS.2)
   ((cNOf xS.1).mono IoiC) hr
lemma hdJ2 {r:R} (hr:0 < r):HasDerivAt J2S (-(em r*(MS r+g r*NS r))) r :=
 dIntI (iMNT xS.2)
   ((cEm.continuousOn.mul
     ((cMOf xS.1).add (cg.mul (cNOf xS.1)))).mono IoiC) hr
lemma hdTS {r:R} (hr:0 < r):HasDerivAt TS (TpS r) r:=by
 have h1:=(dt1P hr).const_mul (cT*eps^2);have h2:=(dt1P hr).fun_mul (hdJ1 hr);have hexp:HasDerivAt (fun x=>ep x) (ep r*(r/2)) r :=
   (((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)).exp
 have h3a:HasDerivAt (fun x=>x/2*ep x) ((1/2+r^2/4)*ep r) r:=by
   have hx:HasDerivAt (fun x:R=>x/2) (1/2) r:=by simpa using (hasDerivAt_id r).div_const 2
   refine (hx.fun_mul hexp).congr_deriv ?_;ring
 have h3:=h3a.fun_mul (hdJ2 hr);have hcomb:=(h1.fun_add h2).fun_sub h3;have hcongr:TS =ᶠ[𝓝 r] (fun x=>cT*eps^2*t1 x+t1 x*J1S x - x/2*ep x*J2S x):=by
   filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
   unfold TS To
   rw [vSEq (lL hx)]
   unfold J1S J2S MS NS;ring
 refine (hcomb.congr_of_eventuallyEq hcongr).congr_deriv ?_
 have hc0:ep r*em r=1:=by
   rw [← exp_add]
   have h0:r^2/4 + -(r^2/4)=0:=by ring
   rw [h0,exp_zero]
 have hθg:t1 r+r/2*g r=1:=by unfold t1;ring
 unfold TpS
 linear_combination (r/2*MS r+r/2*g r*NS r)*hc0+NS r*hθg
lemma cd1 {f f':R→R} (hd:∀ {r},0 < r→HasDerivAt f (f' r) r) (hc:ContinuousOn f' (Ioi 0)):ContDiffOn R 1 f (Ioi 0):=by
 rw [show (1:WithTop ℕ∞)=0+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,contDiffOn_zero]
 refine ⟨fun r hr=>(hd hr).differentiableAt.differentiableWithinAt,fun h=>by simp at h, ?_⟩
 exact hc.congr (fun r hr=>(hd hr).deriv)
lemma cdP:ContDiffOn R 1 PS (Ioi 0) :=
 cd1 hdPS
   ((((cPOf xS.1).mul (cUpOf xS.1)).div
     ((cId.div_const 2).add (cUOf xS.1))
     (fun _ hs=>nG (hUPos xS.2 hs))).neg.mono IoiC)
lemma cdU1:ContDiffOn R 1 US (Ioi 0) :=
 cd1 hdUS ((cUpOf xS.1).mono IoiC)
lemma cdT1:ContDiffOn R 1 TS (Ioi 0):=by
 refine cd1 hdTS ?_
 have hθp:ContinuousOn (fun r=>r/2*t1 r - g r/2) (Ioi 0) :=
   (((cId.div_const 2).mul ct1).sub (cg.div_const 2)).mono IoiC
 have hJ1:ContinuousOn J1S (Ioi 0) :=
   (cInt0 (iNOf xS.2)).mono IoiC
 have hJ2:ContinuousOn J2S (Ioi 0) :=
   (cIntI (iMNT xS.2)).mono IoiC
 unfold TpS
 refine ((((cC.mul hθp).add (hθp.mul hJ1)).sub
   ((((cC.add ((continuous_pow 2).continuousOn.div_const 4)).mul
     cEp.continuousOn).mul hJ2))).add
   ((cId.div_const 2).mul ((cMOf xS.1).mono IoiC))).add
   ((cNOf xS.1).mono IoiC)
lemma cdUp:ContDiffOn R 1 UpS (Ioi 0):=by
 unfold UpS Up
 exact (((((contDiffOn_id.div_const 2).mul cdP).mul cdU1).add
   (cdP.mul (cdU1.pow 2))).add
   (cdP.mul cdT1)).sub contDiffOn_const
lemma cdU:ContDiffOn R 2 US (Ioi 0):=by
 rw [show (2:WithTop ℕ∞)=1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
 refine ⟨fun r hr=>(hdUS hr).differentiableAt.differentiableWithinAt,fun h=>by simp at h, ?_⟩
 exact cdUp.congr (fun r hr=>(hdUS hr).deriv)
lemma cdM:ContDiffOn R 1 MS (Ioi 0):=by
 unfold MS Mo Eo
 exact (cdP.mul (((cdU1.pow 2).div_const 2).add cdT1)).sub
   cdT1
lemma cdN:ContDiffOn R 1 NS (Ioi 0):=by
 unfold NS No Eo
 exact ((cdU1.mul cdP).mul
   ((((cdU1.pow 2).div_const 2).add cdT1).add cdT1)).sub
   (cdU1.mul cdUp)
lemma cdg:ContDiffOn R 1 g (Ioi 0) :=
 cd1 dgP
   (((cId.div_const 2).mul cg).sub cC |>.mono IoiC)
lemma cdt1:ContDiffOn R 1 t1 (Ioi 0) :=
 cd1 dt1P
   ((((cId.div_const 2).mul ct1).sub (cg.div_const 2)).mono IoiC)
lemma cdT:ContDiffOn R 2 TS (Ioi 0):=by
 rw [show (2:WithTop ℕ∞)=1+1 by rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
 refine ⟨fun r hr=>(hdTS hr).differentiableAt.differentiableWithinAt,fun h=>by simp at h, ?_⟩
 have hθp:ContDiffOn R 1 (fun r=>r/2*t1 r - g r/2) (Ioi 0) :=
   ((contDiffOn_id.div_const 2).mul cdt1).sub (cdg.div_const 2)
 have hJ1:ContDiffOn R 1 J1S (Ioi 0) :=
   cd1 hdJ1 ((cNOf xS.1).mono IoiC)
 have hJ2:ContDiffOn R 1 J2S (Ioi 0) :=
   cd1 hdJ2
     ((cEm.continuousOn.mul
       ((cMOf xS.1).add (cg.mul (cNOf xS.1)))).neg.mono IoiC)
 have hexp:ContDiffOn R 1 (fun r:R=>ep r) (Ioi 0) :=
   (contDiff_exp.comp ((contDiff_id.pow 2).div_const 4)).contDiffOn
 have hΘp:ContDiffOn R 1 TpS (Ioi 0):=by
   unfold TpS
   exact ((((contDiffOn_const.mul hθp).add (hθp.mul hJ1)).sub
     (((contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 4)).mul hexp).mul hJ2)).add
     ((contDiffOn_id.div_const 2).mul cdM)).add cdN
 exact hΘp.congr (fun r hr=>(hdTS hr).deriv)
lemma solS:OMA.S_arxiv_1911_00339.SolvesBackwardSelfSimilarODE p1 PS US TS:=by
 intro r hr
 have hd1:(p1.d:R) - 1=0:=by unfold p1;norm_num
 have hvisc:2*p1.μ + p1.lam=1:=by unfold p1;norm_num
 have h2mu:2*p1.μ = 1:=by unfold p1;norm_num
 have hlam:p1.lam=0:=rfl;have hR:p1.R=1:=rfl;have hCV:p1.C_V=1:=rfl;have hκ:p1.κ = 1:=rfl;have hdP:=hdPS hr;have hdU:=hdUS hr;have hdΘ:=hdTS hr;have dfP:DifferentiableAt R PS r:=hdP.differentiableAt;have dfU:DifferentiableAt R US r:=hdU.differentiableAt;have dfT:DifferentiableAt R TS r:=hdΘ.differentiableAt;have dfM:DifferentiableAt R MS r :=
   (cdM.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
 have dfN:DifferentiableAt R NS r :=
   (cdN.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
 have dfUp:DifferentiableAt R UpS r :=
   (cdUp.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
 have heq1:(1/2:R)*r*deriv PS r+deriv PS r*US r +
     PS r*(deriv US r+0/r*US r)=0:=by
   rw [hdP.deriv,hdU.deriv]
   have hden:r/2+US r≠ 0:=nG (hUPos xS.2 (lL hr))
   calc (1/2:R)*r * -(PS r*UpS r/(r/2+US r)) +
         -(PS r*UpS r/(r/2+US r))*US r+PS r*(UpS r+0/r*US r)
       = -(PS r*UpS r/(r/2+US r)*(r/2+US r))+PS r*UpS r:=by ring
     _ = -(PS r*UpS r)+PS r*UpS r:=by rw [div_mul_cancel₀ _ hden]
     _=0:=by ring
 have hU_ev:deriv US =ᶠ[𝓝 r] UpS:=by
   filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
   exact (hdUS hx).deriv
 have hdPU:HasDerivAt (fun s=>PS s*US s) (deriv (fun s=>PS s*US s) r) r :=
   (dfP.mul dfU).hasDerivAt
 have hdPU2:HasDerivAt (fun s=>PS s*US s^2) (deriv (fun s=>PS s*US s^2) r) r :=
   (dfP.mul (dfU.pow 2)).hasDerivAt
 have hdPΘ:HasDerivAt (fun s=>PS s*1*TS s) (deriv (fun s=>PS s*1*TS s) r) r :=
   ((dfP.mul_const 1).mul dfT).hasDerivAt
 have hdUp_val:HasDerivAt UpS
     ((1/2:R)*(PS r*US r)+(r/2)*deriv (fun s=>PS s*US s) r +
       deriv (fun s=>PS s*US s^2) r+deriv (fun s=>PS s*1*TS s) r) r:=by
   have hx:HasDerivAt (fun s:R=>s/2) (1/2) r:=by simpa using (hasDerivAt_id r).div_const 2
   have hsum:=(((hx.fun_mul hdPU).fun_add hdPU2).fun_add hdPΘ).sub_const eps
   refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s=>?_)
   unfold UpS Up PS US TS;ring
 have hU'':deriv (deriv US) r =
     (1/2:R)*PS r*US r+(1/2)*r*deriv (fun s=>PS s*US s) r +
     deriv (fun s=>PS s*US s^2) r+deriv (fun s=>PS s*1*TS s) r:=by
   have:=(hdUp_val.congr_of_eventuallyEq hU_ev).deriv
   linarith
 have hΘ_ev:deriv TS =ᶠ[𝓝 r] TpS:=by
   filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
   exact (hdTS hx).deriv
 have hdΘp:HasDerivAt TpS
     (r/2*TpS r+TS r+MS r+r/2*deriv MS r+deriv NS r) r:=by
   have h1:=(dt1pP hr).const_mul (cT*eps^2);have h2:=(dt1pP hr).fun_mul (hdJ1 hr);have hexp:HasDerivAt (fun x=>ep x) (ep r*(r/2)) r :=
     (((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)).exp
   have hpoly:HasDerivAt (fun x:R=>1/2+x^2/4) (r/2) r:=by
     have hp:HasDerivAt (fun x:R=>x^2/4) (r/2) r:=((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
     simpa using hp.const_add (1/2:R)
   have h3a:HasDerivAt (fun x=>(1/2+x^2/4)*ep x)
       ((3*r/4+r^3/8)*ep r) r:=by
     refine (hpoly.fun_mul hexp).congr_deriv ?_;ring
   have h3:=h3a.fun_mul (hdJ2 hr);have h4:=(by simpa using (hasDerivAt_id r).div_const 2:HasDerivAt (fun x:R=>x/2) (1/2) r).fun_mul
     dfM.hasDerivAt
   have h5:=dfN.hasDerivAt;have hcomb:=(((h1.fun_add h2).fun_sub h3).fun_add h4).fun_add h5
   refine hcomb.congr_deriv ?_
   have hc0:ep r*em r=1:=by
     rw [← exp_add]
     have h0:r^2/4 + -(r^2/4)=0:=by ring
     rw [h0,exp_zero]
   have hΘeq:TS r=cT*eps^2*t1 r+t1 r*J1S r - r/2*ep r*J2S r:=by unfold TS To;rw [vSEq (lL hr)];unfold J1S J2S MS NS;ring
   have hθg:t1 r=1 - r/2*g r:=rfl
   unfold TpS
   linear_combination -hΘeq+((1/2+r^2/4)*MS r+(1/2+r^2/4)*g r*NS r)*hc0 +
     (r/2*NS r)*hθg
 have hΘ'':deriv (deriv TS) r =
     r/2*deriv TS r+TS r+MS r+r/2*deriv MS r+deriv NS r:=by
   rw [(hdΘp.congr_of_eventuallyEq hΘ_ev).deriv,hdΘ.deriv]
 have hPEd:deriv (fun s=>PS s*(US s^2/2+TS s)) r =
     deriv MS r+deriv TS r:=by
   have h1:HasDerivAt (fun s=>MS s+TS s) (deriv MS r+deriv TS r) r :=
     dfM.hasDerivAt.fun_add dfT.hasDerivAt
   have h2:(fun s=>PS s*(US s^2/2+TS s))=(fun s=>MS s+TS s):=by ext s;unfold MS Mo Eo PS US TS;ring
   rw [h2];exact h1.deriv
 have hFld:deriv (fun s=>US s*PS s*(US s^2/2+TS s) +
     US s*PS s*1*TS s) r =
     deriv NS r+deriv US r^2+deriv (deriv US) r*US r:=by
   have hdUU':HasDerivAt (fun s=>US s*UpS s)
       (deriv US r*UpS r+US r*deriv UpS r) r:=by
     simpa [hdU.deriv] using dfU.hasDerivAt.fun_mul dfUp.hasDerivAt
   have h1:=dfN.hasDerivAt.fun_add hdUU';have h2:(fun s=>US s*PS s*(US s^2/2+TS s)+US s*PS s*1*TS s) =
       (fun s=>NS s+US s*UpS s):=by
     ext s;unfold NS No Eo PS US TS UpS;ring
   rw [h2,h1.deriv,hdU.deriv]
   have hUp_eq:deriv UpS r=deriv (deriv US) r:=(hU_ev.deriv_eq).symm
   rw [hUp_eq];ring
 have hPEv:PS r*(US r^2/2+TS r)=MS r+TS r:=by unfold MS Mo Eo PS US TS;ring
 dsimp only
 rw [hd1,hvisc,h2mu,hlam,hR,hCV,hκ]
 refine ⟨heq1, ?_, ?_⟩
 · simp only [zero_div,zero_mul,add_zero,sub_zero,one_mul]
   linarith [hU'']
 · simp only [zero_div,zero_mul,add_zero,sub_zero,one_mul]
   rw [hPEd,hFld,hPEv]
   linarith [hΘ'']
lemma admS:OMA.S_arxiv_1911_00339.AdmissibleProfile PS US TS:=by
 refine ⟨fun r hr=>⟨lL (PPo xS.1 r),lL (TPo xS.2 (lL hr))⟩,
   cdP,cdU,cdT, ?_, ?_, ?_, ?_, ?_⟩
 · refine ⟨2,fun r hr=>?_⟩
   unfold PS;rw [aP (PPo xS.1 r)];exact PLe2 xS.2 (lL hr)
 · refine ⟨Uw,fun r hr=>lT (ULe xS.2 (lL hr))
     (div_le_self (lL UwP) (by linarith))⟩
 · refine ⟨Upw,fun r hr=>?_⟩
   rw [(hdUS hr).deriv]
   exact lT (UpLe xS.2 (lL hr)) (div_le_self (lL UpwP) (by linarith))
 · refine ⟨Tw,fun r hr=>lT (TLe xS.2 (lL hr))
     (div_le_self (lL TwP) (by nlinarith))⟩
 · have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
   have hMw:0≤ Mw:=by unfold Mw;have:=UwP;have:=TwP;have:=aqP;positivity
   refine ⟨2*cT*eps^2+2*Nw+(Mw+2*Nw)+Mw+Nw,fun r hr=>?_⟩
   rw [(hdTS hr).deriv]
   have hr0:0≤ r:=lL hr;have htpb:|r/2*t1 r - g r/2| ≤ 2:=by
     have ha:|r/2*t1 r| ≤ 1:=by
       rw [aN (mul_nonneg (by linarith) (lL (t1P hr0)))]
       calc r/2*t1 r≤ r/2*(2/(1+r^2)):=by gcongr;exact t1Up2 hr0
         _=r/(1+r^2):=by ring
         _≤ 1:=by rw [div_le_one (by positivity)];nlinarith [sq_nonneg (r - 1)]
     have hb:|g r/2| ≤ 1:=by rw [aP (div_pos (gP hr0) (by norm_num))];linarith [g2 hr0]
     exact lT (abs_sub _ _) (by linarith)
   have hJ1b:|J1S r| ≤ Nw:=NIntLe xS.2 hr0;have hJ2b:|(1/2+r^2/4)*ep r*J2S r| ≤ Mw+2*Nw:=by
     have hMNb:∀ s≥ 0, |MS s+g s*NS s| ≤ (Mw+2*Nw)/(1+s^2):=fun s hs=>by
       have hM:|MS s| ≤ Mw/(1+s^2):=MLe xS.2 hs;have hN:|NS s| ≤ Nw/(1+s)^2:=NLe xS.2 hs;have hgN:|g s*NS s| ≤ 2*Nw/(1+s^2):=by
         rw [abs_mul,aP (gP hs)]
         calc g s * |NS s| ≤ 2*(Nw/(1+s)^2):=by gcongr;exact g2 hs
           _=2*Nw/(1+s)^2:=by ring
           _≤ 2*Nw/(1+s^2):=by gcongr;nlinarith
       calc _≤ |MS s| + |g s*NS s|:=aA _ _
         _≤ Mw/(1+s^2)+2*Nw/(1+s^2):=aL hM hgN
         _=(Mw+2*Nw)/(1+s^2):=by ring
     have hJ2:|J2S r| ≤ ((Mw+2*Nw)/(1+r^2)) * ∫ s in Ioi r,em s:=by
       unfold J2S
       calc |∫ s in Ioi r,em s*(MS s+g s*NS s)|
           ≤ ∫ s in Ioi r, |em s*(MS s+g s*NS s)|:=aI
         _≤ ∫ s in Ioi r,((Mw+2*Nw)/(1+r^2))*em s:=by
             refine sM ((iMNT xS.2).mono_set (Ioi_subset_Ioi hr0)).abs
               ((iExpI r).const_mul _) mIoi ?_
             intro s hs
             have hsr:r < s:=hs
             rw [abs_mul,aP (ePs _)]
             have hle:|MS s+g s*NS s| ≤ (Mw+2*Nw)/(1+r^2) :=
               lT (hMNb s (lT hr0 (lL hsr)))
                 (div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith))
             calc em s * |MS s+g s*NS s|
                 ≤ em s*((Mw+2*Nw)/(1+r^2)):=by gcongr
               _=((Mw+2*Nw)/(1+r^2))*em s:=mul_comm _ _
         _=((Mw+2*Nw)/(1+r^2)) * ∫ s in Ioi r,em s:=integral_const_mul _ _
     rw [abs_mul,abs_mul,aP (by positivity:0 < 1/2+r^2/4),aP (ePs _)]
     calc (1/2+r^2/4)*ep r * |J2S r|
         ≤ (1/2+r^2/4)*ep r*(((Mw+2*Nw)/(1+r^2)) * ∫ s in Ioi r,em s):=by gcongr
       _=((1/2+r^2/4)/(1+r^2))*g r*(Mw+2*Nw):=by unfold g;ring
       _≤ (1/2)*2*(Mw+2*Nw):=by
           have h1:(1/2+r^2/4)/(1+r^2)≤ 1/2:=by rw [div_le_iff₀ (by positivity)];nlinarith
           have h2:(1/2+r^2/4)/(1+r^2)*g r≤ (1/2)*2 :=
             mul_le_mul h1 (g2 hr0) (lL (gP hr0)) (by norm_num)
           exact mLr h2 (by linarith)
       _=Mw+2*Nw:=by ring
   have hM_bd:|r/2*MS r| ≤ Mw:=by
     rw [abs_mul,aN (by linarith:0≤ r/2)]
     calc r/2 * |MS r| ≤ r/2*(Mw/(1+r^2)):=by gcongr;exact MLe xS.2 hr0
       _=(r/(2*(1+r^2)))*Mw:=by field_simp [show 1+r^2≠ 0 by positivity]
       _≤ 1*Mw:=by gcongr;rw [div_le_one (by positivity)];nlinarith [sq_nonneg (r - 1)]
       _=Mw:=one_mul _
   have hN_bd:|NS r| ≤ Nw:=lT (NLe xS.2 hr0) (div_le_self hNw (by nlinarith));have hc_bd:|cT*eps^2*(r/2*t1 r - g r/2)| ≤ 2*cT*eps^2:=by
     rw [abs_mul,aP (by unfold cT;have:=eP;positivity)]
     calc _≤ cT*eps^2*2:=by
           gcongr;unfold cT;have:=eP;positivity
       _=2*cT*eps^2:=by ring
   have hJ1_mul:|(r/2*t1 r - g r/2)*J1S r| ≤ 2*Nw:=by rw [abs_mul];exact mul_le_mul htpb hJ1b (abs_nonneg _) (by norm_num)
   unfold TpS
   have htri:=aA (cT*eps^2*(r/2*t1 r - g r/2)+(r/2*t1 r - g r/2)*J1S r -
       (1/2+r^2/4)*ep r*J2S r+r/2*MS r) (NS r)
   have htri2:=aA (cT*eps^2*(r/2*t1 r - g r/2)+(r/2*t1 r - g r/2)*J1S r -
       (1/2+r^2/4)*ep r*J2S r) (r/2*MS r)
   have htri3:=abs_sub (cT*eps^2*(r/2*t1 r - g r/2)+(r/2*t1 r - g r/2)*J1S r)
       ((1/2+r^2/4)*ep r*J2S r)
   have htri4:=aA (cT*eps^2*(r/2*t1 r - g r/2)) ((r/2*t1 r - g r/2)*J1S r)
   linarith
lemma decS:OMA.S_arxiv_1911_00339.HasSelfSimilarDecay PS US TS:=by
 have hq_lim:Tendsto qS atTop (𝓝 0):=by
   refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=aq)).div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id))
   filter_upwards [evGe (0:R)] with r hr
   rw [norm_eq_abs];exact qLe xS.2 hr
 have hP_lim:Tendsto PS atTop (𝓝 1):=by
   have h:=(Real.continuous_exp.continuousAt.tendsto.comp hq_lim)
   rw [exp_zero] at h
   exact h
 have hu_lim:Tendsto (fun r=>r*uS r) atTop (𝓝 0):=by
   refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x:=au).div_atTop tendsto_id)
   filter_upwards [eventually_gt_atTop (0:R)] with r hr
   rw [norm_eq_abs,abs_mul,aP hr]
   calc r * |uS r| ≤ r*(au/(1+r^2)):=by gcongr;exact uLe xS.2
     _≤ au/r:=by
         rw [mul_div_assoc',div_le_div_iff₀ (by positivity) hr]
         have:=lL auP;nlinarith
 have hU_lim:Tendsto (fun r=>r*US r) atTop (𝓝 (2*eps)):=by
   have h1:(fun r=>r*US r)=(fun r=>eps*(r*g r)+r*uS r):=by ext r;unfold US Uo uS;ring
   rw [h1]
   simpa [mul_comm] using (tMg.const_mul eps).add hu_lim
 refine ⟨1,2*eps,2*cT*eps^2+2*(∫ s in Ioi (0:R),NS s) - 2*eps^2,hP_lim,hU_lim, ?_⟩
 have hJ1L:Tendsto J1S atTop (𝓝 (∫ s in Ioi (0:R),NS s)) :=
   intervalIntegral_tendsto_integral_Ioi 0 (iNOf xS.2) tendsto_id
 have hrL:Tendsto (fun s:R=>s^2*(MS s+g s*NS s) - 2*eps^2) atTop (𝓝 0):=by
   have h1:Tendsto (fun s:R=>PS s*(s*US s)^2/2) atTop (𝓝 (1*(2*eps)^2/2)) :=
     (hP_lim.mul (hU_lim.pow 2)).div_const 2
   have h2:Tendsto (fun s:R=>(PS s - 1)*(s^2*TS s)) atTop (𝓝 0):=by
     refine squeeze_zero_norm' ?_ (by simpa using ((hP_lim.sub (tendsto_const_nhds (x:=(1:R)))).norm).mul_const Tw)
     filter_upwards [evGe (0:R)] with s hs
     rw [norm_eq_abs,abs_mul]
     have hT:|s^2*TS s| ≤ Tw:=by
       rw [abs_mul,aN (sq_nonneg s)]
       calc s^2 * |TS s| ≤ s^2*(Tw/(1+s^2)):=by gcongr;exact TLe xS.2 hs
         _=(s^2/(1+s^2))*Tw:=by ring
         _≤ 1*Tw:=by gcongr;exact lL TwP;rw [div_le_one (by positivity)];linarith
         _=Tw:=one_mul _
     exact mLl hT (abs_nonneg _)
   have h3:Tendsto (fun s:R=>s^2*g s*NS s) atTop (𝓝 0):=by
     have hNw:0≤ Nw:=by unfold Nw;have:=UwP;have:=TwP;have:=UpwP;positivity
     refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x:=2*Nw).div_atTop tendsto_id)
     filter_upwards [eventually_gt_atTop (0:R)] with s hs
     rw [norm_eq_abs,abs_mul,abs_mul,aN (sq_nonneg s),aP (gP (lL hs))]
     calc _ = s*(s*g s) * |NS s|:=by ring
       _≤ s*2*(Nw/(1+s)^2):=by gcongr;exact mg2 (lL hs);exact NLe xS.2 (lL hs)
       _≤ 2*Nw/s:=by rw [mul_div_assoc',div_le_div_iff₀ (by positivity) hs];nlinarith
   have heq:(fun s:R=>s^2*(MS s+g s*NS s) - 2*eps^2) =
       (fun s:R=>(PS s*(s*US s)^2/2 - 2*eps^2) +
         (PS s - 1)*(s^2*TS s)+s^2*g s*NS s):=by
     ext s;unfold MS;rw [MD];unfold PS US TS;ring
   rw [heq]
   have h1':Tendsto (fun s:R=>PS s*(s*US s)^2/2 - 2*eps^2) atTop (𝓝 0):=by convert h1.sub (tendsto_const_nhds (x:=2*eps^2)) using 1;ring
   simpa using (h1'.add h2).add h3
 have htL:Tendsto (fun r:R=>(1/2:R)*r^3*ep r*J2S r) atTop (𝓝 (2*eps^2)):=by
   have hdL:Tendsto (fun r:R=>(1/2:R)*r^3*ep r*J2S r - eps^2*(r^2*t1 r))
       atTop (𝓝 0):=by
     rw [Metric.tendsto_atTop]
     intro η hη
     obtain ⟨B,hB⟩:=(Metric.tendsto_atTop.mp hrL) η hη
     refine ⟨max B 1,fun r hr=>?_⟩
     have hr1:1≤ r:=lT (le_max_right B 1) hr;have hrpos:0 < r:=by linarith
     have hii:=iEmSq hrpos;have hrew:(1/2:R)*r^3*ep r*J2S r - eps^2*(r^2*t1 r) =
         (1/2:R)*r^3*ep r *
           ∫ s in Ioi r,(em s*(MS s+g s*NS s) -
             2*eps^2*(em s/s^2)):=by
       unfold J2S MS NS
       rw [integral_sub ((iMNT xS.2).mono_set (Ioi_subset_Ioi (lL hrpos)))
           (hii.const_mul (2*eps^2)),integral_const_mul,t1Eq hrpos]
       ring
     rw [dist_eq,sub_zero,hrew,abs_mul,aP (by positivity)]
     have hIbd:|∫ s in Ioi r,(em s*(MS s+g s*NS s) -
           2*eps^2*(em s/s^2))| ≤
         η * ∫ s in Ioi r,em s/s^2:=by
          calc _≤ ∫ s in Ioi r, |em s*(MS s+g s*NS s) -
             2*eps^2*(em s/s^2)|:=aI
         _≤ ∫ s in Ioi r, η * (em s/s^2):=by
             refine sM
               (((iMNT xS.2).mono_set (Ioi_subset_Ioi (lL hrpos))).sub
                 (hii.const_mul (2*eps^2))).abs
               (hii.const_mul η) mIoi ?_
             intro s hs
             have hsr:r < s:=hs;have hspos:0 < s:=lt_trans hrpos hsr;have hsR:B≤ s:=lT (le_max_left B 1) (lT hr (lL hsr));have hηs:|s^2*(MS s+g s*NS s) - 2*eps^2| < η:=by simpa [dist_eq] using hB s hsR
             have hfac:em s*(MS s+g s*NS s) - 2*eps^2*(em s/s^2) =
                 (s^2*(MS s+g s*NS s) - 2*eps^2)*(em s/s^2):=by
               field_simp [nG hspos]
             rw [hfac,abs_mul,aP (div_pos (ePs _) (pow_pos hspos 2))]
             exact mLr (lL hηs) (div_nonneg (eNn _) (sq_nonneg s))
         _ = η * ∫ s in Ioi r,em s/s^2:=integral_const_mul _ _
     calc (1/2:R)*r^3*ep r *
           |∫ s in Ioi r,(em s*(MS s+g s*NS s) -
             2*eps^2*(em s/s^2))|
         ≤ (1/2:R)*r^3*ep r*(η * ∫ s in Ioi r,em s/s^2):=by gcongr
       _=(1/2:R) * η * (r^2*t1 r):=by rw [t1Eq hrpos];ring
       _ < (1/2:R) * η * 2:=by
           have hlt:r^2*t1 r < 2:=by
             have h1:=t1Up1 (lL hrpos);have h2:r^2*(2/(r^2+2)) < 2:=by rw [mul_div_assoc',div_lt_iff₀ (by positivity)];linarith
             calc r^2*t1 r≤ r^2*(2/(r^2+2)):=by gcongr
               _ < 2:=h2
           gcongr
       _ = η:=by ring
   have hmL:Tendsto (fun r:R=>eps^2*(r^2*t1 r)) atTop (𝓝 (2*eps^2)):=by convert tSt1.const_mul (eps^2) using 1;ring
   simpa using hdL.add hmL
 have heq:(fun r=>r^2*TS r) =ᶠ[atTop]
     (fun r=>cT*eps^2*(r^2*t1 r)+(r^2*t1 r)*J1S r -
       (1/2:R)*r^3*ep r*J2S r):=by
   filter_upwards [evGe (0:R)] with r hr
   unfold TS To;rw [vSEq hr];unfold J1S J2S MS NS;ring
 refine Tendsto.congr' heq.symm ?_
 have h1:Tendsto (fun r=>cT*eps^2*(r^2*t1 r)) atTop (𝓝 (2*cT*eps^2)):=by convert tSt1.const_mul (cT*eps^2) using 1;ring
 have h2:Tendsto (fun r=>(r^2*t1 r)*J1S r) atTop (𝓝 (2 * ∫ s in Ioi (0:R),NS s)) :=
   tSt1.mul hJ1L
 exact (h1.add h2).sub htL
end
end D
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_00339.main) := by
 intro hmain
 have h := hmain D.p1
   D.PS
   D.US
   D.TS
   D.admS
   D.decS
   D.solS
 have hU1 : D.US 1 = 0 := (h.1 1 one_pos).1
 have hpos : 0 < D.US 1 :=
   D.UPo D.xS.2 (by norm_num)
 linarith
