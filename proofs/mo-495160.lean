import OMAStatements.S_mo_495160

/-! Proof of the Klein–Gordon moving nodal surface approximation.
The positive background excludes all far-away zeros. A finite periodic family
of moving real wave packets puts regular nodal components near the material
samples and controls the entire spatial zero set at every time. -/



/-! Uniform coefficient mass for a finite temporal band of the periodic signal,
using Parseval for normalized circle Haar measure. -/

noncomputable section
namespace KGFourierBand
open MeasureTheory Filter Set AddCircle ContinuousMap

/-- A bounded continuous signal on any positive-period circle has total
coefficient mass at most its sup bound times the square root of the number
of retained integer frequencies. -/
theorem coefficient_mass {T : ℝ} [hT : Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (s : Finset ℤ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) :
    ∑ l ∈ s, ‖fourierCoeff f l‖ ≤ Real.sqrt s.card*C := by
  let μ := @haarAddCircle T hT
  let F := ContinuousMap.toLp (E := ℂ) 2 μ ℂ f
  have hcoe : (F : AddCircle T → ℂ) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have hL : ∫ x, ‖F x‖^2 ∂μ ≤ C^2 := by
    calc
      _ ≤ ∫ _ : AddCircle T, C^2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        filter_upwards [hcoe] with x hx
        rw [hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = _ := by simp [μ]
  have hB := sum_le_hasSum s (fun l _ => sq_nonneg _) (hasSum_sq_fourierCoeff F)
  change (∑ l ∈ s, ‖fourierCoeff F l‖^2) ≤ ∫ x, ‖F x‖^2 ∂μ at hB
  have hcoef (l : ℤ) : fourierCoeff F l = fourierCoeff f l := fourierCoeff_toLp f l
  simp_rw [hcoef] at hB
  have hsq := (sq_sum_le_card_mul_sum_sq (s := s) (f := fun l => ‖fourierCoeff f l‖)).trans
    (mul_le_mul_of_nonneg_left (hB.trans hL) (by positivity))
  have he : (Real.sqrt s.card*C)^2 = (s.card:ℝ)*C^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (s.card:ℝ)) hC]

/-- Positive quadrature in a direction parameter only multiplies the
temporal coefficient bound by the total angular mass. -/
theorem quadrature_mass {T : ℝ} [Fact (0 < T)] {I : Type*} [Fintype I]
    (f : I → C(AddCircle T, ℂ)) (w : I → ℝ) (s : Finset ℤ) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i x, ‖f i x‖ ≤ C) :
    (∑ i, ∑ l ∈ s, ‖(w i : ℂ)*fourierCoeff (f i) l‖) ≤ (∑ i, w i)*(Real.sqrt s.card*C) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (coefficient_mass (f i) s hC (hf i)) (hw i)


abbrev period : ℝ := 2*Real.pi
local instance period_pos : Fact (0 < period) := ⟨by dsimp [period]; positivity⟩

/-- The circle coefficient of a differentiated signal. The period is 2π,
so each derivative contributes precisely iℓ. -/
theorem coefficient_derivative (f h : C(AddCircle period, ℂ)) (l : ℤ)
    (hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => f r) (h s) s) :
    fourierCoeff h l = (l:ℂ)*Complex.I*fourierCoeff f l := by
  let d := (l:ℂ)*Complex.I
  let z (s : ℝ) : ℂ := @fourier period (-l) s
  have he (s : ℝ) : z s = Complex.exp ((s:ℂ)*(-d)) := by
    rw [show z s = _ from fourier_coe_apply]
    congr 1
    simp only [period,Complex.ofReal_mul,Complex.ofReal_ofNat,Int.cast_neg,d]
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  have hz (s : ℝ) : HasDerivAt z ((-d)*z s) s := by
    have hh := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (-d)).cexp
    rw [funext he]
    convert hh using 1 <;> simp [mul_comm]
  have hzcont : Continuous z := continuous_iff_continuousAt.mpr (fun s => (hz s).continuousAt)
  have hhcont : Continuous (fun s : ℝ => h (s : AddCircle period)) := h.continuous.comp (AddCircle.continuous_mk' _)
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := period)
    (fun s _ => hz s) (fun s _ => hd s)
    ((continuous_const.mul hzcont).intervalIntegrable _ _) (hhcont.intervalIntegrable _ _)
  have hbound : z period*f (period : AddCircle period)-z 0*f (0:ℝ) = 0 := by
    change (fourier (-l) (period : AddCircle period))*f (period : AddCircle period) -
      (fourier (-l) ((0:ℝ) : AddCircle period))*f ((0:ℝ) : AddCircle period) = 0
    rw [AddCircle.coe_period,AddCircle.coe_zero,sub_self]
  rw [hbound,zero_sub] at hb
  simp_rw [mul_assoc (-d)] at hb
  rw [intervalIntegral.integral_const_mul,neg_mul,neg_neg] at hb
  rw [fourierCoeff_eq_intervalIntegral h l 0,fourierCoeff_eq_intervalIntegral f l 0]
  simp only [zero_add,smul_eq_mul]
  change (1/period) • (∫ s in 0..period, z s*h s) = d*((1/period) • ∫ s in 0..period, z s*f s)
  rw [hb]
  simp [Complex.real_smul]
  ring

/-- The qth time-derivative supremum controls every high Fourier mode,
including negative modes. All fⱼ are periodic, hence there are no endpoint
terms, and a zero frequency causes no division by zero in the bound. -/
theorem coefficient_tail (f : ℕ → C(AddCircle period, ℂ))
    (hd : ∀ j (s : ℝ), HasDerivAt (fun r : ℝ => f j r) (f (j+1) s) s)
    (q : ℕ) (l : ℤ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖f q x‖ ≤ M) :
    |(l:ℝ)|^q * ‖fourierCoeff (f 0) l‖ ≤ M := by
  have h (j : ℕ) : fourierCoeff (f j) l = ((l:ℂ)*Complex.I)^j * fourierCoeff (f 0) l := by
    induction j with
    | zero => simp
    | succ n ih => rw [coefficient_derivative _ _ l (hd n),ih,pow_succ]; ring
  have hh := coefficient_mass (f q) {l} hM hbound
  simpa [h q,norm_mul,norm_pow,Complex.norm_intCast] using hh



open scoped ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth amplitude with a linear frequency parameter in its phase. -/
def carrier (a : ℝ × P → ℂ) (g : ℝ × P → ℝ) (L : ℝ) (p : P) (s : ℝ) :=
  a (s,p)*Complex.exp (((L:ℂ)*Complex.I)*(g (s,p):ℂ))

private def firstJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ × P → E) (q : ℝ × P) := fderiv ℝ b q (1,0)

private lemma smooth_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ × P → E} (h : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (firstJet b) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private lemma jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ × P → E} (h : ContDiff ℝ ∞ b) (p : P) (s : ℝ) :
    HasDerivAt (fun x => b (x,p)) (firstJet b (s,p)) s :=
  (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))

private lemma smooth_carrier {a : ℝ × P → ℂ} {g : ℝ × P → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) (L : ℝ) (p : P) : ContDiff ℝ ∞ (carrier a g L p) :=
  (ha.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg)).cexp).comp
    (contDiff_id.prodMk contDiff_const)

private lemma deriv_carrier {a : ℝ × P → ℂ} {g : ℝ × P → ℝ}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) (L : ℝ) (p : P) :
    deriv (carrier a g L p) = fun s => carrier (firstJet a) g L p s +
      ((L:ℂ)*Complex.I)*carrier (fun q => a q*((firstJet (E := ℝ) g q : ℝ) : ℂ)) g L p s := by
  funext s
  have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (jet_line hg p s)
  have hd := ((jet_line ha p s).fun_mul ((hh.const_mul ((L:ℂ)*Complex.I)).cexp)).deriv
  change deriv (carrier a g L p) s = _ at hd
  rw [hd]
  dsimp [carrier]
  ring

/-- For arbitrary order q, a smooth amplitude times exp(i L g) has a qth
time derivative bounded by C(1+|L|)^q uniformly on a compact parameter
and time set. The constant is independent of the frequency and follows
from the exact derivative recursion for the carrier. -/
theorem carrier_derivative_bound {g : ℝ × P → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : Set (ℝ × P)} (hK : IsCompact K) (q : ℕ) (a : ℝ × P → ℂ) (ha : ContDiff ℝ ∞ a) :
    ∃ C ≥ (0:ℝ), ∀ L z, z ∈ K → ‖iteratedDeriv q (carrier a g L z.2) z.1‖ ≤ C*(1+|L|)^q := by
  induction q generalizing a with
  | zero =>
    obtain ⟨C,hC⟩ := hK.bddAbove_image ha.continuous.norm.continuousOn
    refine ⟨max C 0,le_max_right _ _,fun L z hz => ?_⟩
    have h := hC (mem_image_of_mem _ hz)
    simpa [carrier,Complex.norm_exp] using h.trans (le_max_left C 0)
  | succ q ih =>
    let a₁ := firstJet a
    let a₂ (z : ℝ × P) := a z*((firstJet (E := ℝ) g z : ℝ) : ℂ)
    have h₁ : ContDiff ℝ ∞ a₁ := smooth_jet ha
    have h₂ : ContDiff ℝ ∞ a₂ := ha.mul (Complex.ofRealCLM.contDiff.comp (smooth_jet hg))
    obtain ⟨B,hB,hB'⟩ := ih a₁ h₁
    obtain ⟨C,hC,hC'⟩ := ih a₂ h₂
    refine ⟨max B C,hB.trans (le_max_left _ _),fun L z hz => ?_⟩
    have hle : (q : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hs₁ := ((smooth_carrier h₁ hg L z.2).of_le hle).contDiffAt (x := z.1)
    have hs₂ := ((smooth_carrier h₂ hg L z.2).of_le hle).contDiffAt (x := z.1)
    rw [iteratedDeriv_succ',deriv_carrier ha hg L z.2]
    change ‖iteratedDeriv q (fun s => carrier a₁ g L z.2 s+((L:ℂ)*Complex.I)*carrier a₂ g L z.2 s) z.1‖ ≤ _
    rw [iteratedDeriv_fun_add hs₁ (contDiffAt_const.mul hs₂),iteratedDeriv_const_mul _ hs₂]
    have hnorm : ‖(L:ℂ)*Complex.I‖ = |L| := by simp
    have hleft := hB' L z hz
    have hright := hC' L z hz
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ B*(1+|L|)^q + |L| * (C*(1+|L|)^q) := by
        rw [norm_mul,hnorm]
        exact add_le_add hleft (mul_le_mul_of_nonneg_left hright (abs_nonneg _))
      _ ≤ (max B C)*(1+|L|)^q + |L| * ((max B C)*(1+|L|)^q) := by gcongr <;> simp
      _ = _ := by rw [pow_succ]; ring


end KGFourierBand
end



/-! Buffered real lifts and recombination of the retarded-time signal.
The auxiliary cutoffs are smooth in ordinary C-infinity order. -/
noncomputable section
namespace KGSignal
open Set Filter Function
open scoped Topology ContDiff

private def step := Real.smoothTransition

private lemma step_range (x : ℝ) : 0 ≤ step x ∧ step x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A translate of the cardinal smooth time partition. Its support is
contained between the two neighboring grid centers. -/
def weight (h t : ℝ) := step (t/h+1) - step (t/h)

lemma weight_smooth (h : ℝ) : ContDiff ℝ ∞ (weight h) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const h).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const h))

lemma weight_nonneg (h t : ℝ) : 0 ≤ weight h t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith : t/h ≤ t/h+1))

lemma weight_le (h t : ℝ) : weight h t ≤ 1 := by
  unfold weight
  linarith [(step_range (t/h+1)).2,(step_range (t/h)).1]

lemma weight_support {h t : ℝ} (hh : 0 < h) (ht : weight h t ≠ 0) : |t| < h := by
  contrapose! ht
  rw [le_abs] at ht
  rcases ht with hpos | hneg
  · have hu : 1 ≤ t/h := (le_div_iff₀ hh).mpr (by linarith)
    simp [weight,step,Real.smoothTransition.one_of_one_le hu,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t/h+1)]
  · have hu : t/h ≤ -1 := (div_le_iff₀ hh).mpr (by linarith)
    simp [weight,step,Real.smoothTransition.zero_of_nonpos (by linarith : t/h ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t/h+1 ≤ 0)]

private def cap (h t : ℝ) := t + step ((t-h)/h)*(2*h-t)

private lemma cap_smooth (h : ℝ) : ContDiff ℝ ∞ (cap h) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)).mul
    (contDiff_const.sub contDiff_id))

private lemma cap_eq {h t : ℝ} (hh : 0 < h) (ht : t ≤ h) : cap h t = t := by
  simp [cap,step,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le)]

private lemma cap_rep {h : ℝ} (hh : 0 < h) (t : ℝ) :
    cap h t = 2*h - (1-step ((t-h)/h))*max (2*h-t) 0 := by
  by_cases ht : t ≤ 2*h
  · rw [max_eq_left (by linarith)]; unfold cap; ring
  · rw [max_eq_right (by linarith)]
    simp [cap,step,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hh).mpr (by linarith : 1*h ≤ t-h))]

private lemma cap_mono {h : ℝ} (hh : 0 < h) : Monotone (cap h) := by
  intro a b hab
  rw [cap_rep hh,cap_rep hh]
  apply sub_le_sub_left
  exact mul_le_mul (sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right hab h) hh.le)) 1)
    (max_le_max_right 0 (by linarith)) (le_max_right _ _) (sub_nonneg.mpr (step_range _).2)

private lemma cap_le {h : ℝ} (hh : 0 < h) (t : ℝ) : cap h t ≤ 2*h := by
  rw [cap_rep hh]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (step_range _).2) (le_max_right _ _))

def clip (h t : ℝ) := cap h (-cap h (-t))

lemma clip_smooth (h : ℝ) : ContDiff ℝ ∞ (clip h) :=
  (cap_smooth h).comp ((cap_smooth h).comp contDiff_id.neg).neg

lemma clip_eq {h t : ℝ} (hh : 0 < h) (ht : |t| ≤ h) : clip h t = t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  simp [clip,cap_eq hh (by linarith : -t ≤ h),cap_eq hh h₂]

lemma clip_range {h : ℝ} (hh : 0 < h) (t : ℝ) : |clip h t| ≤ 2*h := by
  apply abs_le.mpr
  refine ⟨?_,cap_le hh _⟩
  rw [←cap_eq hh (show -(2*h) ≤ h by linarith)]
  exact cap_mono hh (neg_le_neg (cap_le hh _))

lemma clip_mono {h : ℝ} (hh : 0 < h) : Monotone (clip h) :=
  fun _ _ hab => cap_mono hh (neg_le_neg (cap_mono hh (neg_le_neg hab)))

/-- Grid translates have exactly two potentially nonzero weights at any time. -/
theorem grid_partition {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∑' j : ℤ, weight h (t-(j:ℝ)*h) = 1 := by
  classical
  let b := ⌊t/h⌋
  have hb : (b:ℝ) ≤ t/h := Int.floor_le _
  have hc : t/h < (b:ℝ)+1 := Int.lt_floor_add_one _
  have hf (j : ℝ) : (t-j*h)/h = t/h-j := by field_simp
  rw [tsum_eq_sum (s := {b,b+1})]
  · rw [Finset.sum_pair (by omega : b ≠ b+1)]
    unfold weight
    simp only [Int.cast_add,Int.cast_one,hf]
    rw [show t/h-((b:ℝ)+1)+1 = t/h-b by ring]
    simp [step,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t/h-b+1),
      Real.smoothTransition.zero_of_nonpos (by linarith : t/h-((b:ℝ)+1) ≤ 0)]
  · intro j hj
    by_contra he
    have ht := abs_lt.mp (weight_support hh he)
    have h₁ : (j:ℝ)-1 < t/h := (lt_div_iff₀ hh).mpr (by linarith [ht.1])
    have h₂ : t/h < (j:ℝ)+1 := (div_lt_iff₀ hh).mpr (by linarith [ht.2])
    have h₃ : j < b+2 := by exact_mod_cast (show (j:ℝ) < (b:ℝ)+2 by linarith)
    have h₄ : b < j+1 := by exact_mod_cast (show (b:ℝ) < (j:ℝ)+1 by linarith)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    omega

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The unclipped phase has a uniform time modulus for its first derivative.
The lower bound on the active support enters only in the matching theorem. -/
structure Phase (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  g : ℝ × P → ℝ
  D : ℝ × P → ℝ
  smooth_g : ContDiff ℝ ∞ g
  smooth_D : ContDiff ℝ ∞ D
  derivative : ∀ t p, HasDerivAt (fun s => g (s,p)) (D (t,p)) t
  h : ℝ
  d : ℝ
  hpos : 0 < h
  dpos : 0 < d
  osc : ∀ a t p, |t-a| ≤ 2*h → |D (t,p)-D (a,p)| ≤ d

namespace Phase
variable (F : Phase P)

def gate (a : ℝ) (p : P) := step ((F.D (a,p)-2*F.d)/F.d)

def lift (a : ℝ) (z : ℝ × P) :=
  F.g (a,z.2) + F.d*(z.1-a) + F.gate a z.2 *
    (F.g (a+clip F.h (z.1-a),z.2)-F.g (a,z.2)-F.d*clip F.h (z.1-a))

lemma smooth_lift (a : ℝ) : ContDiff ℝ ∞ (F.lift a) := by
  have hbase : ContDiff ℝ ∞ (fun z : ℝ × P => (a,z.2)) := contDiff_const.prodMk contDiff_snd
  have hc := (clip_smooth F.h).comp (contDiff_fst.sub (contDiff_const (c := a) (E := ℝ × P)))
  unfold lift gate
  exact ((F.smooth_g.comp hbase).add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add
    ((Real.smoothTransition.contDiff.comp (((F.smooth_D.comp hbase).sub contDiff_const).div_const _)).mul
      (((F.smooth_g.comp ((contDiff_const.add hc).prodMk contDiff_snd)).sub (F.smooth_g.comp hbase)).sub
        (contDiff_const.mul hc)))

lemma lift_matches {a t : ℝ} {p : P} (hw : |t-a| ≤ F.h) (hD : 4*F.d ≤ F.D (t,p)) :
    F.lift a (t,p) = F.g (t,p) := by
  have hv := (abs_le.mp (F.osc a t p (by linarith [F.hpos]))).2
  have hgate : F.gate a p = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ F.dpos).mpr (by linarith))
  simp [lift,hgate,clip_eq F.hpos hw]

lemma lift_deriv_bound (a t : ℝ) (p : P) :
    F.d ≤ deriv (fun s => F.lift a (s,p)) t := by
  let c := clip F.h (t-a)
  let b := deriv (clip F.h) (t-a)
  have hc : HasDerivAt (fun s => clip F.h (s-a)) b t := by
    simpa [b,Function.comp_def] using (((clip_smooth F.h).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const a))
  have hc' : HasDerivAt (fun s => a+clip F.h (s-a)) b t := hc.const_add a
  have hg := (F.derivative (a+c) p).comp t hc'
  have hv := ((((hasDerivAt_id t).sub_const a).const_mul F.d).const_add (F.g (a,p))).add
    (((hg.sub_const (F.g (a,p))).sub (hc.const_mul F.d)).const_mul (F.gate a p))
  change F.d ≤ deriv _ t
  rw [show deriv (fun s => F.lift a (s,p)) t = _ from hv.deriv]
  have hb : 0 ≤ b := (clip_mono F.hpos).deriv_nonneg
  have hn : 0 ≤ F.gate a p := (step_range _).1
  by_cases he : F.gate a p = 0
  · simp [he]
  · have hi : 0 < (F.D (a,p)-2*F.d)/F.d := by
      by_contra! hh
      exact he (Real.smoothTransition.zero_of_nonpos hh)
    have hdiff := (abs_le.mp (F.osc a (a+c) p (by simpa [c] using clip_range F.hpos (t-a)))).1
    have hpos := (div_pos_iff_of_pos_right F.dpos).mp hi
    have hle : 0 ≤ F.D (a+c,p)*b-F.d*b := by nlinarith
    nlinarith [mul_nonneg hn hle]

lemma bijective_lift (a : ℝ) (p : P) : Bijective (fun t => F.lift a (t,p)) := by
  let f := fun t => F.lift a (t,p)
  have hdiff : Differentiable ℝ f := ((F.smooth_lift a).comp
    (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hs := mul_sub_le_image_sub_of_le_deriv hdiff (fun t => F.lift_deriv_bound a t p)
  refine ⟨(strictMono_of_deriv_pos (fun t => F.dpos.trans_le (F.lift_deriv_bound a t p))).injective,?_⟩
  intro y
  let R := (|y-f 0|+1)/F.d
  have hR : 0 ≤ R := div_nonneg (by positivity) F.dpos.le
  have he : F.d*R = |y-f 0|+1 := by dsimp [R]; field_simp [F.dpos.ne']
  have h₁ := hs (show -R ≤ 0 by linarith)
  have h₂ := hs hR
  have hy : y ∈ Icc (f (-R)) (f R) := by
    constructor <;> nlinarith [le_abs_self (y-f 0),neg_abs_le (y-f 0)]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hdiff.continuous.continuousOn hy
  exact ⟨x,hx⟩

def inv (a : ℝ) (z : ℝ × P) := Function.invFun (fun t => F.lift a (t,z.2)) z.1

lemma inv_lift (a t : ℝ) (p : P) : F.inv a (F.lift a (t,p),p) = t :=
  Function.leftInverse_invFun (F.bijective_lift a p).1 t

lemma lift_inv (a s : ℝ) (p : P) : F.lift a (F.inv a (s,p),p) = s :=
  Function.rightInverse_invFun (F.bijective_lift a p).2 s

private lemma time_line {f : ℝ × P → ℝ} (hf : ContDiff ℝ ∞ f) (p : P) (s : ℝ) :
    HasDerivAt (fun x => f (x,p)) (fderiv ℝ f (s,p) (1,0)) s :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))

/-- Joint smooth dependence of the inverse on signal time and direction. -/
theorem smooth_inv [CompleteSpace P] (a : ℝ) : ContDiff ℝ ∞ (F.inv a) := by
  let V (z : ℝ × P) := (F.lift a z,z.2)
  let U (z : ℝ × P) := (F.inv a z,z.2)
  have hV : ContDiff ℝ ∞ V := (F.smooth_lift a).prodMk contDiff_snd
  have hleft (z : ℝ × P) : U (V z) = z := Prod.ext (F.inv_lift a z.1 z.2) rfl
  have hright (z : ℝ × P) : V (U z) = z := Prod.ext (F.lift_inv a z.1 z.2) rfl
  suffices hU : ContDiff ℝ ∞ U from contDiff_fst.comp hU
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let z := U y
  rw [← hright y]
  let L := fderiv ℝ (F.lift a) z
  let V' := L.prod (ContinuousLinearMap.snd ℝ ℝ P)
  have hl := ((F.smooth_lift a).differentiable (by simp) z).hasFDerivAt
  have hv : HasFDerivAt V V' z := hl.prodMk (hasFDerivAt_snd)
  have he : deriv (fun t => F.lift a (t,z.2)) z.1 = L (1,0) :=
    (time_line (F.smooth_lift a) z.2 z.1).deriv
  have hn : L (1,0) ≠ 0 := ne_of_gt (he ▸ F.dpos.trans_le (F.lift_deriv_bound a z.1 z.2))
  have expand (u : ℝ) (v : P) : L (u,v) = u*L (1,0)+L (0,v) := by
    rw [show (u,v) = u • ((1:ℝ),(0:P)) + (0,v) by simp, map_add,map_smul,smul_eq_mul]
  have hi : Injective V' := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ hh
    have hvv : v = v' := congrArg Prod.snd hh
    subst v'
    have huu : L (u,v) = L (u',v) := congrArg Prod.fst hh
    rw [expand u v,expand u' v] at huu
    exact Prod.ext (mul_right_cancel₀ hn (add_right_cancel huu)) rfl
  have hs : Surjective V' := by
    rintro ⟨u,v⟩
    refine ⟨((u-L (0,v))/L (1,0),v),Prod.ext ?_ rfl⟩
    change L (_,_) = u
    rw [expand]; field_simp; ring
  let e := ContinuousLinearEquiv.ofBijective V' (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hv' : HasFDerivAt V (e : (ℝ × P) →L[ℝ] (ℝ × P)) z := by
    simpa only [e,ContinuousLinearEquiv.coe_ofBijective] using hv
  have hd := hV.contDiffAt (x := z)
  apply (hd.to_localInverse hv' (by simp)).congr_of_eventuallyEq
  exact (hd.hasStrictFDerivAt' hv' (by simp)).localInverse_unique (Eventually.of_forall hleft)

end Phase
/-- A compactly buffered periodic retarded phase. The amplitude itself is
specified separately, so all frequency-independent bounds are reusable. -/
structure PeriodicPhase (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] extends Phase P where
  N : ℕ
  Npos : 0 < N
  phase_shift : ∀ t p, g (t+N*h,p) = g (t,p)+N*h
  vel_shift : ∀ t p, D (t+N*h,p) = D (t,p)
  C : ℝ
  drift : ∀ t p, |t-g (t,p)| ≤ C

namespace PeriodicPhase
variable (F : PeriodicPhase P)
abbrev T := (F.N:ℝ)*F.h
def center (j : ℤ) := (j:ℝ)*F.h
def τ (j : ℤ) (z : ℝ × P) := F.inv (F.center j) z

lemma lift_shift (a t : ℝ) (p : P) :
    F.lift (a+F.T) (t+F.T,p) = F.lift a (t,p) + F.T := by
  simp only [Phase.lift,Phase.gate,add_sub_add_right_eq_sub,F.vel_shift,F.phase_shift]
  rw [show a+F.T+clip F.h (t-a) = (a+clip F.h (t-a))+F.T by ring,F.phase_shift]
  ring

lemma τ_shift (j : ℤ) (t : ℝ) (p : P) :
    F.τ (j+F.N) (t+F.T,p) = F.τ j (t,p)+F.T := by
  have hc : F.center (j+F.N) = F.center j+F.T := by simp [center,T,add_mul]
  unfold τ
  rw [hc]
  apply (F.bijective_lift _ p).1
  change F.lift _ (F.inv _ (_,p),p) = F.lift _ (_,p)
  rw [F.lift_inv,F.lift_shift,F.lift_inv]

/-- The weighted pullback of a single chart. The orientation is positive
wherever its amplitude is active. -/
def piece (A : ℝ × P → ℂ) (j : ℤ) (z : ℝ × P) : ℂ :=
  (weight F.h (F.τ j z-F.center j):ℂ)*A (F.τ j z,z.2)

def signal (A : ℝ × P → ℂ) (z : ℝ × P) : ℂ := ∑' j : ℤ, F.piece A j z

def Active (A : ℝ × P → ℂ) : Prop := ∀ t p, A (t,p) ≠ 0 → 4*F.d ≤ F.D (t,p)

lemma piece_match {A : ℝ × P → ℂ} (hA : F.Active A) {j : ℤ} {z : ℝ × P}
    (hne : F.piece A j z ≠ 0) : F.g (F.τ j z,z.2) = z.1 ∧ |F.τ j z - F.center j| < F.h := by
  have hh := mul_ne_zero_iff.mp hne
  have hw := weight_support (t := F.τ j z - F.center j) F.hpos (fun h => hh.1 (by simp [h]))
  refine ⟨?_,hw⟩
  rw [←F.toPhase.lift_matches hw.le (hA _ _ hh.2)]
  exact F.lift_inv _ _ _

lemma τ_on_root {A : ℝ × P → ℂ} (hA : F.Active A) {j : ℤ} {t s : ℝ} {p : P}
    (hroot : F.g (t,p) = s) (hamp : A (t,p) ≠ 0)
    (hw : weight F.h (t-F.center j) ≠ 0) : F.τ j (s,p) = t := by
  rw [←hroot,←F.toPhase.lift_matches (weight_support F.hpos hw).le (hA _ _ hamp)]
  exact F.inv_lift _ _ _

/-- At each physical lift, the sum of its chart contributions equals the
original amplitude, including when distinct lifts have the same retarded time. -/
theorem fiber_sum {A : ℝ × P → ℂ} (hA : F.Active A) {t s : ℝ} {p : P}
    (hroot : F.g (t,p) = s) :
    (∑' j : ℤ, if F.τ j (s,p) = t then F.piece A j (s,p) else 0) = A (t,p) := by
  classical
  have he (j : ℤ) : (if F.τ j (s,p) = t then F.piece A j (s,p) else 0) =
      (weight F.h (t-F.center j):ℂ)*A (t,p) := by
    by_cases h : F.τ j (s,p) = t
    · simp [h,piece]
    · rw [if_neg h]
      by_cases hw : weight F.h (t-F.center j) = 0
      · simp [hw]
      · by_cases ha : A (t,p) = 0
        · simp [ha]
        · exact (h (F.τ_on_root hA hroot ha hw)).elim
  simp_rw [he]
  rw [tsum_mul_right,←Complex.ofReal_tsum,show (∑' j : ℤ, weight F.h (t-F.center j)) = 1 from grid_partition F.hpos t]
  simp

def window (R : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈(R+F.C+F.h)/F.h⌉) ⌈(R+F.C+F.h)/F.h⌉

lemma piece_window {A : ℝ × P → ℂ} (hA : F.Active A) {j : ℤ} {z : ℝ × P} {R : ℝ}
    (hz : |z.1| ≤ R) (hj : F.piece A j z ≠ 0) : j ∈ F.window R := by
  obtain ⟨hg,hw⟩ := F.piece_match hA hj
  have hd := F.drift (F.τ j z) z.2
  rw [hg] at hd
  have hw' := abs_lt.mp hw
  have hd' := abs_le.mp hd
  have hz' := abs_le.mp hz
  have hc := Int.le_ceil ((R+F.C+F.h)/F.h)
  have hu : (j:ℝ) ≤ (R+F.C+F.h)/F.h := (le_div_iff₀ F.hpos).mpr (by unfold center at hw'; linarith)
  have hl : -(j:ℝ) ≤ (R+F.C+F.h)/F.h := (le_div_iff₀ F.hpos).mpr (by unfold center at hw'; linarith)
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast (show -(⌈(R+F.C+F.h)/F.h⌉:ℝ) ≤ j by linarith)
  · exact_mod_cast hu.trans hc

lemma signal_eq_window {A : ℝ × P → ℂ} (hA : F.Active A) {z : ℝ × P} {R : ℝ}
    (hz : |z.1| ≤ R) : F.signal A z = ∑ j ∈ F.window R, F.piece A j z := by
  apply tsum_eq_sum
  intro j hj
  by_contra he
  exact hj (F.piece_window hA hz he)

lemma smooth_piece [CompleteSpace P] {A : ℝ × P → ℂ} (hA : ContDiff ℝ ∞ A) (j : ℤ) :
    ContDiff ℝ ∞ (F.piece A j) := by
  have ht := F.smooth_inv (F.center j)
  exact (Complex.ofRealCLM.contDiff.comp ((weight_smooth F.h).comp (ht.sub contDiff_const))).mul
    (hA.comp (ht.prodMk contDiff_snd))

theorem smooth_signal [CompleteSpace P] {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) :
    ContDiff ℝ ∞ (F.signal A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let R := |z.1|+1
  have hn : ∀ᶠ y : ℝ × P in 𝓝 z, |y.1| < R :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)
  apply (ContDiff.contDiffAt (f := fun y => ∑ j ∈ F.window R, F.piece A j y) ?_).congr_of_eventuallyEq
  · exact hn.mono (fun y hy => F.signal_eq_window hA hy.le)
  · exact ContDiff.sum (fun j _ => F.smooth_piece ha j)

theorem periodic_signal {A : ℝ × P → ℂ} (ha : ∀ t p, A (t+F.T,p) = A (t,p)) (p : P) :
    Periodic (fun s => F.signal A (s,p)) F.T := by
  intro s
  let e := Equiv.addRight (F.N:ℤ)
  have he (j : ℤ) : F.piece A (e j) (s+F.T,p) = F.piece A j (s,p) := by
    change F.piece A (j+F.N) (s+F.T,p) = _
    simp only [piece,F.τ_shift,ha]
    congr 3
    simp [center,T,add_mul]
  change (∑' j : ℤ, F.piece A j (s+F.T,p)) = _
  rw [←e.tsum_eq (fun j => F.piece A j (s+F.T,p))]
  simp_rw [he]
  rfl

lemma T_pos : 0 < F.T := mul_pos (by exact_mod_cast F.Npos) F.hpos

/-- Uniform over every real signal time and every direction.
The constant only uses the phase grid and an amplitude bound. -/
theorem signal_bound {A : ℝ × P → ℂ} (ha : F.Active A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) {M : ℝ} (hM : ∀ t p, ‖A (t,p)‖ ≤ M)
    (s : ℝ) (p : P) : ‖F.signal A (s,p)‖ ≤ (F.window F.T).card*M := by
  obtain ⟨r,hr,he⟩ := (F.periodic_signal hp p).exists_mem_Ico₀ F.T_pos s
  change F.signal A (s,p) = F.signal A (r,p) at he
  rw [he,F.signal_eq_window (R := F.T) ha (by change |r| ≤ F.T; rw [abs_of_nonneg hr.1]; exact hr.2.le)]
  calc
    _ ≤ ∑ j ∈ F.window F.T, ‖F.piece A j (r,p)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ F.window F.T, M := by
      apply Finset.sum_le_sum
      intro j _
      simp only [piece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le _ _)).trans (hM _ _)
    _ = _ := by simp

def modulate (A : ℝ × P → ℂ) (k : ℝ) (z : ℝ × P) : ℂ :=
  A z * Complex.exp (((k:ℂ)*Complex.I)*(z.1:ℂ))

lemma modulate_smooth {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (k : ℝ) :
    ContDiff ℝ ∞ (modulate A k) :=
  ha.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp

lemma modulate_active {A : ℝ × P → ℂ} (ha : F.Active A) (k : ℝ) : F.Active (modulate A k) :=
  fun t p h => ha t p (mul_ne_zero_iff.mp h).1

lemma modulate_period {A : ℝ × P → ℂ} (ha : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = 2*Real.pi) (k : ℤ) (t : ℝ) (p : P) :
    modulate A k (t+F.T,p) = modulate A k (t,p) := by
  unfold modulate
  simp only [ha,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [hT]
  have he : (((k:ℝ):ℂ)*Complex.I)*(↑(2*Real.pi):ℂ) = (k:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def onCircle [CompleteSpace P] {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) (p : P) : C(AddCircle F.T, ℂ) :=
  ⟨(F.periodic_signal hp p).lift, continuous_coinduced_dom.mpr
    ((F.smooth_signal ha hA).continuous.comp (continuous_id.prodMk continuous_const))⟩

end PeriodicPhase

end KGSignal
end



/-! Produce the buffered phase data for an arbitrary smooth periodic track.
A direction chart can be any smooth bounded parametrization of the sphere. -/
noncomputable section
namespace KGSignal
open Set Function
open scoped ContDiff RealInnerProductSpace
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [InnerProductSpace ℝ V] in
private lemma bounded_periodic {f : ℝ → V} {T : ℝ} (hf : Continuous f) (hp : Periodic f T)
    (hT : 0 < T) : ∃ M ≥ (0:ℝ), ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hf.norm.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  obtain ⟨u,hu,he⟩ := hp.exists_mem_Ico₀ hT t
  rw [he]
  exact (hM (mem_image_of_mem _ ⟨hu.1,hu.2.le⟩)).trans (le_max_left _ _)

private lemma deriv_period {f : ℝ → V} {T : ℝ} (hp : Periodic f T) :
    Periodic (deriv f) T := by
  intro t
  have h := deriv_comp_add_const f T t
  rw [show (fun x => f (x+T)) = f from funext hp] at h
  exact h.symm

/-- Every smooth periodic track has a time grid that works simultaneously for
all directions in a bounded smooth chart, including arbitrarily fast tracks.
The parameter d is selected from the active amplitude support. -/
theorem track_phase (c : ℝ → V) (n : P → V) (hc : ContDiff ℝ ∞ c)
    (hn : ContDiff ℝ ∞ n) (hnorm : ∀ p, ‖n p‖ ≤ 1) {T d : ℝ} (hT : 0 < T)
    (hd : 0 < d) (hp : Periodic c T) :
    ∃ F : PeriodicPhase P, F.T = T ∧ F.d = d ∧
      (∀ t p, F.g (t,p) = t-⟪n p,c t⟫) ∧ (∀ t p, F.D (t,p) = 1-⟪n p,deriv c t⟫) := by
  have hv : ContDiff ℝ ∞ (deriv c) := contDiff_infty_iff_deriv.mp hc |>.2
  have hacc : ContDiff ℝ ∞ (deriv (deriv c)) := contDiff_infty_iff_deriv.mp hv |>.2
  obtain ⟨B,hB,hbound⟩ := bounded_periodic hc.continuous hp hT
  obtain ⟨M,hM,hm⟩ := bounded_periodic hacc.continuous (deriv_period (deriv_period hp)) hT
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M*T/d+1)
  have hNth : 0 < (N:ℝ) := by linarith [show 0 ≤ 2*M*T/d by positivity]
  let h := T/N
  have hh : 0 < h := div_pos hT hNth
  have he : (N:ℝ)*h = T := by dsimp [h]; field_simp
  have hMh : M*(2*h) ≤ d := by
    have h' : 2*M*T/d < N := by linarith
    have h'' := (div_lt_iff₀ hd).mp h'
    dsimp [h]
    rw [show M*(2*(T/N)) = (2*M*T)/N by ring]
    exact (div_le_iff₀ hNth).mpr (by linarith)
  let F : PeriodicPhase P := {
    g := fun z => z.1-⟪n z.2,c z.1⟫
    D := fun z => 1-⟪n z.2,deriv c z.1⟫
    smooth_g := contDiff_fst.sub ((hn.comp contDiff_snd).inner ℝ (hc.comp contDiff_fst))
    smooth_D := contDiff_const.sub ((hn.comp contDiff_snd).inner ℝ (hv.comp contDiff_fst))
    derivative := by
      intro t p
      simpa [Pi.sub_def] using (hasDerivAt_id t).sub ((hasDerivAt_const t (n p)).inner ℝ
        ((hc.differentiable (by simp) t).hasDerivAt))
    h := h
    d := d
    hpos := hh
    dpos := hd
    osc := by
      intro a t p hz
      have hdif := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv c)
        (fun x _ => hv.differentiable (by simp) x) (fun x _ => hm x) (mem_univ a) (mem_univ t)
      rw [Real.norm_eq_abs] at hdif
      have hi := abs_real_inner_le_norm (n p) (deriv c t-deriv c a)
      rw [inner_sub_right] at hi
      change |(1-_) - (1-_)| ≤ d
      rw [show 1-⟪n p,deriv c t⟫-(1-⟪n p,deriv c a⟫) =
        -(⟪n p,deriv c t⟫-⟪n p,deriv c a⟫) by ring,abs_neg]
      calc
        _ ≤ _ := hi
        _ ≤ ‖deriv c t-deriv c a‖ := mul_le_of_le_one_left (norm_nonneg _) (hnorm p)
        _ ≤ _ := hdif
        _ ≤ M*(2*h) := mul_le_mul_of_nonneg_left hz hM
        _ ≤ _ := hMh
    N := N
    Npos := by exact_mod_cast hNth
    phase_shift := by intro t p; rw [he,hp]; ring
    vel_shift := by intro t p; rw [he,deriv_period hp]
    C := B
    drift := by
      intro t p
      simp only [sub_sub_cancel]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hnorm p)).trans (hbound t))
  }
  exact ⟨F,he,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end KGSignal
end



/-! Periodic retarded-time inputs for finite material samples. -/
noncomputable section
namespace KGSignal
open Function Set
open scoped ContDiff RealInnerProductSpace
abbrev period := KGFourierBand.period

private def safeCos (x : ℝ) := (1:ℝ)/4 + Real.smoothTransition (4*x-1)*(x-1/4)

private lemma safeCos_pos (x : ℝ) : 0 < safeCos x := by
  by_cases h : x ≤ 1/4
  · simp [safeCos,Real.smoothTransition.zero_of_nonpos (by linarith : 4*x-1 ≤ 0)]
  · unfold safeCos
    linarith [mul_nonneg (Real.smoothTransition.nonneg (4*x-1)) (by linarith : 0 ≤ x-1/4)]

/-- A smooth periodic clock agreeing with physical time on [0,1]. -/
def clock (t : ℝ) := Real.arctan (Real.sin (t-1/2)/safeCos (Real.cos (t-1/2)))+1/2

lemma clock_smooth : ContDiff ℝ ∞ clock := by
  have hsafe : ContDiff ℝ ∞ safeCos := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))
  exact (Real.contDiff_arctan.comp (((contDiff_id.sub contDiff_const).sin).div
    (hsafe.comp (contDiff_id.sub contDiff_const).cos) (fun t => (safeCos_pos _).ne'))).add contDiff_const

lemma clock_period : Periodic clock period := by
  intro t
  unfold clock
  rw [show t+period-1/2 = (t-1/2)+2*Real.pi by dsimp [period,KGFourierBand.period]; ring,
    Real.cos_add_two_pi,Real.sin_add_two_pi]

lemma clock_matches {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clock t = t := by
  have hc : 1/2 ≤ Real.cos (t-1/2) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t-1/2),mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hcos : safeCos (Real.cos (t-1/2)) = Real.cos (t-1/2) := by
    unfold safeCos
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*Real.cos (t-1/2)-1)]
    ring
  unfold clock
  rw [hcos,←Real.tan_eq_sin_div_cos,Real.arctan_tan (by linarith [Real.pi_gt_three,ht.1]) (by linarith [Real.pi_gt_three,ht.2])]
  ring

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [InnerProductSpace ℝ V] in
/-- A finite family of distinct periodic tracks has one separation margin
valid on the whole real line. Includes zero and one sample. -/
theorem track_separation {ι : Type*} [Finite ι] (c : ι → ℝ → V)
    (hc : ∀ i, Continuous (c i)) (hp : ∀ i, Periodic (c i) period)
    (hs : ∀ t, Injective (fun i => c i t)) :
    ∃ δ > (0:ℝ), ∀ t i j, i ≠ j → δ ≤ dist (c i t) (c j t) := by
  classical
  let _ := Fintype.ofFinite ι
  let B := {ij : ι × ι // ij.1 ≠ ij.2}
  let f (q : B) (t : ℝ) := dist (c q.1.1 t) (c q.1.2 t)
  have pos (q : B) (t : ℝ) : 0 < f q t := dist_pos.mpr (fun he => q.2 (hs t he))
  have cont (q : B) : Continuous (f q) := (hc _).dist (hc _)
  have pp (q : B) : Periodic (f q) period := by intro t; simp only [f,hp _ t]
  have hT : 0 < period := by dsimp [period,KGFourierBand.period]; positivity
  have hpair (q : B) : ∃ d > (0:ℝ), ∀ t, d ≤ f q t := by
    obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) (cont q).continuousOn
    refine ⟨f q x,pos q x,fun t => ?_⟩
    obtain ⟨s,hs,he⟩ := (pp q).exists_mem_Ico₀ hT t
    rw [he]; exact hm ⟨hs.1,hs.2.le⟩
  choose d hpos hmin using hpair
  by_cases hB : Nonempty B
  · let _ := hB
    obtain ⟨q,hq⟩ := Finite.exists_min d
    exact ⟨d q,hpos q,fun t i j hij => (hq ⟨(i,j),hij⟩).trans (hmin _ t)⟩
  · exact ⟨1,one_pos,fun t i j hij => (hB ⟨⟨(i,j),hij⟩⟩).elim⟩

namespace PeriodicPhase
variable (F : PeriodicPhase P)

/-- Explicit smooth amplitude cutoff supported on buffered directions and
identically one on D ≥ 5d. -/
def screened (B : ℝ × P → ℂ) (z : ℝ × P) : ℂ :=
  (Real.smoothTransition ((F.D z-4*F.d)/F.d):ℂ)*B z

end PeriodicPhase
end KGSignal
end



/-! For any prescribed sets, the family required by the conclusion of mo-495160
exists iff a sequence of regular solutions has the required slice-wise limits.
The factors used below are constant over spacetime and positive. -/
namespace KGNormalization

open OMA.S_mo_495160 Filter Set
open scoped Topology
noncomputable section

abbrev Space := ℝ × E3
abbrev Field := Space → ℝ

def RegularSolution (m : ℝ) (u : Field) : Prop :=
  ContDiff ℝ ⊤ u ∧ (∀ t x, kg m u t x = 0) ∧
    ∀ t x, u (t,x) = 0 → fderiv ℝ (fun y => u (t,y)) x ≠ 0

def size (u : Field) (p : Space) := max |u p| ‖fderiv ℝ u p‖

private lemma size_cont {u : Field} (h : ContDiff ℝ ⊤ u) : Continuous (size u) :=
  h.continuous.abs.max (h.continuous_fderiv (by simp)).norm

private lemma scale_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
  congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x

private lemma scale_solution {u : Field} {m c : ℝ} (h : RegularSolution m u) (hc : 0 < c) :
    RegularSolution m (fun p => c * u p) := by
  refine ⟨contDiff_const.mul h.1, ?_, ?_⟩
  · intro t x
    have he : kg m (fun p => c * u p) t x = c * kg m u t x := by
      simp only [kg, deriv_const_mul_field, ← Finset.mul_sum]
      ring
    rw [he, h.2.1, mul_zero]
  · intro t x hx
    rw [scale_deriv, smul_ne_zero_iff]
    exact ⟨hc.ne', h.2.2 t x ((mul_eq_zero.mp hx).resolve_left hc.ne')⟩

private lemma scale_size (u : Field) {c : ℝ} (hc : 0 ≤ c) (p : Space) :
    size (fun y => c * u y) p = c * size u p := by
  simp only [size, abs_mul, scale_deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

/-- Normalize a sequence on an exhaustion, then bound the finite initial segment on each compact. -/
theorem normalize (u : ℕ → Field) (hu : ∀ n, ContDiff ℝ ⊤ (u n)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ ∀ K : Set Space, IsCompact K →
      ∃ C : ℝ, ∀ n p, p ∈ K → size (fun y => c n * u n y) p ≤ C := by
  classical
  have hb (n : ℕ) := (isCompact_closedBall (0 : Space) (n : ℝ)).bddAbove_image
    (size_cont (hu n)).continuousOn
  choose b hb using hb
  let d (n : ℕ) := max 1 (b n)
  have hd (n : ℕ) : 0 < d n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun n => (d n)⁻¹, fun n => inv_pos.mpr (hd n), ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Space)
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have he (n : ℕ) := hK.bddAbove_image
    (size_cont (contDiff_const.mul (hu n) : ContDiff ℝ ⊤ (fun y => (d n)⁻¹ * u n y))).continuousOn
  choose a ha using he
  refine ⟨1 + ∑ j ∈ Finset.range N, |a j|, ?_⟩
  intro n p hp
  by_cases hn : n < N
  · have h₁ := ha n (mem_image_of_mem _ hp)
    have h₂ := Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg (a j))
      (Finset.mem_range.mpr hn)
    linarith [le_abs_self (a n)]
  · have hp' : p ∈ Metric.closedBall (0 : Space) (n : ℝ) :=
      Metric.closedBall_subset_closedBall (hN.trans (by exact_mod_cast Nat.le_of_not_gt hn)) (hr hp)
    have h₁ : size (u n) p ≤ d n := (hb n (mem_image_of_mem _ hp')).trans (le_max_right _ _)
    rw [scale_size _ (inv_pos.mpr (hd n)).le, inv_mul_eq_div]
    have h₂ := (div_le_one (hd n)).mpr h₁
    linarith [Finset.sum_nonneg (s := Finset.range N) (fun j _ => abs_nonneg (a j))]

def error (u : Field) (S : ℝ → Set E3) (t : ℝ) :=
  Metric.hausdorffEDist {x | u (t,x) = 0} (S t)

/-- Left side is the catalog conclusion, for an arbitrary choice of the target sets.
The index function on the reverse implication is the integer part of 1/ε. -/
theorem family_iff_sequence (m : ℝ) (S : ℝ → Set E3) :
    (∃ Φ : ℝ → Field,
      (∀ ε > 0, ContDiff ℝ ⊤ (Φ ε) ∧ ∀ t x, kg m (Φ ε) t x = 0) ∧
      (∀ K : Set Space, IsCompact K → ∃ C : ℝ, ∀ ε > 0, ∀ p ∈ K,
        |Φ ε p| ≤ C ∧ ‖fderiv ℝ (Φ ε) p‖ ≤ C) ∧
      (∀ ε > 0, ∀ t x, Φ ε (t,x) = 0 → fderiv ℝ (fun y => Φ ε (t,y)) x ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun ε => error (Φ ε) S t) (𝓝[>] 0) (𝓝 0)) ↔
    ∃ u : ℕ → Field, (∀ n, RegularSolution m (u n)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => error (u n) S t) atTop (𝓝 0) := by
  constructor
  · rintro ⟨Φ, h, _, hr, ht⟩
    let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
    refine ⟨fun n => Φ (e n), fun n => ⟨(h _ (he n)).1, (h _ (he n)).2, hr _ (he n)⟩, ?_⟩
    intro t hI
    exact (ht t hI).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall he⟩)
  · rintro ⟨u, h, ht⟩
    obtain ⟨c, hc, hK⟩ := normalize u (fun n => (h n).1)
    let j (ε : ℝ) := ⌊ε⁻¹⌋₊
    let Φ (ε : ℝ) (p : Space) := c (j ε) * u (j ε) p
    have hΦ (ε : ℝ) : RegularSolution m (Φ ε) := scale_solution (h _) (hc _)
    refine ⟨Φ, fun ε _ => ⟨(hΦ ε).1, (hΦ ε).2.1⟩, ?_, fun ε _ => (hΦ ε).2.2, ?_⟩
    · intro K hcompact
      obtain ⟨C, hC⟩ := hK K hcompact
      exact ⟨C, fun ε _ p hp => max_le_iff.mp (hC (j ε) p hp)⟩
    · intro t hI
      have hj : Tendsto j (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
      have hz (ε : ℝ) : {x | Φ ε (t,x) = 0} = {x | u (j ε) (t,x) = 0} := by
        ext x
        simp [Φ, (hc (j ε)).ne']
      simpa only [error, hz, Function.comp_def] using (ht t hI).comp hj

/-- The exact catalog proposition reduces to this single nodal realization question.
Only the type of the catalog declaration is referenced here. -/
theorem catalog_iff :
    (type_of% @OMA.S_mo_495160.main) ↔
    ∀ (m : ℝ), 0 < m →
    ∀ (ρ : E3 → ℝ), ContDiff ℝ ⊤ ρ → (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      Bornology.IsBounded {x | ρ x < 0} →
    ∀ (ψ : E3 → ℝ), ContDiff ℝ ⊤ ψ → (∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) →
      IsCompact {x | ψ x = 0} → {x | ψ x = 0}.Nonempty →
    ∀ (H : ℝ × E3 → E3), ContDiff ℝ ⊤ H → (∀ t, IsDiffeo fun x => H (t,x)) →
      (fun x => H (0,x)) '' {x | ψ x = 0} ∩ closure {x | ρ x < 0} = ∅ →
      (fun x => H (1,x)) '' {x | ψ x = 0} ⊆ {x | ρ x < 0} →
    ∃ u : ℕ → Field, (∀ n, RegularSolution m (u n)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => error (u n)
        (fun s => (fun x => H (s,x)) '' {x | ψ x = 0}) t) atTop (𝓝 0) := by
  constructor <;> intro h m hm ρ hρ hρreg hb ψ hψ hψreg hc hn H hH hd h₀ h₁
  · exact (family_iff_sequence m _).mp (h m hm ρ hρ hρreg hb ψ hψ hψreg hc hn H hH hd h₀ h₁)
  · exact (family_iff_sequence m _).mpr (h m hm ρ hρ hρreg hb ψ hψ hψreg hc hn H hH hd h₀ h₁)

end
end KGNormalization



/-! A sufficient analytic target for mo-495160. Track an arbitrarily fine finite
sample by tiny nodal components and exclude all other spatial zeros. -/
namespace KGPointTracks
open OMA.S_mo_495160 KGNormalization Set Filter
open scoped Topology
noncomputable section

/-- For each finite set of distinct smooth moving samples, put a zero near each
sample and put every zero near the sample set. Regularity remains global in time. -/
def FiniteTracking : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (T : Set E3), T.Finite → T.Nonempty →
    ∀ (H : ℝ × E3 → E3), ContDiff ℝ ⊤ H → (∀ t, IsDiffeo (fun x => H (t,x))) →
    ∀ δ : ℝ, 0 < δ → ∃ u : Field, RegularSolution m u ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ x, u (t,x) = 0 → ∃ y ∈ T, dist x (H (t,y)) ≤ δ) ∧
        (∀ y ∈ T, ∃ x, u (t,x) = 0 ∧ dist (H (t,y)) x ≤ δ)

private theorem finite_net {S : Set E3} (hc : IsCompact S) (hn : S.Nonempty)
    {H : ℝ × E3 → E3} (hH : Continuous H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ⊆ S, T.Finite ∧ T.Nonempty ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S,
        ∃ y ∈ T, dist (H (t,x)) (H (t,y)) ≤ δ := by
  have hU := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hc).uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuousOn_iff.mp hU δ hδ
  obtain ⟨T,hsub,hfin,hcover⟩ := hc.finite_cover_balls hr
  have hnear (x) (hx : x ∈ S) : ∃ y ∈ T, dist x y < r := by simpa using hcover hx
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,_⟩ := hnear x hx
  refine ⟨T,hsub,hfin,⟨y,hy⟩,?_⟩
  intro t ht x hx
  obtain ⟨y,hy,hr'⟩ := hnear x hx
  exact ⟨y,hy,(hd (t,x) (show (t,x) ∈ (Icc 0 1) ×ˢ S from ⟨ht,hx⟩) (t,y) ⟨ht,hsub hy⟩
    (by simpa [Prod.dist_eq] using hr')).le⟩

theorem catalog_of_finiteTracking (h : FiniteTracking) : type_of% @OMA.S_mo_495160.main := by
  apply catalog_iff.mpr
  intro m hm ρ _ _ _ ψ _ _ hc hn H hH hD _ _
  let S := {x | ψ x = 0}
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have Hn (n : ℕ) : ∃ u : Field, RegularSolution m u ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      error u (fun s => (fun x => H (s,x)) '' S) t ≤ ENNReal.ofReal (d n + d n) := by
    obtain ⟨T,hsub,hfin,hne,hnet⟩ := finite_net hc hn hH.continuous (hd n)
    obtain ⟨u,hu,ht⟩ := h m hm T hfin hne H hH hD (d n) (hd n)
    refine ⟨u,hu,?_⟩
    intro t hI
    apply Metric.hausdorffEDist_le_of_mem_edist
    · intro x hx
      obtain ⟨y,hy,hh⟩ := (ht t hI).1 x hx
      refine ⟨H (t,y),⟨y,hsub hy,rfl⟩,?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith [hd n])
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hyz⟩ := hnet t hI y hy
      obtain ⟨x,hx,hzx⟩ := (ht t hI).2 z hz
      refine ⟨x,hx,?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((dist_triangle _ (H (t,z)) _).trans (add_le_add hyz hzx))
  choose u hu hbound using Hn
  refine ⟨u,hu,?_⟩
  intro t hI
  have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (hlim.add hlim))
    (fun _ => bot_le) (fun n => hbound n t hI)

end
end KGPointTracks



/-! Exact massive replacement of a real Fourier mode; a building block for
the moving-focus construction. The frequency comparison is uniform in time. -/
namespace KGModes
open OMA.S_mo_495160
noncomputable section

def frequency (m l : ℝ) := Real.sqrt (l^2 - m^2)
def plane (l k : ℝ) (n : E3) (θ : ℝ) (p : ℝ × E3) :=
  Real.cos (l*p.1 - k * inner ℝ n p.2 + θ)

lemma plane_smooth (l k : ℝ) (n : E3) (θ : ℝ) : ContDiff ℝ ⊤ (plane l k n θ) := by
  unfold plane
  apply ContDiff.cos
  exact ((contDiff_const.mul contDiff_fst).sub
    (contDiff_const.mul ((innerSL ℝ n).contDiff.comp contDiff_snd))).add contDiff_const

private lemma cos_second (a b s : ℝ) :
    deriv (deriv (fun r => Real.cos (a*r+b))) s = -(a^2) * Real.cos (a*s+b) := by
  have ha (r : ℝ) : HasDerivAt (fun z => a*z+b) a r := by
    simpa using (((hasDerivAt_id r).const_mul a).add_const b)
  rw [show deriv (fun r => Real.cos (a*r+b)) = fun r => -Real.sin (a*r+b)*a
      from funext (fun r => (ha r).cos.deriv)]
  exact (((ha s).sin.neg).mul_const a).congr_deriv (by ring) |>.deriv

theorem kg_plane (m l : ℝ) {n : E3} (hn : ‖n‖ = 1) (hl : m^2 ≤ l^2) (θ t : ℝ) (x : E3) :
    kg m (plane l (frequency m l) n θ) t x = 0 := by
  let k := frequency m l
  have hk : k^2 = l^2-m^2 := Real.sq_sqrt (sub_nonneg.mpr hl)
  let q := l*t-k*inner ℝ n x+θ
  have ht : deriv (deriv (fun r => plane l k n θ (r,x))) t = -(l^2)*Real.cos q := by
    have he : (fun r => plane l k n θ (r,x)) = fun r => Real.cos (l*r+(-k*inner ℝ n x+θ)) := by
      funext r; unfold plane; congr 1; ring
    rw [he, cos_second]
    dsimp [q]; ring_nf
  have hs (i : Fin 3) :
      deriv (deriv (fun r : ℝ => plane l k n θ (t,x+r • EuclideanSpace.single i 1))) 0 =
        -(k^2 * (n i)^2) * Real.cos q := by
    have he : (fun r : ℝ => plane l k n θ (t,x+r • EuclideanSpace.single i 1)) =
        fun r => Real.cos ((-k*n i)*r + q) := by
      funext r
      unfold plane
      apply congrArg Real.cos
      simp only [q, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
      ring
    rw [he, cos_second]; simp only [mul_zero, zero_add]; ring
  change deriv (deriv (fun r => plane l k n θ (r,x))) t -
    (∑ i : Fin 3, deriv (deriv (fun r : ℝ => plane l k n θ (t,x+r • EuclideanSpace.single i 1))) 0)
      + m^2*Real.cos q = 0
  simp only [ht,hs,neg_mul,Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq,hn,one_pow,mul_one,hk]
  ring

/-- The shift in spatial frequency costs at most m²/l for positive temporal frequency l. -/
theorem detuning {m l : ℝ} (hl : 0 < l) (hm : m^2 ≤ l^2) :
    0 ≤ l-frequency m l ∧ l-frequency m l ≤ m^2/l := by
  have h₁ : 0 ≤ frequency m l := Real.sqrt_nonneg _
  have h₂ : frequency m l ^ 2 = l^2-m^2 := Real.sq_sqrt (sub_nonneg.mpr hm)
  have h₃ : 0 ≤ l-frequency m l := by nlinarith [sq_nonneg m]
  exact ⟨h₃,(le_div_iff₀ hl).mpr (by nlinarith [mul_nonneg h₃ h₁])⟩

theorem mode_error {m l : ℝ} (hl : 0 < l) (hm : m^2 ≤ l^2) (n : E3) (hn : ‖n‖ = 1)
    (θ t : ℝ) (x : E3) :
    |plane l (frequency m l) n θ (t,x) - plane l l n θ (t,x)| ≤ (m^2/l)*‖x‖ := by
  unfold plane
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [show l*t-frequency m l*inner ℝ n x+θ-(l*t-l*inner ℝ n x+θ) =
    (l-frequency m l)*inner ℝ n x by ring, abs_mul,abs_of_nonneg (detuning hl hm).1]
  apply mul_le_mul (detuning hl hm).2 _ (abs_nonneg _) (by positivity)
  simpa [hn] using abs_real_inner_le_norm n x

private lemma second_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (r : ℝ) :
    deriv (deriv (fun z => ∑ i ∈ s, f i z)) r = ∑ i ∈ s, deriv (deriv (f i)) r := by
  have h (y : ℝ) : deriv (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, deriv (f i) y :=
    deriv_fun_sum (fun i hi => (hf i hi).differentiable (by simp) y)
  rw [funext h]
  exact deriv_fun_sum (fun i hi => ((hf i hi).deriv' : ContDiff ℝ ⊤ _).differentiable (by simp) r)

/-- Finite superposition for the catalog's iterated one-variable derivative operator. -/
theorem kg_superposition {ι : Type*} (s : Finset ι) (f : ι → ℝ × E3 → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (m t : ℝ) (x : E3) :
    kg m (fun p => ∑ i ∈ s, f i p) t x = ∑ i ∈ s, kg m (f i) t x := by
  have ht (i) (hi : i ∈ s) : ContDiff ℝ ⊤ (fun r : ℝ => f i (r,x)) :=
    (hf i hi).comp (contDiff_id.prodMk contDiff_const)
  have hx (k : Fin 3) (i) (hi : i ∈ s) : ContDiff ℝ ⊤
      (fun r : ℝ => f i (t,x+r • EuclideanSpace.single k (1 : ℝ))) :=
    (hf i hi).comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
  simp only [kg, second_sum s _ ht, second_sum s _ (hx _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]

/-- A whole finite quadrature of the proposed massive angular integral solves KG exactly. -/
theorem finite_packet_kg {ι : Type*} (s : Finset ι) (m : ℝ) (l θ A : ι → ℝ) (n : ι → E3)
    (hn : ∀ i ∈ s, ‖n i‖ = 1) (hl : ∀ i ∈ s, m^2 ≤ (l i)^2) (t : ℝ) (x : E3) :
    kg m (fun p => ∑ i ∈ s, A i * plane (l i) (frequency m (l i)) (n i) (θ i) p) t x = 0 := by
  rw [kg_superposition s _ (fun i _ => contDiff_const.mul (plane_smooth _ _ _ _))]
  apply Finset.sum_eq_zero
  intro i hi
  have h := kg_plane m (l i) (hn i hi) (hl i hi) (θ i) t x
  unfold kg at h ⊢
  simp only [deriv_const_mul_field, ← Finset.mul_sum]
  linear_combination A i * h

/-- A positive stationary field growing at spatial infinity for m>0. -/
def background (m : ℝ) (p : ℝ × E3) := ∑ i : Fin 3, Real.cosh (m * p.2 i)

private lemma cosh_second (a b s : ℝ) :
    deriv (deriv (fun r => Real.cosh (a*r+b))) s = a^2 * Real.cosh (a*s+b) := by
  have ha (r : ℝ) : HasDerivAt (fun z => a*z+b) a r := by
    simpa using (((hasDerivAt_id r).const_mul a).add_const b)
  rw [show deriv (fun r => Real.cosh (a*r+b)) = fun r => Real.sinh (a*r+b)*a
      from funext (fun r => (ha r).cosh.deriv)]
  exact ((ha s).sinh.mul_const a).congr_deriv (by ring) |>.deriv

theorem background_kg (m t : ℝ) (x : E3) : kg m (background m) t x = 0 := by
  unfold background
  rw [kg_superposition]
  · apply Finset.sum_eq_zero
    intro i _
    have hsp (j : Fin 3) : deriv (deriv (fun r : ℝ =>
        Real.cosh (m * (x + r • EuclideanSpace.single j 1 : E3) i))) 0 =
        if j = i then m^2 * Real.cosh (m*x i) else 0 := by
      by_cases hj : j = i
      · subst j
        have he : (fun r : ℝ => Real.cosh (m * (x + r • EuclideanSpace.single i 1 : E3) i)) =
            fun r => Real.cosh (m*r+m*x i) := by
          funext r; apply congrArg Real.cosh
          simp [PiLp.smul_apply,smul_eq_mul]; ring
        rw [he,cosh_second]
        simp
      · simp [hj,Ne.symm hj, PiLp.add_apply, PiLp.smul_apply,smul_eq_mul]
    change deriv (deriv (fun _ : ℝ => Real.cosh (m*x i))) t -
      (∑ j : Fin 3, deriv (deriv (fun r : ℝ => Real.cosh (m *
        (x+r • EuclideanSpace.single j 1 : E3) i))) 0) + m^2 * Real.cosh (m*x i) = 0
    simp only [hsp, deriv_const', deriv_const]
    simp
  · intro i _
    have h : ContDiff ℝ ⊤ (fun x : E3 => x i) := (PiLp.proj _ _ i : E3 →L[ℝ] ℝ).contDiff
    exact (contDiff_const.mul (h.comp contDiff_snd)).cosh

end
end KGModes



/-! Finite packet assembly for the globally regular whole-zero-set problem.
All estimates are on actual values or spatial derivatives of specified fields. -/
namespace KGAssembly
open OMA.S_mo_495160 KGNormalization KGPointTracks Set
open scoped Topology
noncomputable section

/-- A finite real angular/time quadrature with the massive dispersion relation. -/
structure Packet (m : ℝ) where
  count : ℕ
  temporal : Fin count → ℝ
  phase : Fin count → ℝ
  weight : Fin count → ℝ
  direction : Fin count → E3
  unit : ∀ j, ‖direction j‖ = 1
  band : ∀ j, m^2 ≤ (temporal j)^2

def Packet.field {m : ℝ} (P : Packet m) (p : Space) : ℝ :=
  ∑ j, P.weight j * KGModes.plane (P.temporal j) (KGModes.frequency m (P.temporal j))
    (P.direction j) (P.phase j) p

lemma Packet.smooth {m : ℝ} (P : Packet m) : ContDiff ℝ ⊤ P.field :=
  ContDiff.sum (fun _ _ => contDiff_const.mul (KGModes.plane_smooth _ _ _ _))

lemma Packet.solves {m : ℝ} (P : Packet m) (t : ℝ) (x : E3) : kg m P.field t x = 0 :=
  KGModes.finite_packet_kg Finset.univ m _ _ _ _ (fun j _ => P.unit j) (fun j _ => P.band j) t x

def amplitude {m : ℝ} (P : Packet m) := ∑ j, |P.weight j|

lemma Packet.bound {m : ℝ} (P : Packet m) (p : Space) : |P.field p| ≤ amplitude P := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

def spatial (u : Field) (t : ℝ) (x : E3) := fderiv ℝ (fun y => u (t,y)) x
def assembled {m : ℝ} {ι : Type*} [Fintype ι] (P : ι → Packet m) (p : Space) :=
  KGModes.background m p + ∑ j, (P j).field p

private lemma bg_smooth (m : ℝ) : ContDiff ℝ ⊤ (KGModes.background m) := by
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ⊤ (fun x : E3 => x i) := (PiLp.proj _ _ i : E3 →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (h.comp contDiff_snd)).cosh

lemma assembled_smooth {m : ℝ} {ι : Type*} [Fintype ι] (P : ι → Packet m) :
    ContDiff ℝ ⊤ (assembled P) := (bg_smooth m).add (ContDiff.sum (fun i _ => (P i).smooth))

lemma assembled_kg {m : ℝ} {ι : Type*} [Fintype ι] (P : ι → Packet m) (t : ℝ) (x : E3) :
    kg m (assembled P) t x = 0 := by
  let q (p : Space) := ∑ j, (P j).field p
  have hq : ContDiff ℝ ⊤ q := ContDiff.sum (fun j _ => (P j).smooth)
  have he : assembled P = fun p => ∑ i : Fin 2, (![KGModes.background m,q] i) p := by
    funext p; simp [Fin.sum_univ_two,assembled,q]
  rw [he, KGModes.kg_superposition]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      KGModes.background_kg,zero_add]
    unfold q
    rw [KGModes.kg_superposition Finset.univ _ (fun i _ => (P i).smooth)]
    simp [Packet.solves]
  · intro i _; fin_cases i
    · exact bg_smooth m
    · exact hq

/-- Estimates at one frequency. The profile is expressed in z=(x−c)/r.
The local derivative estimates multiply the physical spatial derivative by r.
The three spatial regions have different bounds so that the far region only
needs the trivial global Fourier coefficient bound. -/
structure Estimates {m : ℝ} {ι : Type*} [Fintype ι] (P : ι → Packet m) (c : ι → ℝ → E3) where
  r : ℝ
  M : ℝ
  η : ℝ
  r_pos : 0 < r
  M_pos : 0 < M
  η_pos : 0 < η
  coreRadius : ℝ
  transferRadius : ℝ
  profile : ι → ℝ → E3 → ℝ
  small : ι → ℝ
  small_nonneg : ∀ i, 0 ≤ small i
  small_sum : ∑ i, small i < η
  middle : ι → ℝ
  separated : ∀ t i j, i ≠ j → 2*(r*M) < dist (c i t) (c j t)
  contained : ∀ t i, ‖c i t‖ + r*M ≤ coreRadius
  background_core : ∀ t x, ‖x‖ ≤ coreRadius → η ≤ KGModes.background m (t,x)
  away : ∀ t x i, ‖x‖ ≤ coreRadius → r*M < dist x (c i t) →
    |(P i).field (t,x)| ≤ small i ∧ ‖r • spatial (P i).field t x‖ ≤ small i
  middle_bound : ∀ t x i, coreRadius < ‖x‖ → ‖x‖ ≤ transferRadius → |(P i).field (t,x)| ≤ middle i
  middle_growth : ∀ t x, coreRadius < ‖x‖ → ‖x‖ ≤ transferRadius →
    ∑ i, middle i < KGModes.background m (t,x)
  far_growth : ∀ t x, transferRadius < ‖x‖ → ∑ i, amplitude (P i) < KGModes.background m (t,x)
  local_value : ∀ t i z, ‖z‖ ≤ M →
    |KGModes.background m (t,c i t + r • z) + (P i).field (t,c i t + r • z) - profile i t z| ≤ η
  local_deriv : ∀ t i z, ‖z‖ ≤ M →
    ‖r • (spatial (KGModes.background m) t (c i t + r • z) +
      spatial (P i).field t (c i t + r • z)) - fderiv ℝ (profile i t) z‖ ≤ η
  profile_regular : ∀ t i z, ‖z‖ ≤ M → |profile i t z| ≤ 2*η →
    2*η < ‖fderiv ℝ (profile i t) z‖
  signs : ∀ t i, ∃ a b : E3, ‖a‖ ≤ M ∧ ‖b‖ ≤ M ∧
    profile i t a ≤ -(2*η) ∧ 2*η ≤ profile i t b

variable {m : ℝ} {ι : Type*} [Fintype ι] {P : ι → Packet m} {c : ι → ℝ → E3}

private lemma sum_positive (b : ℝ) (f a : ι → ℝ) (hf : ∀ i, |f i| ≤ a i) (hb : ∑ i, a i < b) :
    0 < b + ∑ i, f i := by
  have h := (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum (fun i _ => hf i))
  linarith [(abs_le.mp h).1]

lemma Estimates.zero_near (e : Estimates P c) (t : ℝ) (x : E3) (hz : assembled P (t,x) = 0) :
    ∃ i, dist x (c i t) ≤ e.r*e.M := by
  by_contra! h
  change KGModes.background m (t,x) + ∑ i, (P i).field (t,x) = 0 at hz
  by_cases hc : ‖x‖ ≤ e.coreRadius
  · exact (sum_positive _ _ _ (fun i => (e.away t x i hc (h i)).1)
      (e.small_sum.trans_le (e.background_core t x hc))).ne' hz
  · by_cases hm : ‖x‖ ≤ e.transferRadius
    · exact (sum_positive _ _ _ (fun i => e.middle_bound t x i (lt_of_not_ge hc) hm)
        (e.middle_growth t x (lt_of_not_ge hc) hm)).ne' hz
    · exact (sum_positive _ _ _ (fun i => (P i).bound (t,x))
        (e.far_growth t x (lt_of_not_ge hm))).ne' hz

private lemma spatial_sum (t : ℝ) (x : E3) :
    spatial (assembled P) t x = spatial (KGModes.background m) t x + ∑ i, spatial (P i).field t x := by
  have h (i) : DifferentiableAt ℝ (fun y => (P i).field (t,y)) x := (((P i).smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
  have hb : DifferentiableAt ℝ (fun y => KGModes.background m (t,y)) x := (((bg_smooth m).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
  unfold spatial assembled
  rw [fderiv_fun_add hb, fderiv_fun_sum (fun i _ => h i)]
  exact DifferentiableAt.fun_sum fun i _ => h i

/-- In each tube the whole field inherits strict value and derivative error
bounds from its own packet and the bounds on all the other packets. -/
lemma Estimates.near_errors (e : Estimates P c) (t : ℝ) (i : ι) (z : E3) (hz : ‖z‖ ≤ e.M) :
    let x := c i t + e.r • z
    |assembled P (t,x) - e.profile i t z| < 2*e.η ∧
    ‖e.r • spatial (assembled P) t x - fderiv ℝ (e.profile i t) z‖ < 2*e.η := by
  classical
  let x := c i t + e.r • z
  have hx : dist x (c i t) ≤ e.r*e.M := by
    simpa [x,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos e.r_pos] using
      mul_le_mul_of_nonneg_left hz e.r_pos.le
  have hcore : ‖x‖ ≤ e.coreRadius := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos e.r_pos]
    linarith [mul_le_mul_of_nonneg_left hz e.r_pos.le,e.contained t i]
  let S := Finset.univ.erase i
  have ho (j) (hj : j ∈ S) := e.away t x j hcore (show e.r*e.M < dist x (c j t) by
    have hne := (Finset.mem_erase.mp hj).1
    linarith [e.separated t i j hne.symm, dist_triangle (c i t) x (c j t), dist_comm x (c i t)])
  have hw : ∑ j ∈ S, e.small j < e.η :=
    (Finset.sum_le_univ_sum_of_nonneg (fun j => e.small_nonneg j)).trans_lt e.small_sum
  have hv := (Finset.abs_sum_le_sum_abs (fun j => (P j).field (t,x)) S).trans
    (Finset.sum_le_sum (fun j hj => (ho j hj).1))
  have hd := (norm_sum_le S (fun j => e.r • spatial (P j).field t x)).trans
    (Finset.sum_le_sum (fun j hj => (ho j hj).2))
  have sv := Finset.sum_erase_add (s := Finset.univ) (fun j => (P j).field (t,x)) (Finset.mem_univ i)
  have sd := Finset.sum_erase_add (s := Finset.univ) (fun j => e.r • spatial (P j).field t x) (Finset.mem_univ i)
  constructor
  · change |KGModes.background m (t,x) + ∑ j, (P j).field (t,x) - e.profile i t z| < _
    rw [← sv]
    have he : KGModes.background m (t,x) + ((∑ j ∈ S, (P j).field (t,x)) + (P i).field (t,x)) -
        e.profile i t z = (KGModes.background m (t,x) + (P i).field (t,x) - e.profile i t z) +
          ∑ j ∈ S, (P j).field (t,x) := by ring
    rw [he]
    exact (abs_add_le _ _).trans_lt (by linarith [e.local_value t i z hz])
  · change ‖e.r • spatial (assembled P) t x - fderiv ℝ (e.profile i t) z‖ < _
    rw [spatial_sum,smul_add,Finset.smul_sum,← sd]
    have he : e.r • spatial (KGModes.background m) t x + ((∑ j ∈ S, e.r • spatial (P j).field t x) +
        e.r • spatial (P i).field t x) - fderiv ℝ (e.profile i t) z =
        (e.r • (spatial (KGModes.background m) t x + spatial (P i).field t x) -
        fderiv ℝ (e.profile i t) z) + ∑ j ∈ S, e.r • spatial (P j).field t x := by rw [smul_add]; abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith [e.local_deriv t i z hz])

lemma Estimates.regular (e : Estimates P c) : RegularSolution m (assembled P) := by
  refine ⟨assembled_smooth P,assembled_kg P,?_⟩
  intro t x hx hder
  obtain ⟨i,hi⟩ := e.zero_near t x hx
  let z := e.r⁻¹ • (x-c i t)
  have hz : ‖z‖ ≤ e.M := by
    rw [dist_eq_norm] at hi
    dsimp [z]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e.r_pos),inv_mul_eq_div]
    exact (div_le_iff₀ e.r_pos).mpr (by linarith)
  have he : c i t + e.r • z = x := by simp [z,smul_smul,e.r_pos.ne']
  obtain ⟨hv,hd⟩ := e.near_errors t i z hz
  rw [he,hx,zero_sub,abs_neg] at hv
  change spatial (assembled P) t x = 0 at hder
  rw [he,hder,smul_zero,zero_sub,norm_neg] at hd
  exact (e.profile_regular t i z hz hv.le).not_ge hd.le

lemma Estimates.has_nearby_zero (e : Estimates P c) (t : ℝ) (i : ι) :
    ∃ x, assembled P (t,x) = 0 ∧ dist x (c i t) ≤ e.r*e.M := by
  obtain ⟨a,b,ha,hb,hn,hp⟩ := e.signs t i
  let f (z : E3) := assembled P (t,c i t + e.r • z)
  have hf : Continuous f := by
    apply (assembled_smooth P).continuous.comp
    change Continuous (fun z : E3 => (t, c i t + e.r • z))
    fun_prop
  have va := (abs_lt.mp (e.near_errors t i a ha).1).2
  have vb := (abs_lt.mp (e.near_errors t i b hb).1).1
  have hI : 0 ∈ Icc (f a) (f b) := ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  obtain ⟨z,hz,he⟩ := (convex_closedBall (0 : E3) e.M).isPreconnected.intermediate_value
    (show a ∈ Metric.closedBall 0 e.M by simpa using ha)
    (show b ∈ Metric.closedBall 0 e.M by simpa using hb) hf.continuousOn hI
  refine ⟨_,he,?_⟩
  have hnorm : ‖z‖ ≤ e.M := by simpa using hz
  simpa [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos e.r_pos] using
    mul_le_mul_of_nonneg_left hnorm e.r_pos.le

/-- This residual assertion asks for Fourier coefficients, centers and explicit
packet estimates only. It does not assume any zero-set or regular-value conclusion
about the assembled wave. -/
def PacketEstimates : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (T : Set E3), T.Finite → T.Nonempty →
  ∀ (H : ℝ × E3 → E3), ContDiff ℝ ⊤ H → (∀ t, IsDiffeo (fun x => H (t,x))) →
  ∀ δ > (0 : ℝ), ∃ (N : ℕ) (P : Fin N → Packet m) (c : Fin N → ℝ → E3)
      (e : Estimates P c), e.r*e.M ≤ δ/2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, ∃ y ∈ T, dist (c i t) (H (t,y)) ≤ δ/2) ∧
        (∀ y ∈ T, ∃ i, dist (H (t,y)) (c i t) ≤ δ/2)

theorem finiteTracking_of_packetEstimates (h : PacketEstimates) : FiniteTracking := by
  intro m hm T hT hn H hH hd δ hδ
  obtain ⟨N,P,c,e,hr,hc⟩ := h m hm T hT hn H hH hd δ hδ
  refine ⟨assembled P,e.regular,?_⟩
  intro t hI
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := e.zero_near t x hx
    obtain ⟨y,hy,hdist⟩ := (hc t hI).1 i
    exact ⟨y,hy,(dist_triangle x (c i t) _).trans (by linarith)⟩
  · intro y hy
    obtain ⟨i,hi⟩ := (hc t hI).2 y hy
    obtain ⟨x,hx,hx'⟩ := e.has_nearby_zero t i
    exact ⟨x,hx,(dist_triangle _ (c i t) _).trans (by linarith [dist_comm x (c i t)])⟩

theorem catalog_of_packetEstimates (h : PacketEstimates) : type_of% @OMA.S_mo_495160.main :=
  catalog_of_finiteTracking (finiteTracking_of_packetEstimates h)



/-- The massless comparison packet uses exactly the same positive temporal
frequencies, directions, phase shifts and real quadrature coefficients. -/
def Packet.massless {m : ℝ} (P : Packet m) (p : Space) : ℝ :=
  ∑ j, P.weight j * KGModes.plane (P.temporal j) (P.temporal j) (P.direction j) (P.phase j) p

private lemma spatial_plane (l q : ℝ) (v : E3) (θ t : ℝ) (x : E3) :
    spatial (KGModes.plane l q v θ) t x =
      (q*Real.sin (l*t-q*inner ℝ v x+θ)) • innerSL ℝ v := by
  have h := (((((innerSL ℝ v).hasFDerivAt.const_mul q).const_sub (l*t)).add_const θ).cos).fderiv (x := x)
  change fderiv ℝ (fun y => Real.cos (l*t-q*inner ℝ v y+θ)) x = _ at h
  unfold spatial
  change fderiv ℝ (fun y => Real.cos (l*t-q*inner ℝ v y+θ)) x = _
  rw [h]
  ext y
  simp [smul_eq_mul]
  ring

private lemma plane_gradient_transfer {m l : ℝ} (hl : 0 < l) (hm : m^2 ≤ l^2) (v : E3)
    (hv : ‖v‖ = 1) (θ t : ℝ) (x : E3) :
    ‖spatial (KGModes.plane l (KGModes.frequency m l) v θ) t x -
      spatial (KGModes.plane l l v θ) t x‖ ≤ m^2/l + m^2*‖x‖ := by
  let q := KGModes.frequency m l
  let A := l*t-q*inner ℝ v x+θ
  let B := l*t-l*inner ℝ v x+θ
  have hq : 0 ≤ l-q ∧ l-q ≤ m^2/l := KGModes.detuning hl hm
  have hdot : |inner ℝ v x| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm v x
  have ha : |A-B| ≤ (m^2/l)*‖x‖ := by
    rw [show A-B=(l-q)*inner ℝ v x by dsimp [A,B];ring,abs_mul,abs_of_nonneg hq.1]
    exact mul_le_mul hq.2 hdot (abs_nonneg _) (by positivity)
  rw [spatial_plane,spatial_plane,← sub_smul,norm_smul,innerSL_apply_norm,hv,mul_one,Real.norm_eq_abs]
  change |q*Real.sin A-l*Real.sin B| ≤ _
  rw [show q*Real.sin A-l*Real.sin B = (q-l)*Real.sin A+l*(Real.sin A-Real.sin B) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hl,abs_sub_comm q l,abs_of_nonneg hq.1]
  have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one A) hq.1
  have h2 := mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le A B).trans ha) hl.le
  rw [mul_one] at h1
  rw [← mul_assoc,mul_div_cancel₀ _ hl.ne'] at h2
  exact add_le_add (h1.trans hq.2) h2

/-- Uniform massive transfer for the entire finite packet in spatial C¹ scaled
by 1/k. If l≥a k and the coefficient ℓ¹ mass is O(√k), the displayed bound
on a ball of radius R is O((1+R)/√k) for k≥1. -/
theorem Packet.transfer {m : ℝ} (P : Packet m) {k L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hband : ∀ j, L ≤ P.temporal j) (t : ℝ) (x : E3) :
    |P.field (t,x)-P.massless (t,x)| +
      ‖k⁻¹ • (spatial P.field t x - spatial P.massless t x)‖ ≤
      amplitude P * ((m^2/L)*‖x‖ + k⁻¹*(m^2/L+m^2*‖x‖)) := by
  let f j := KGModes.plane (P.temporal j) (KGModes.frequency m (P.temporal j)) (P.direction j) (P.phase j)
  let g j := KGModes.plane (P.temporal j) (P.temporal j) (P.direction j) (P.phase j)
  have hfg (j) : |f j (t,x)-g j (t,x)| ≤ (m^2/L)*‖x‖ :=
    (KGModes.mode_error (hL.trans_le (hband j)) (P.band j) _ (P.unit j) _ t x).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg m) hL (hband j)) (norm_nonneg _))
  have hder (j) : ‖spatial (f j) t x - spatial (g j) t x‖ ≤ m^2/L + m^2*‖x‖ :=
    (plane_gradient_transfer (hL.trans_le (hband j)) (P.band j) _ (P.unit j) _ t x).trans
      (add_le_add (div_le_div_of_nonneg_left (sq_nonneg m) hL (hband j)) le_rfl)
  have hval : |P.field (t,x)-P.massless (t,x)| ≤ amplitude P * ((m^2/L)*‖x‖) := by
    unfold Packet.field Packet.massless
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold amplitude
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hfg j) (abs_nonneg _)
  have hsp (u : Fin P.count → Field) (hu : ∀ j, ContDiff ℝ ⊤ (u j)) :
      spatial (fun p => ∑ j, P.weight j*u j p) t x = ∑ j, P.weight j • spatial (u j) t x := by
    unfold spatial
    have hdiff (j) : Differentiable ℝ (fun y => u j (t,y)) :=
      ((hu j).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [fderiv_fun_sum (fun j _ => (hdiff j x).const_mul (P.weight j))]
    apply Finset.sum_congr rfl
    intro j _
    exact ((hdiff j x).hasFDerivAt.const_mul (P.weight j)).fderiv
  have hdx : ‖spatial P.field t x - spatial P.massless t x‖ ≤ amplitude P*(m^2/L+m^2*‖x‖) := by
    change ‖spatial (fun p => ∑ j, P.weight j*f j p) t x - spatial (fun p => ∑ j, P.weight j*g j p) t x‖ ≤ _
    rw [hsp f (fun _ => KGModes.plane_smooth _ _ _ _),hsp g (fun _ => KGModes.plane_smooth _ _ _ _),
      ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    unfold amplitude
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hder j) (abs_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
  have h := add_le_add hval (mul_le_mul_of_nonneg_left hdx (inv_nonneg.mpr hk.le))
  linarith only [h]


/-- The growing background has the sharp coordinate exponent m/√3. -/
theorem background_growth {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (x : E3) :
    Real.exp (m*‖x‖/Real.sqrt 3)/2 ≤ KGModes.background m (t,x) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j : Fin 3 => |x j|) Finset.univ_nonempty
  have hb (j : Fin 3) : (x j)^2 ≤ |x i|^2 := by
    have h := hi j (Finset.mem_univ _)
    nlinarith [sq_abs (x j),mul_self_le_mul_self (abs_nonneg (x j)) h]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => hb j)
  rw [← EuclideanSpace.real_norm_sq_eq] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hs : 0 < Real.sqrt 3 := by positivity
  have hnorm : ‖x‖ ≤ Real.sqrt 3 * |x i| := by
    have he : (Real.sqrt 3*|x i|)^2 = 3 * |x i|^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
    nlinarith [mul_nonneg hs.le (abs_nonneg (x i))]
  have harg : m*‖x‖/Real.sqrt 3 ≤ |m*x i| := by
    rw [abs_mul,abs_of_nonneg hm,div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hm]
  calc
    _ ≤ Real.exp |m*x i| / 2 := by gcongr
    _ ≤ Real.cosh (m*x i) := by
      rw [← Real.cosh_abs,Real.cosh_eq]
      linarith [Real.exp_pos (-|m*x i|)]
    _ ≤ _ := Finset.single_le_sum (f := fun j => Real.cosh (m*x j)) (fun j _ => (Real.cosh_pos _).le)
      (Finset.mem_univ i)

end
end KGAssembly



noncomputable section
namespace KGCommonSpeed
open KGSignal KGAssembly OMA.S_mo_495160 Set Function Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Interval

set_option maxHeartbeats 800000 in
def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1
set_option maxHeartbeats 800000 in
def circle (s : ℝ) := Real.cos s • axis 0 + Real.sin s • axis 1
set_option maxHeartbeats 800000 in
def tangent (s : ℝ) := (-Real.sin s) • axis 0 + Real.cos s • axis 1

set_option maxHeartbeats 800000 in
lemma smooth_circle : ContDiff ℝ ∞ circle :=
  Real.contDiff_cos.smul contDiff_const |>.add (Real.contDiff_sin.smul contDiff_const)

set_option maxHeartbeats 800000 in
lemma circle_jet (s : ℝ) : HasDerivAt circle (tangent s) s :=
  ((Real.hasDerivAt_cos s).smul_const (axis 0)).add ((Real.hasDerivAt_sin s).smul_const (axis 1))

set_option maxHeartbeats 800000 in
lemma unit_axes (x y : ℝ) : ‖x • axis 0 + y • axis 1‖^2 = x^2+y^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [axis]

set_option maxHeartbeats 800000 in
lemma circle_unit (s : ℝ) : ‖circle s‖ = 1 := by
  have h := unit_axes (Real.cos s) (Real.sin s)
  change ‖circle s‖^2 = _ at h
  nlinarith [Real.sin_sq_add_cos_sq s,norm_nonneg (circle s)]

set_option maxHeartbeats 800000 in
lemma tangent_unit (s : ℝ) : ‖tangent s‖ = 1 := by
  have h := unit_axes (-Real.sin s) (Real.cos s)
  change ‖tangent s‖^2 = _ at h
  nlinarith [Real.sin_sq_add_cos_sq s,norm_nonneg (tangent s)]

set_option maxHeartbeats 800000 in
lemma tangent_vertical (s : ℝ) : tangent s 2 = 0 := by
  simp [tangent,axis]

set_option maxHeartbeats 800000 in
private lemma period_pos : 0 < period := by dsimp [period,KGFourierBand.period]; positivity

set_option maxHeartbeats 800000 in
private lemma circle_period (N : ℕ) : Periodic (fun t : ℝ => circle (N*t)) period := by
  intro t
  dsimp [circle]
  rw [mul_add,Real.cos_periodic.nat_mul N,Real.sin_periodic.nat_mul N]

set_option maxHeartbeats 800000 in
def dither (c : ℝ → E3) (N : ℕ) (r t : ℝ) := c t + r • circle (N*t)
set_option maxHeartbeats 800000 in
def velocity (c : ℝ → E3) (N : ℕ) (r t : ℝ) := deriv c t + (r*N) • tangent (N*t)

set_option maxHeartbeats 800000 in
private lemma dither_smooth {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (N : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (dither c N r) :=
  hc.add ((contDiff_const (c := r)).smul (smooth_circle.comp ((contDiff_const (c := (N:ℝ))).mul contDiff_id)))

set_option maxHeartbeats 800000 in
private lemma dither_period {c : ℝ → E3} (hp : Periodic c period) (N : ℕ) (r : ℝ) :
    Periodic (dither c N r) period := fun t => by simp only [dither,hp t,circle_period N t]

set_option maxHeartbeats 800000 in
private lemma dither_jet {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (N : ℕ) (r t : ℝ) :
    HasDerivAt (dither c N r) (velocity c N r t) t := by
  have lin : HasDerivAt (fun v : ℝ => (N:ℝ)*v) (N:ℝ) t := by simpa using (hasDerivAt_id t).const_mul (N:ℝ)
  have h := ((circle_jet (N*t)).scomp t lin).const_smul r
  apply ((hc.differentiable (by simp) t).hasDerivAt.fun_add h).congr_deriv
  simp [velocity,smul_smul]

set_option maxHeartbeats 800000 in
private lemma velocity_cont {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (N : ℕ) :
    Continuous (fun z : ℝ × ℝ => velocity c N z.1 z.2) := by
  have ht : Continuous tangent :=
    (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
  exact ((contDiff_infty_iff_deriv.mp hc).2.continuous.comp continuous_snd).add
    ((continuous_fst.mul continuous_const).smul (ht.comp (continuous_const.mul continuous_snd)))

set_option maxHeartbeats 800000 in
private lemma speed_close {c : ℝ → E3} {M : ℝ} (hM : ∀ t, ‖deriv c t‖ ≤ M) (N : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) : |‖velocity c N r t‖-r*N| ≤ M := by
  have he : ‖(r*(N:ℝ)) • tangent (N*t)‖ = r*N := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),tangent_unit,mul_one]
  have h := abs_norm_sub_norm_le (velocity c N r t) ((r*(N:ℝ)) • tangent (N*t))
  simpa [velocity,he] using h.trans (by simpa [velocity] using hM t)

set_option maxHeartbeats 800000 in
private def mean (c : ℝ → E3) (N : ℕ) (r : ℝ) :=
  (∫ t in (0:ℝ)..period, ‖velocity c N r t‖)/period

set_option maxHeartbeats 800000 in
/-- One integer winding number serves all curves; the selected radius
sets the exact mean speed while every instantaneous speed stays near it. -/
theorem choose_radius {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) {M V : ℝ} (hM : 0 < M)
    (hbound : ∀ t, ‖deriv c t‖ ≤ M) (hV : 3*M < V) {N : ℕ} (hN : 0 < (N:ℝ)) :
    ∃ r ∈ Icc ((V-2*M)/N) ((V+2*M)/N), mean c N r = V ∧
      ∀ t, |‖velocity c N r t‖-V| ≤ 3*M := by
  let a := (V-2*M)/N
  let b := (V+2*M)/N
  have ha : 0 ≤ a := div_nonneg (by linarith) hN.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hN.le
  have ci : Continuous (mean c N) := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (velocity_cont hc N).norm 0 period).div_const _
  have est (r : ℝ) (hr : 0 ≤ r) : r*N-M ≤ mean c N r ∧ mean c N r ≤ r*N+M := by
    have hi : IntervalIntegrable (fun t => ‖velocity c N r t‖) volume 0 period :=
      (((velocity_cont hc N).norm).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have low := intervalIntegral.integral_mono_on period_pos.le (f := fun _ => r*N-M) intervalIntegrable_const hi
      (fun t _ => by linarith [(abs_le.mp (speed_close hbound N hr t)).1])
    have up := intervalIntegral.integral_mono_on period_pos.le hi (g := fun _ => r*N+M) intervalIntegrable_const
      (fun t _ => by linarith [(abs_le.mp (speed_close hbound N hr t)).2])
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at low up
    exact ⟨(le_div_iff₀ period_pos).mpr (by linarith),(div_le_iff₀ period_pos).mpr (by linarith)⟩
  have e₁ : a*N=V-2*M := div_mul_cancel₀ _ hN.ne'
  have e₂ : b*N=V+2*M := div_mul_cancel₀ _ hN.ne'
  obtain ⟨r,hr,hv⟩ := intermediate_value_Icc hab ci.continuousOn (show V ∈ Icc (mean c N a) (mean c N b) by
    constructor <;> linarith [(est a ha).2,(est b (ha.trans hab)).1])
  refine ⟨r,hr,hv,fun t => ?_⟩
  have h := abs_le.mp (speed_close hbound N (ha.trans hr.1) t)
  have h₁ := mul_le_mul_of_nonneg_right hr.1 hN.le
  have h₂ := mul_le_mul_of_nonneg_right hr.2 hN.le
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

set_option maxHeartbeats 800000 in
/-- Inverse normalized arclength. Positivity implies orientation preservation.
The time error is estimated over one period and extended by periodicity. -/
theorem inverse_arclength {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f period)
    {M V : ℝ} (hM : 0 < M) (hV : 3*M < V) (hc : ∀ t, |f t-V| ≤ 3*M)
    (hm : (∫ t in (0:ℝ)..period, f t)/period = V) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ StrictMono σ ∧ (∀ t, σ (t+period) = σ t+period) ∧
      (∀ t, |σ t-t| ≤ 3*M*period/V) ∧ ∀ t, HasDerivAt σ (V/f (σ t)) t := by
  let S (t : ℝ) := (∫ v in (0:ℝ)..t, f v)/V
  have hv : 0 < V := by linarith
  have hpos (t : ℝ) : 0 < f t := by linarith [(abs_le.mp (hc t)).1]
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := hf.continuous.intervalIntegrable _ _
  have hder (t : ℝ) : HasDerivAt S (f t/V) t :=
    (intervalIntegral.integral_hasDerivAt_right (hi 0 t) hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuous.continuousAt).div_const V
  have hS : ContDiff ℝ ∞ S := contDiff_infty_iff_deriv.mpr ⟨fun t => (hder t).differentiableAt,
    (funext (fun t => (hder t).deriv)) ▸ hf.div_const V⟩
  have hmono : StrictMono S := strictMono_of_deriv_pos (fun t => (hder t).deriv ▸ div_pos (hpos t) hv)
  have hshift (t : ℝ) : S (t+period) = S t+period := by
    have he := hp.intervalIntegral_add_eq_add 0 t hi
    simp only [zero_add] at he
    change (_ : ℝ)/V = _/V+_
    rw [he,(div_eq_iff period_pos.ne').mp hm]
    field_simp [hv.ne']
  let d (t : ℝ) := S t-t
  have hd (t : ℝ) : HasDerivAt d (f t/V-1) t := (hder t).sub (hasDerivAt_id t)
  have hdp : Periodic d period := fun t => by simp [d,hshift]
  have hzero : d 0 = 0 := by simp [d,S]
  have hbd (t : ℝ) : |d t| ≤ 3*M*period/V := by
    obtain ⟨u,hu,he⟩ := hdp.exists_mem_Ico₀ period_pos t
    have hvel (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv d s‖ ≤ 3*M/V := by
      rw [(hd s).deriv,Real.norm_eq_abs,show f s/V-1 = (f s-V)/V by field_simp,abs_div,abs_of_pos hv]
      exact div_le_div_of_nonneg_right (hc _) hv.le
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := d) (fun s _ => (hd s).differentiableAt)
      hvel (mem_univ 0) (mem_univ u)
    rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu.1] at h
    rw [he]
    exact h.trans ((mul_le_mul_of_nonneg_left hu.2.le (by positivity : 0 ≤ 3*M/V)).trans_eq (by ring))
  let B := 3*M*period/V
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbd 0)
  have hsur : Surjective S := by
    intro y
    have h₁ := (abs_le.mp (hbd (y-B))).2
    have h₂ := (abs_le.mp (hbd (y+B))).1
    change S (y-B)-(y-B) ≤ B at h₁
    change -B ≤ S (y+B)-(y+B) at h₂
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : y-B ≤ y+B) hS.continuous.continuousOn
      (show y ∈ Icc (S (y-B)) (S (y+B)) by constructor <;> linarith)
    exact ⟨x,hx⟩
  let e := hmono.orderIsoOfSurjective S hsur
  let σ := e.symm
  have hleft (x : ℝ) : σ (S x) = x := e.symm_apply_apply x
  have hright (x : ℝ) : S (σ x) = x := e.apply_symm_apply x
  have hσ : ContDiff ℝ ∞ σ := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    let x := σ t
    have heq : S x = t := hright t
    rw [←heq]
    have hfd := (hder x).hasFDerivAt_equiv (div_pos (hpos x) hv).ne'
    apply (hS.contDiffAt.to_localInverse hfd (by simp)).congr_of_eventuallyEq
    exact (hS.contDiffAt.hasStrictFDerivAt' hfd (by simp)).localInverse_unique (Eventually.of_forall hleft)
  refine ⟨σ,hσ,e.symm.strictMono,fun t => hmono.injective (by rw [hright,hshift,hright]),fun t => ?_,fun t => ?_⟩
  · have h := hbd (σ t)
    change |S (σ t)-σ t| ≤ _ at h
    simpa only [hright,abs_sub_comm t] using h
  · have h := (hder (σ t)).of_local_left_inverse (hσ.continuous.continuousAt (x := t)) (div_pos (hpos _) hv).ne'
      (Eventually.of_forall hright)
    simpa only [inv_div] using h

set_option maxHeartbeats 800000 in
private lemma d_period {f : ℝ → E3} (hp : Periodic f period) : Periodic (deriv f) period := by
  intro t
  have h := deriv_comp_add_const f period t
  rw [show (fun x => f (x+period)) = f from funext hp] at h
  exact h.symm

set_option maxHeartbeats 800000 in
/-- A common-speed approximation at the same physical time. The vertical
component of the new unit tangent stays strictly below 1/2 in absolute
value and therefore leaves room for a globally smooth periodic frame. -/
theorem approximate_one {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (hp : Periodic c period)
    {M V : ℝ} (hM : 0 < M) (hbound : ∀ t, ‖deriv c t‖ ≤ M) (hV : 5*M < V)
    {N : ℕ} (hN : 0 < (N:ℝ)) :
    ∃ q : ℝ → E3, ContDiff ℝ ∞ q ∧ Periodic q period ∧
      (∀ t, dist (q t) (c t) ≤ (V+2*M)/N+3*M^2*period/V) ∧
      (∀ t, ‖deriv q t‖ = V) ∧ ∀ t, |deriv q t 2| < V/2 := by
  have hv : 0 < V := by linarith
  obtain ⟨r,hr,hm,hs⟩ := choose_radius hc hM hbound (by linarith : 3*M < V) hN
  have hrp : 0 ≤ r := (div_nonneg (by linarith) hN.le).trans hr.1
  let u := dither c N r
  have hu : ContDiff ℝ ∞ u := dither_smooth hc N r
  have hup : Periodic u period := dither_period hp N r
  let f (t : ℝ) := ‖velocity c N r t‖
  have he (t : ℝ) : deriv u t = velocity c N r t := (dither_jet hc N r t).deriv
  have hpos (t : ℝ) : 0 < f t := by change 0 < ‖velocity c N r t‖; linarith [(abs_le.mp (hs t)).1]
  have hf : ContDiff ℝ ∞ f := by
    have hvel : ContDiff ℝ ∞ (velocity c N r) := (funext he) ▸ (contDiff_infty_iff_deriv.mp hu).2
    exact hvel.norm ℝ (fun t => norm_pos_iff.mp (hpos t))
  have hfp : Periodic f period := fun t => by
    change ‖velocity c N r (t+period)‖ = _
    rw [←he,d_period hup,he]
  obtain ⟨σ,hσ,_,hσp,hclose,hσd⟩ := inverse_arclength hf hfp hM (by linarith : 3*M < V) hs hm
  let q := u ∘ σ
  have hq (t : ℝ) : HasDerivAt q ((V/f (σ t)) • velocity c N r (σ t)) t :=
    (dither_jet hc N r (σ t)).scomp t (hσd t)
  refine ⟨q,hu.comp hσ,fun t => by simp only [q,Function.comp_apply,hσp]; exact hup _,fun t => ?_,fun t => ?_,fun t => ?_⟩
  · have hd := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := c) (fun s _ => hc.differentiable (by simp) s)
      (fun s _ => hbound s) (mem_univ t) (mem_univ (σ t))
    rw [Real.norm_eq_abs] at hd
    have h₁ : dist (q t) (c (σ t)) = r := by
      simp [q,u,dither,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hrp,circle_unit]
    calc
      _ ≤ dist (q t) (c (σ t))+dist (c (σ t)) (c t) := dist_triangle _ _ _
      _ ≤ r+M*(3*M*period/V) := by rw [h₁,dist_eq_norm]; exact add_le_add le_rfl (hd.trans
          (mul_le_mul_of_nonneg_left (hclose t) hM.le))
      _ ≤ _ := by linarith [hr.2,show M*(3*M*period/V)=3*M^2*period/V by ring]
  · rw [(hq t).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hv (hpos _))]
    exact div_mul_cancel₀ _ (hpos _).ne'
  · rw [(hq t).deriv]
    have hs₂ : velocity c N r (σ t) 2 = deriv c (σ t) 2 := by simp [velocity,tangent_vertical]
    change |(V/f (σ t))*velocity c N r (σ t) 2| < _
    rw [hs₂,abs_mul,abs_of_pos (div_pos hv (hpos _))]
    have hv₂ : |deriv c (σ t) 2| ≤ M := (PiLp.norm_apply_le (deriv c (σ t)) 2).trans (hbound _)
    have hlow : 2*M < f (σ t) := by change 2*M < ‖velocity c N r (σ t)‖; linarith [(abs_le.mp (hs (σ t))).1]
    calc
      _ ≤ V/f (σ t)*M := mul_le_mul_of_nonneg_left hv₂ (div_pos hv (hpos _)).le
      _ < _ := by rw [div_mul_eq_mul_div,(div_lt_iff₀ (hpos _))]; nlinarith [mul_lt_mul_of_pos_left hlow hv]

set_option maxHeartbeats 800000 in
private lemma velocity_bound {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (hp : Periodic c period) :
    ∃ M ≥ (0:ℝ), ∀ t, ‖deriv c t‖ ≤ M := by
  have cont := (contDiff_infty_iff_deriv.mp hc).2.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := period)).bddAbove_image cont.norm.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  obtain ⟨u,hu,he⟩ := (d_period hp).exists_mem_Ico₀ period_pos t
  rw [he]
  exact (hM (mem_image_of_mem _ ⟨hu.1,hu.2.le⟩)).trans (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- A finite separated family can share one speed and remain separated,
with arbitrary uniform same-time error on the entire real time line. -/
theorem common_speed {ι : Type*} [Fintype ι] (c : ι → ℝ → E3) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hp : ∀ i, Periodic (c i) period) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t i l, i ≠ l → δ ≤ dist (c i t) (c l t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V > (0:ℝ), ∃ q : ι → ℝ → E3, (∀ i, ContDiff ℝ ∞ (q i) ∧ Periodic (q i) period) ∧
      (∀ t i, dist (q i t) (c i t) < ε) ∧ (∀ t i l, i ≠ l → δ/2 ≤ dist (q i t) (q l t)) ∧
      (∀ i t, ‖deriv (q i) t‖ = V) ∧ ∀ i t, |deriv (q i) t 2| < V/2 := by
  classical
  let e := min ε (δ/4)
  have he : 0 < e := lt_min hε (by positivity)
  choose m mh mb using fun i => velocity_bound (hc i) (hp i)
  let M := 1+∑ i, m i
  have hM : 0 < M := by dsimp [M]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => mh i)]
  have hb (i : ι) (t : ℝ) : ‖deriv (c i) t‖ ≤ M := by
    have h := Finset.single_le_sum (fun l _ => mh l) (Finset.mem_univ i)
    exact (mb i t).trans (by dsimp [M]; linarith)
  let V := max (5*M) (6*M^2*period/e)+1
  have hvM : 5*M < V := by dsimp [V]; linarith [le_max_left (5*M) (6*M^2*period/e)]
  have hv : 0 < V := by linarith
  have hsmall : 3*M^2*period/V < e/2 := by
    have h : 6*M^2*period/e < V := by dsimp [V]; linarith [le_max_right (5*M) (6*M^2*period/e)]
    rw [div_lt_iff₀ he] at h
    rw [div_lt_iff₀ hv]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(V+2*M)/e)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hrad : (V+2*M)/N < e/2 := by
    rw [div_lt_iff₀ he] at hN
    rw [div_lt_iff₀ hn]; linarith
  choose q hq hper hcl hspd hvert using fun i => approximate_one (hc i) (hp i) hM (hb i) hvM hn
  have hnear (i : ι) (t : ℝ) : dist (q i t) (c i t) < e := by linarith [hcl i t]
  refine ⟨V,hv,q,fun i => ⟨hq i,hper i⟩,fun t i => (hnear i t).trans_le (min_le_left _ _),fun t i l hil => ?_,hspd,hvert⟩
  have hu := dist_triangle (c i t) (q i t) (c l t)
  have hw := dist_triangle (q i t) (q l t) (c l t)
  rw [dist_comm (c i t) (q i t)] at hu
  have hel : e ≤ δ/4 := min_le_right _ _
  linarith [hnear i t,hnear l t,hel,hsep t i l hil]

set_option maxHeartbeats 800000 in
/-- The half-turn around the bisector of the north axis and the unit tangent.
In three dimensions this line reflection has determinant +1. -/
def frame (u : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ {axis 2+u}).reflection

set_option maxHeartbeats 800000 in
lemma axis_unit (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

set_option maxHeartbeats 800000 in
lemma bisector_ne {u : E3} (hu : |u 2| < 1/2) : axis 2+u ≠ 0 := by
  intro h
  have hz := congrArg (fun x : E3 => x 2) h
  change (axis 2) 2+u 2=0 at hz
  simp [axis] at hz
  linarith [(abs_lt.mp hu).1]

set_option maxHeartbeats 800000 in
theorem frame_north {u : E3} (hunit : ‖u‖ = 1) (hu : |u 2| < 1/2) : frame u (axis 2) = u := by
  let a := axis 2
  have aa : ⟪a,a⟫ = 1 := by simp [a,axis_unit]
  have uu : ⟪u,u⟫ = 1 := by simp [hunit]
  have hc : ‖a+u‖^2 = 2*⟪a+u,a⟫ := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,inner_add_left,aa,uu,real_inner_comm a u]
    ring
  have hne := (norm_ne_zero_iff.mpr (bisector_ne hu))
  change (Submodule.span ℝ {a+u}).reflection a = u
  rw [Submodule.reflection_singleton_apply]
  have he : 2*(⟪a+u,a⟫/‖a+u‖^2)=1 := by
    rw [mul_div_assoc',div_eq_one_iff_eq (pow_ne_zero _ hne),hc]
  change (2:ℕ) • ((⟪a+u,a⟫/‖a+u‖^2) • (a+u))-a = u
  rw [two_nsmul,←add_smul,←two_mul,he,one_smul,add_sub_cancel_left]

set_option maxHeartbeats 800000 in
theorem frame_det {u : E3} (hu : |u 2| < 1/2) : LinearMap.det (frame u).toLinearMap = 1 := by
  let K := Submodule.span ℝ {axis 2+u}
  have h₁ : Module.finrank ℝ K = 1 := finrank_span_singleton (bisector_ne hu)
  have h₂ := K.finrank_add_finrank_orthogonal
  have hthree : Module.finrank ℝ E3 = 3 := by simp [E3]
  have horth : Module.finrank ℝ Kᗮ = 2 := by omega
  change LinearMap.det K.reflection.toLinearMap = _
  rw [K.det_reflection,horth]; norm_num

set_option maxHeartbeats 800000 in
theorem smooth_frame {u : ℝ → E3} (hu : ContDiff ℝ ∞ u) (hz : ∀ t, |u t 2| < 1/2) :
    ContDiff ℝ ∞ (fun z : ℝ × E3 => frame (u z.1) z.2) := by
  let a (z : ℝ × E3) := axis 2+u z.1
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (hu.comp contDiff_fst)
  have hd := (ha.inner ℝ contDiff_snd).div (ha.norm_sq ℝ) (fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr (bisector_ne (hz z.1))))
  simp only [frame,Submodule.reflection_singleton_apply]
  exact (((hd.smul ha).const_smul (2:ℕ)).sub contDiff_snd)

set_option maxHeartbeats 800000 in
/-- Produce same-time approximations with smooth periodic oriented frames
for the actual material samples in the catalog. The frames are their own
inverses, so the inverse coordinate maps are jointly smooth as well. -/
theorem material_frames {ι : Type*} [Fintype ι] (x : ι → E3) (hx : Injective x)
    {H : ℝ × E3 → E3} (hH : ContDiff ℝ ∞ H) (hinj : ∀ t, Injective (fun y => H (t,y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V > (0:ℝ), ∃ q : ι → ℝ → E3, ∃ R : ι → ℝ → E3 ≃ₗᵢ[ℝ] E3,
      (∀ i, ContDiff ℝ ∞ (q i) ∧ Periodic (q i) period) ∧
      (∀ i t, t ∈ Icc (0:ℝ) 1 → dist (q i t) (H (t,x i)) < ε) ∧
      (∃ δ > (0:ℝ), ∀ t i j, i ≠ j → δ ≤ dist (q i t) (q j t)) ∧
      (∀ i, Periodic (R i) period ∧ ContDiff ℝ ∞ (fun z : ℝ × E3 => R i z.1 z.2)) ∧
      ∀ i t, deriv (q i) t = V • R i t (axis 2) ∧ |R i t (axis 2) 2| < 1/2 ∧
        (R i t).symm = R i t ∧ LinearMap.det (R i t).toLinearMap = 1 := by
  let c (i : ι) (t : ℝ) := H (clock t,x i)
  have hc (i : ι) : ContDiff ℝ ∞ (c i) := hH.comp (clock_smooth.prodMk contDiff_const)
  have hp (i : ι) : Periodic (c i) period := fun t => by simp [c,clock_period t]
  obtain ⟨δ,hδ,hs⟩ := track_separation c (fun i => (hc i).continuous) hp
    (fun t _ _ h => hx (hinj (clock t) h))
  obtain ⟨V,hV,q,hq,he,hsep,hsp,hvert⟩ := common_speed c hc hp hδ hs hε
  let u (i : ι) (t : ℝ) := V⁻¹ • deriv (q i) t
  have hu (i : ι) : ContDiff ℝ ∞ (u i) := (contDiff_const (c := V⁻¹)).smul (contDiff_infty_iff_deriv.mp (hq i).1).2
  have hunit (i : ι) (t : ℝ) : ‖u i t‖ = 1 := by
    simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hV,hsp,hV.ne']
  have hz (i : ι) (t : ℝ) : |u i t 2| < 1/2 := by
    change |V⁻¹ * deriv (q i) t 2| < _
    rw [abs_mul,abs_inv,abs_of_pos hV,inv_mul_eq_div,div_lt_iff₀ hV]
    linarith [hvert i t]
  refine ⟨V,hV,q,fun i t => frame (u i t),hq,fun i t ht => ?_,⟨δ/2,by positivity,hsep⟩,fun i => ?_,fun i t => ?_⟩
  · simpa [c,clock_matches ht] using he t i
  · exact ⟨fun t => by simp only [u,d_period (hq i).2 t],smooth_frame (hu i) (hz i)⟩
  · rw [frame_north (hunit i t) (hz i t)]
    exact ⟨by simp [u,smul_smul,hV.ne'],hz i t,Submodule.reflection_symm,frame_det (hz i t)⟩

end KGCommonSpeed
end



/-! A fixed nonzero smooth southern aperture for a common speed. Its first
azimuthal mode transforms by the carrier phase under axial rotations. -/
noncomputable section
namespace KGAperture
open KGCommonSpeed KGSignal OMA.S_mo_495160 Set Function Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate

set_option maxHeartbeats 800000 in
def xy (z : E3) := Complex.mk (z 0) (z 1)
set_option maxHeartbeats 800000 in
def xyz (p : ℂ) (h : ℝ) := p.re • axis 0 + p.im • axis 1 + h • axis 2

@[simp] lemma xyz0 (p : ℂ) (h : ℝ) : xyz p h 0 = p.re := by simp [xyz,axis]
@[simp] lemma xyz1 (p : ℂ) (h : ℝ) : xyz p h 1 = p.im := by simp [xyz,axis]
@[simp] lemma xyz2 (p : ℂ) (h : ℝ) : xyz p h 2 = h := by simp [xyz,axis]
@[simp] lemma xy_xyz (p : ℂ) (h : ℝ) : xy (xyz p h) = p := by apply Complex.ext <;> simp [xy]
@[simp] lemma xyz_xy (z : E3) : xyz (xy z) (z 2) = z := by ext i; fin_cases i <;> simp [xy]
set_option maxHeartbeats 800000 in
lemma xyz_norm (p : ℂ) (h : ℝ) : ‖xyz p h‖^2 = ‖p‖^2+h^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  simp; ring

set_option maxHeartbeats 800000 in
lemma xy_smooth : ContDiff ℝ ∞ xy := Complex.equivRealProdCLM.symm.contDiff.comp
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff)

set_option maxHeartbeats 800000 in
lemma xyz_smooth : ContDiff ℝ ∞ (fun z : ℂ × ℝ => xyz z.1 z.2) :=
  (((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

set_option maxHeartbeats 800000 in
def length (q : ℂ) := Real.sqrt (1+‖q‖^2)
set_option maxHeartbeats 800000 in
lemma length_pos (q : ℂ) : 0 < length q := by unfold length; positivity
set_option maxHeartbeats 800000 in
lemma length_sq (q : ℂ) : length q ^ 2 = 1+‖q‖^2 := Real.sq_sqrt (by positivity)
set_option maxHeartbeats 800000 in
lemma length_smooth : ContDiff ℝ ∞ length :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun q => by positivity)

set_option maxHeartbeats 800000 in
def south (q : ℂ) := (length q)⁻¹ • xyz q (-1)

set_option maxHeartbeats 800000 in
lemma south_smooth : ContDiff ℝ ∞ south := (length_smooth.inv (fun q => (length_pos q).ne')).smul
  (xyz_smooth.comp (contDiff_id.prodMk contDiff_const))
set_option maxHeartbeats 800000 in
lemma south_unit (q : ℂ) : ‖south q‖ = 1 := by
  have h := xyz_norm q (-1)
  have hL : ‖xyz q (-1)‖ = length q := by nlinarith [length_sq q,length_pos q,norm_nonneg (xyz q (-1))]
  simp [south,norm_smul,Real.norm_eq_abs,abs_of_pos (length_pos q),hL,(length_pos q).ne']

set_option maxHeartbeats 800000 in
def bump (q : ℂ) := Real.smoothTransition (1-16*‖q‖^2)
set_option maxHeartbeats 800000 in
lemma bump_smooth : ContDiff ℝ ∞ bump := Real.smoothTransition.contDiff.comp
  (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ)))
set_option maxHeartbeats 800000 in
lemma bump_nonneg (q : ℂ) : 0 ≤ bump q := Real.smoothTransition.nonneg _
set_option maxHeartbeats 800000 in
lemma bump_zero {q : ℂ} (h : 1/4 ≤ ‖q‖) : bump q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg (‖q‖-1/4)])
set_option maxHeartbeats 800000 in
lemma bump_compact : HasCompactSupport bump := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (1/4:ℝ))
  intro q h
  apply bump_zero
  simpa [Metric.mem_closedBall,dist_zero_right] using le_of_lt (lt_of_not_ge (show ¬‖q‖ ≤ 1/4 by simpa using h))

set_option maxHeartbeats 800000 in
def aperture (q : ℂ) := (bump q:ℂ)*(Complex.I*q)
set_option maxHeartbeats 800000 in
lemma aperture_smooth : ContDiff ℝ ∞ aperture :=
  (Complex.ofRealCLM.contDiff.comp bump_smooth).mul (contDiff_const.mul contDiff_id)
set_option maxHeartbeats 800000 in
lemma aperture_compact : HasCompactSupport aperture := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (1/4:ℝ))
  intro q h
  have hh : 1/4 < ‖q‖ := by simpa using h
  simp [aperture,bump_zero hh.le]

set_option maxHeartbeats 800000 in
def phase (V : ℝ) (z : E3) (q : ℂ) := (z 2-(conj q*xy z).re)/(length q+V)

set_option maxHeartbeats 800000 in
lemma inner_xyz (p : ℂ) (h : ℝ) (z : E3) : ⟪xyz p h,z⟫ = (conj p*xy z).re+h*z 2 := by
  simp [xyz,axis,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,xy,Complex.mul_re]

set_option maxHeartbeats 800000 in
/-- The reference exponent is the physical retarded-time phase for the
southern direction at common velocity V e3. -/
theorem retarded_phase {V : ℝ} (hv : 0 < V) (q : ℂ) (z : E3) :
    -⟪south q,z⟫/(1-⟪south q,V • axis 2⟫) = phase V z q := by
  have h := length_pos q
  simp [south,axis,real_inner_smul_left,real_inner_smul_right,EuclideanSpace.inner_single_right,inner_xyz,phase]
  field_simp
  ring

set_option maxHeartbeats 800000 in
def cis (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
set_option maxHeartbeats 800000 in
def profile (V : ℝ) (z : E3) := ∫ q : ℂ, aperture q*cis (phase V z q)
set_option maxHeartbeats 800000 in
def spin (a : Circle) (z : E3) := xyz ((a:ℂ)*xy z) (z 2)

set_option maxHeartbeats 800000 in
lemma spin_norm (a : Circle) (z : E3) : ‖spin a z‖ = ‖z‖ := by
  have h := xyz_norm (a*xy z) (z 2)
  have h' := xyz_norm (xy z) (z 2)
  rw [xyz_xy] at h'
  simp only [norm_mul,Circle.norm_coe,one_mul] at h
  change ‖xyz _ _‖ = _
  nlinarith [norm_nonneg (xyz ((a:ℂ)*xy z) (z 2)),norm_nonneg z]

set_option maxHeartbeats 800000 in
theorem equivariant (V : ℝ) (a : Circle) (z : E3) : profile V (spin a z) = (a:ℂ)*profile V z := by
  let f (p : ℂ) := aperture p*cis (phase V (spin a z) p)
  have hm := (rotation a).measurePreserving
  have hi := hm.integral_comp (rotation a).toHomeomorph.measurableEmbedding f
  change (∫ q, f q) = _
  rw [←hi]
  unfold profile
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hn : ‖(a:ℂ)*q‖ = ‖q‖ := by rw [norm_mul,Circle.norm_coe,one_mul]
  have he : conj ((a:ℂ)*q)*((a:ℂ)*xy z) = conj q*xy z := by
    rw [map_mul]
    calc
      _ = (conj (a:ℂ)*(a:ℂ))*(conj q*xy z) := by ring
      _ = _ := by rw [mul_comm (conj (a:ℂ)),Complex.mul_conj,Circle.normSq_coe]; simp
  simp only [f,rotation_apply,aperture,bump,length,phase,spin,xy_xyz,xyz2,hn,he]
  ring

set_option maxHeartbeats 800000 in
/-- The center is a positive sign witness once the positive background
is added; the oscillatory part itself vanishes there. -/
theorem center (V : ℝ) : profile V 0 = 0 := by
  have h := equivariant V (-1) 0
  have he : spin (-1) 0 = 0 := by ext i; fin_cases i <;> simp [spin,xy]
  rw [he] at h
  have he' : profile V 0 = -profile V 0 := by simpa using h
  linear_combination he' / 2

set_option maxHeartbeats 800000 in
lemma qphase (V : ℝ) (q : ℂ) : phase V (axis 0) q = -(q.re/(length q+V)) := by
  simp [phase,axis,xy,Complex.mul_re,neg_div]

set_option maxHeartbeats 800000 in
private lemma integrable_kernel {V : ℝ} (hV : 0 < V) (z : E3) :
    Integrable (fun q => aperture q*cis (phase V z q)) := by
  have hd : Continuous (fun q => length q+V) := length_smooth.continuous.add continuous_const
  have hn : Continuous (fun q : ℂ => (conj q*xy z).re) := Complex.continuous_re.comp (continuous_star.mul continuous_const)
  have hp : Continuous (fun q => phase V z q) := (continuous_const.sub hn).div hd (fun q => (add_pos (length_pos q) hV).ne')
  have he : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact (aperture_smooth.continuous.mul (he.comp hp)).integrable_of_hasCompactSupport aperture_compact.mul_right

set_option maxHeartbeats 800000 in
/-- The first azimuthal mode has a strictly positive real value at the
explicit unit transverse displacement e1, for every positive speed. -/
theorem positive {V : ℝ} (hV : 0 < V) : 0 < (profile V (axis 0)).re := by
  let w (q : ℂ) := q.re/(length q+V)
  let g (q : ℂ) := bump q*(q.re*Real.sin (w q))
  let f (q : ℂ) := (aperture q*cis (phase V (axis 0) q)).re
  have hden (q : ℂ) : 0 < length q+V := add_pos (length_pos q) hV
  have hw : Continuous w := Complex.continuous_re.div (length_smooth.continuous.add continuous_const) (fun q => (hden q).ne')
  have hg : Continuous g := bump_smooth.continuous.mul (Complex.continuous_re.mul (Real.continuous_sin.comp hw))
  have hwb (q : ℂ) : |w q| < 1 := by
    have hq : ‖q‖ < length q := by nlinarith [length_sq q,length_pos q,norm_nonneg q]
    rw [show |w q| = |q.re|/(length q+V) by dsimp only [w]; rw [abs_div,abs_of_pos (hden q)],div_lt_one (hden q)]
    linarith [Complex.abs_re_le_norm q]
  have hqpos : 0 < ∫ q : ℂ, g q := by
    apply hg.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1/8:ℂ)) bump_compact.mul_right
    · intro q
      apply mul_nonneg (bump_nonneg _)
      have hh := abs_lt.mp (hwb q)
      by_cases h : 0 ≤ q.re
      · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg h (hden _).le) (by linarith [Real.pi_gt_three,hh.2]))
      · apply mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h)
        have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hden _).le) : 0 ≤ -w q)
          (by linarith [Real.pi_gt_three,hh.1])
        simpa using hneg
    · apply ne_of_gt
      have hq : 0 < ((1/8:ℂ)).re := by norm_num
      have hnorm : ‖(1/8:ℂ)‖ = 1/8 := by norm_num
      have hstep : 0 < bump (1/8:ℂ) := Real.smoothTransition.pos_of_pos (by rw [hnorm]; norm_num)
      exact mul_pos hstep (mul_pos hq (Real.sin_pos_of_pos_of_lt_pi (div_pos hq (hden _))
        (by linarith [(abs_lt.mp (hwb (1/8:ℂ))).2,Real.pi_gt_three])))
  have hi : Integrable f := (integrable_kernel hV (axis 0)).re
  have hadd (q : ℂ) : f q+f (-q) = 2*g q := by
    have hre (s : ℝ) : (cis s).re = Real.cos s := Complex.exp_ofReal_mul_I_re s
    have him (s : ℝ) : (cis s).im = Real.sin s := Complex.exp_ofReal_mul_I_im s
    simp [f,g,aperture,qphase,length,bump,w,Complex.mul_re,Complex.mul_im,hre,him]
    ring_nf
    simp only [Real.cos_neg,Real.sin_neg]
    ring
  have h : (∫ q : ℂ, f q)+(∫ q : ℂ, f q) = 2*∫ q : ℂ, g q := by
    calc
      _ = (∫ q : ℂ, f q)+(∫ q : ℂ, f (-q)) := by rw [integral_neg_eq_self]
      _ = ∫ q : ℂ, f q+f (-q) := (integral_add hi hi.comp_neg).symm
      _ = _ := by simp_rw [hadd]; rw [integral_const_mul]
  have he : (profile V (axis 0)).re = ∫ q : ℂ, f q := (integral_re (integrable_kernel hV (axis 0))).symm
  rw [he]
  linarith

end KGAperture
end



/-! Fourier estimates for the constructed periodic signal. -/
noncomputable section
namespace KGSignal.PeriodicPhase
open Function Filter Set MeasureTheory AddCircle
open scoped Topology ContDiff
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable (F : PeriodicPhase P)

private lemma periodic_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hp : Periodic f T) (q : ℕ) : Periodic (iteratedDeriv q f) T := by
  have h := iteratedDeriv_comp_add_const q f T
  rw [show (fun z => f (z+T)) = f from funext hp] at h
  exact fun s => (congrFun h s).symm

private lemma each_bound {K : Set P} (hK : IsCompact K) (q : ℕ) (j : ℤ)
    {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) :
    ∃ C ≥ (0:ℝ), ∀ (k s : ℝ) (p : P), s ∈ Icc 0 F.T → p ∈ K →
    ‖iteratedDeriv q (fun r => F.piece (modulate A k) j (r,p)) s‖ ≤ C*(1+|k|)^q := by
  let a := F.piece A j
  obtain ⟨C,hC,hb⟩ := KGFourierBand.carrier_derivative_bound (F.smooth_inv (F.center j))
    (isCompact_Icc.prod hK) q a (F.smooth_piece ha j)
  refine ⟨C,hC,fun k s p hs hp => ?_⟩
  have he : (fun r => F.piece (modulate A k) j (r,p)) = KGFourierBand.carrier a (F.τ j) k p := by
    ext r; simp [a,piece,modulate,KGFourierBand.carrier,mul_assoc]
  rw [he]
  exact hb k (s,p) ⟨hs,hp⟩

/-- The full glued signal has the uniform C^q time bound, for all integer
frequencies, all real times and a compact parameter set. -/
theorem signal_jet_bound {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = 2*Real.pi) (q : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (k : ℤ) (s : ℝ) (p : P), p ∈ K →
    ‖iteratedDeriv q (fun r => F.signal (modulate A k) (r,p)) s‖ ≤ C*(1+|(k:ℝ)|)^q := by
  choose C hC hbd using fun j => F.each_bound hK q j ha
  let b := F.window (F.T+1)
  refine ⟨∑ j ∈ b, C j,Finset.sum_nonneg (fun j _ => hC j),fun k s p hpk => ?_⟩
  obtain ⟨u,hu,he⟩ := (periodic_iter (F.periodic_signal (F.modulate_period hp hT k) p) q).exists_mem_Ico₀ F.T_pos s
  rw [he]
  have hu' : |u| < F.T+1 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
  have hloc : (fun r => F.signal (modulate A k) (r,p)) =ᶠ[𝓝 u]
      (fun r => ∑ j ∈ b, F.piece (modulate A k) j (r,p)) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hu'] with v hv
    exact F.signal_eq_window (F.modulate_active hA k) hv.le
  rw [hloc.iteratedDeriv_eq q,iteratedDeriv_fun_sum]
  · calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ j ∈ b, C j*(1+|(k:ℝ)|)^q := Finset.sum_le_sum
        (fun j _ => hbd j k u p ⟨hu.1,hu.2.le⟩ hpk)
      _ = _ := (Finset.sum_mul ..).symm
  · intro j _
    exact (((F.smooth_piece (modulate_smooth ha k) j).comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

local instance : Fact (0 < KGFourierBand.period) := ⟨by dsimp [KGFourierBand.period]; positivity⟩

def spectrum {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) (hT : F.T = KGFourierBand.period) (k : ℤ) (p : P) :
    C(AddCircle KGFourierBand.period, ℂ) :=
  ⟨((hT ▸ F.periodic_signal (F.modulate_period hp hT k) p) :
    Periodic (fun s => F.signal (modulate A k) (s,p)) KGFourierBand.period).lift,
    continuous_coinduced_dom.mpr ((F.smooth_signal (modulate_smooth ha k) (F.modulate_active hA k)).continuous.comp
      (continuous_id.prodMk continuous_const))⟩

/-- Uniform high-frequency tail for the Fourier coefficients of the signal. -/
theorem high_modes {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = KGFourierBand.period) (q : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (k l : ℤ) (p : P), p ∈ K →
    |(l:ℝ)|^q * ‖fourierCoeff (F.spectrum ha hA hp hT k p) l‖ ≤ C*(1+|(k:ℝ)|)^q := by
  obtain ⟨C,hC,hb⟩ := F.signal_jet_bound hK ha hA hp hT q
  refine ⟨C,hC,fun k l p hpk => ?_⟩
  let f (s : ℝ) := F.signal (modulate A k) (s,p)
  have hs : ContDiff ℝ ∞ f := (F.smooth_signal (modulate_smooth ha k) (F.modulate_active hA k)).comp
    (contDiff_id.prodMk contDiff_const)
  have hper : Periodic f KGFourierBand.period := hT ▸ F.periodic_signal (F.modulate_period hp hT k) p
  let jet (q : ℕ) : C(AddCircle KGFourierBand.period, ℂ) :=
    ⟨(periodic_iter hper q).lift,continuous_coinduced_dom.mpr
      (hs.continuous_iteratedDeriv q (WithTop.coe_le_coe.mpr le_top))⟩
  have hzero : jet 0 = F.spectrum ha hA hp hT k p := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | _ s => exact congrFun (iteratedDeriv_zero (f := f)) s
  rw [←hzero]
  apply KGFourierBand.coefficient_tail jet _ q l (by positivity)
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | _ s => exact hb k s p hpk
  · intro j s
    change HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f s) s
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) s).hasDerivAt

omit [CompleteSpace P] in
private lemma lift_matches_near {A : ℝ × P → ℂ} (hA : F.Active A) {a t : ℝ} {p : P}
    (hw : weight F.h (t-a) ≠ 0) (ha : A (t,p) ≠ 0) :
    (fun r => F.lift a (r,p)) =ᶠ[𝓝 t] fun r => F.g (r,p) := by
  have ht := weight_support F.hpos hw
  have hD := hA t p ha
  have ho := (abs_le.mp (F.osc a t p (by linarith [F.hpos]))).2
  have hgate : F.gate a p = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ F.dpos).mpr (by linarith))
  have hn : ∀ᶠ r in 𝓝 t, |r-a| < F.h :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt continuousAt_const ht
  filter_upwards [hn] with r hr
  simp [Phase.lift,hgate,clip_eq F.hpos hr.le]

omit [CompleteSpace P] in
private lemma change_piece {A : ℝ × P → ℂ} (hA : F.Active A) (p : P)
    (j : ℤ) (v : ℝ → ℂ) :
    (∫ s, v s * F.piece A j (s,p)) = ∫ t,
      (weight F.h (t-F.center j):ℂ) * ((F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p)) := by
  let f := fun t => F.lift (F.center j) (t,p)
  have hs : ContDiff ℝ ∞ f := (F.smooth_lift _).comp (contDiff_id.prodMk contDiff_const)
  have hi := (F.bijective_lift (F.center j) p).2
  have hm : Monotone f := (strictMono_of_deriv_pos (fun t => F.dpos.trans_le (F.lift_deriv_bound _ t p))).monotone
  have hc := integral_image_eq_integral_deriv_smul_of_monotoneOn (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun t _ => ((hs.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt)
    (hm.monotoneOn _) (fun s => v s * F.piece A j (s,p))
  rw [image_univ,hi.range_eq,setIntegral_univ,setIntegral_univ] at hc
  rw [hc]
  apply integral_congr_ae
  filter_upwards with t
  have hit : F.τ j (f t,p) = t := F.inv_lift _ t p
  simp only [piece,hit,Complex.real_smul]
  by_cases hw : weight F.h (t-F.center j) = 0
  · simp [hw]
  by_cases ha : A (t,p) = 0
  · simp [ha]
  have he := F.lift_matches_near hA hw ha
  have hder : deriv f t = F.D (t,p) := he.deriv_eq.trans (F.derivative t p).deriv
  rw [hder,show f t = F.g (t,p) from he.self_of_nhds]; ring

/-- Exact weak change of variables. Each supported lifted root contributes
with multiplicity one, so the physical density has the original Jacobian D. -/
theorem weak_pushforward {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (p : P) {v : ℝ → ℂ} (hv : Continuous v) {R : ℝ} (hR : ∀ s, v s ≠ 0 → |s| ≤ R) :
    (∫ s, v s * F.signal A (s,p)) = ∫ t, (F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p) := by
  let b := F.window R
  have hcv : HasCompactSupport v := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    (fun x hx => by by_contra h; exact hx (abs_le.mp (hR x h)))
  have hleft : (fun s => v s*F.signal A (s,p)) = fun s => ∑ j ∈ b, v s*F.piece A j (s,p) := by
    funext s
    by_cases h : v s = 0
    · simp [h]
    rw [F.signal_eq_window hA (hR s h),Finset.mul_sum]
  let B (t : ℝ) := (F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p)
  have hB : Continuous B :=
    ((Complex.continuous_ofReal.comp (F.smooth_D.continuous.comp (continuous_id.prodMk continuous_const))).mul
      (hv.comp (F.smooth_g.continuous.comp (continuous_id.prodMk continuous_const)))).mul
        (ha.continuous.comp (continuous_id.prodMk continuous_const))
  have hi (j : ℤ) : Integrable (fun t => (weight F.h (t-F.center j):ℂ)*B t) := by
    have hs : HasCompactSupport (fun t : ℝ => (weight F.h (t-F.center j):ℂ)) :=
      HasCompactSupport.intro (isCompact_Icc (a := F.center j-F.h) (b := F.center j+F.h)) (by
        intro t ht
        by_contra h
        have hw := abs_lt.mp (weight_support F.hpos (t := t-F.center j) (by exact_mod_cast h))
        exact ht ⟨by linarith,by linarith⟩)
    exact ((Complex.continuous_ofReal.comp ((weight_smooth F.h).continuous.comp
      (continuous_id.sub continuous_const))).mul hB).integrable_of_hasCompactSupport hs.mul_right
  rw [hleft,integral_finsetSum]
  · simp_rw [F.change_piece hA p _ v]
    change (∑ j ∈ b, ∫ t, (weight F.h (t-F.center j):ℂ)*B t) = _
    rw [←integral_finsetSum _ (fun j _ => hi j)]
    apply integral_congr_ae
    filter_upwards with t
    change (∑ j ∈ b, (weight F.h (t-F.center j):ℂ)*B t) = B t
    by_cases h : B t = 0
    · simp [h]
    have hparts := mul_ne_zero_iff.mp h
    have hv' := (mul_ne_zero_iff.mp hparts.1).2
    have hf (j : ℤ) (hj : j ∉ b) : weight F.h (t-F.center j) = 0 := by
      by_contra hw
      have hi := F.τ_on_root hA (j := j) (s := F.g (t,p)) rfl hparts.2 hw
      apply hj
      apply F.piece_window hA (z := (F.g (t,p),p)) (hR _ hv')
      simp only [piece,hi]
      exact mul_ne_zero (by exact_mod_cast hw) hparts.2
    have he : (∑' j : ℤ, weight F.h (t-F.center j)) = ∑ j ∈ b, weight F.h (t-F.center j) := tsum_eq_sum hf
    rw [←Finset.sum_mul,←Complex.ofReal_sum,←he]
    rw [show (∑' j : ℤ, weight F.h (t-F.center j)) = 1 from grid_partition F.hpos t]
    simp
  · intro j _
    exact (hv.mul ((F.smooth_piece ha j).continuous.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport hcv.mul_right

/-- Folding a real lift into one period with the smooth partition. The
telescoping boundary strips also work for phases g that reverse direction. -/
theorem fold_weight {g : ℝ → ℝ} {b : ℝ → ℂ} {T C : ℝ} (hT : 0 < T)
    (hg : Continuous g) (hb : Continuous b) (hp : Periodic b T)
    (hg' : ∀ t, g (t+T) = g t+T) (hC : ∀ t, |t-g t| ≤ C) :
    (∫ t, (weight T (g t):ℂ)*b t) = ∫ t in 0..T, b t := by
  let B := C+2*T+1
  let L (t : ℝ) := (Real.smoothTransition (g t/T):ℂ)*b t
  have hL : Continuous L := (Complex.continuous_ofReal.comp
    ((Real.smoothTransition.contDiff (n := ⊤)).continuous.comp (hg.div_const T))).mul hb
  have hI := hL.intervalIntegrable (μ := volume)
  have he (t : ℝ) : (weight T (g t):ℂ)*b t = L (t+T)-L t := by
    change ((Real.smoothTransition (g t/T+1)-Real.smoothTransition (g t/T):ℝ):ℂ)*b t = _
    simp only [L,hg',hp t,add_div,div_self hT.ne',Complex.ofReal_sub,sub_mul]
  have hsup : support (fun t => (weight T (g t):ℂ)*b t) ⊆ Ioc (-B) B := by
    intro t ht
    have hw := (mul_ne_zero_iff.mp ht).1
    have hw' := abs_lt.mp (weight_support hT (t := g t) (by exact_mod_cast hw))
    have hd := abs_le.mp (hC t)
    dsimp [B]
    constructor <;> linarith
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hsup]
  simp_rw [he]
  rw [intervalIntegral.integral_sub (f := fun x => L (x+T)) ((hL.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    (hI _ _),intervalIntegral.integral_comp_add_right,intervalIntegral.integral_interval_sub_interval_comm'
      (hI _ _) (hI _ _) (hI _ _)]
  have hz : (∫ x in -B..-B+T, L x) = 0 := by
    rw [←intervalIntegral.integral_zero (a := -B) (b := -B+T) (E := ℂ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have hd := (abs_le.mp (hC t)).1
    have hg0 : g t ≤ 0 := by dsimp [B] at ht; linarith [ht.2]
    simp [L,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hg0 hT.le)]
  rw [hz,sub_zero]
  calc
    _ = ∫ x in B..B+T, b x := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have hd := (abs_le.mp (hC t)).2
      have hg1 : 1 ≤ g t/T := (le_div_iff₀ hT).mpr (by dsimp [B] at ht; linarith [ht.1])
      simp [L,Real.smoothTransition.one_of_one_le hg1]
    _ = _ := by simpa only [zero_add] using hp.intervalIntegral_add_eq B 0

/-- Exact periodic change of variables for any continuous periodic test.
This gives the Fourier coefficient identity before any truncation. -/
theorem periodic_pushforward {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) (p : P) {v : ℝ → ℂ}
    (hv : Continuous v) (hv' : Periodic v F.T) :
    (∫ s in 0..F.T, v s*F.signal A (s,p)) =
    ∫ t in 0..F.T, (F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p) := by
  let b (t : ℝ) := (F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p)
  have hg := F.smooth_g.continuous.comp (continuous_id.prodMk (continuous_const (y := p)))
  have hsc := (F.smooth_signal ha hA).continuous.comp (continuous_id.prodMk (continuous_const (y := p)))
  have hb : Continuous b :=
    ((Complex.continuous_ofReal.comp (F.smooth_D.continuous.comp (continuous_id.prodMk continuous_const))).mul
      (hv.comp hg)).mul (ha.continuous.comp (continuous_id.prodMk continuous_const))
  have hpb : Periodic b F.T := by
    intro t; simp only [b,F.vel_shift,F.phase_shift,hp,hv' (F.g (t,p))]
  let w (s : ℝ) := (weight F.T s:ℂ)*v s
  have he := F.weak_pushforward ha hA p (v := w)
    ((Complex.continuous_ofReal.comp (weight_smooth F.T).continuous).mul hv)
    (fun s h => (weight_support F.T_pos (t := s) (by exact_mod_cast (mul_ne_zero_iff.mp h).1)).le)
  rw [←fold_weight (b := fun s => v s*F.signal A (s,p)) (g := id) F.T_pos continuous_id (hv.mul hsc) (hv'.mul (F.periodic_signal hp p))
    (fun _ => rfl) (C := 0) (fun t => by simp),
    ←fold_weight (g := fun t => F.g (t,p)) (b := fun t => (F.D (t,p):ℂ)*v (F.g (t,p))*A (t,p)) F.T_pos hg hb hpb (fun t => F.phase_shift t p) (fun t => F.drift t p)]
  convert he using 1 <;> apply integral_congr_ae <;> filter_upwards with t <;> dsimp [w,b] <;> ring

abbrev per := KGFourierBand.period

private def tone (l : ℤ) (s : ℝ) : ℂ := Complex.exp (((l:ℂ)*Complex.I)*(s:ℂ))

private lemma tone_shift (l : ℤ) : Periodic (tone l) per := by
  intro s
  simp only [tone,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [show ((l:ℂ)*Complex.I)*(↑per:ℂ) = (l:ℂ)*(2*Real.pi*Complex.I) by
    unfold per KGFourierBand.period; push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]

private lemma tone_eq (l : ℤ) (s : ℝ) : @fourier per l (s:AddCircle per) = tone l s := by
  rw [fourier_coe_apply]
  congr 1
  simp only [per,KGFourierBand.period,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]

private lemma tone_smooth (l : ℤ) : ContDiff ℝ ∞ (tone l) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private def circleLift {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f per) : C(AddCircle per,ℂ) :=
  ⟨hp.lift,continuous_coinduced_dom.mpr hf⟩

private lemma coeff_eq (f : C(AddCircle per,ℂ)) (l : ℤ) :
    fourierCoeff f l = (1/per) • ∫ t in 0..per, tone (-l) t*f (t:AddCircle per) := by
  rw [fourierCoeff_eq_intervalIntegral f l 0]
  simp only [zero_add,smul_eq_mul,tone_eq]

private def density (A : ℝ × P → ℂ) (z : ℝ × P) : ℂ := (F.D z:ℂ)*A z

omit [CompleteSpace P] in
private lemma density_smooth {A : ℝ × P → ℂ} (h : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (F.density A) := (Complex.ofRealCLM.contDiff.comp F.smooth_D).mul h

private def dualFun (A : ℝ × P → ℂ) (l : ℤ) (p : P) (t : ℝ) :=
  F.density A (t,p) * tone (-l) (F.g (t,p))

omit [CompleteSpace P] in
private lemma dual_smooth {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (l : ℤ) (p : P) :
    ContDiff ℝ ∞ (F.dualFun A l p) :=
  ((F.density_smooth ha).mul ((tone_smooth (-l)).comp F.smooth_g)).comp
    (contDiff_id.prodMk contDiff_const)

omit [CompleteSpace P] in
private lemma dual_period {A : ℝ × P → ℂ} (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) (l : ℤ) (p : P) : Periodic (F.dualFun A l p) per := by
  intro t
  change F.density A (t+per,p) * tone (-l) (F.g (t+per,p)) = _
  rw [←hT,F.phase_shift]
  simp only [dualFun,density,F.vel_shift,hp]
  congr 1
  exact (hT.symm ▸ tone_shift (-l) : Periodic (tone (-l)) F.T) _

private def dualCircle {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) (hT : F.T = per) (l : ℤ) (p : P) :=
  circleLift (F.dual_smooth ha l p).continuous (F.dual_period hp hT l p)

/-- The lth signal coefficient is the (-k)th coefficient of the smooth
physical-time density times exp(-i l g). -/
theorem coefficient_duality {A : ℝ × P → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (hp : ∀ t p, A (t+F.T,p) = A (t,p)) (hT : F.T = per) (k l : ℤ) (p : P) :
    fourierCoeff (F.spectrum ha hA hp hT k p) l =
      fourierCoeff (F.dualCircle ha hp hT l p) (-k) := by
  rw [coeff_eq,coeff_eq,neg_neg]
  congr 1
  change (∫ t in 0..per, tone (-l) t*F.signal (modulate A k) (t,p)) =
    ∫ t in 0..per, tone k t * F.dualFun A l p t
  rw [←hT,F.periodic_pushforward (modulate_smooth ha k) (F.modulate_active hA k)
    (F.modulate_period hp hT k) p (tone_smooth (-l)).continuous (hT.symm ▸ tone_shift (-l))]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [dualFun,density,modulate,tone,Complex.ofReal_intCast]
  ring

private lemma smooth_coeff_bound {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (hp : Periodic f per)
    (q : ℕ) (l : ℤ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ∈ Icc 0 per, ‖iteratedDeriv q f t‖ ≤ M) :
    |(l:ℝ)|^q * ‖fourierCoeff (circleLift hs.continuous hp) l‖ ≤ M := by
  let jet (j : ℕ) := circleLift (hs.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top))
    (periodic_iter hp j)
  have he : jet 0 = circleLift hs.continuous hp := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | _ s => exact congrFun (iteratedDeriv_zero (f := f)) s
  rw [←he]
  apply KGFourierBand.coefficient_tail jet _ q l hM
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | _ s =>
      obtain ⟨r,hr,he⟩ := (periodic_iter hp q).exists_mem_Ico₀ (by dsimp [per,KGFourierBand.period]; positivity) s
      change ‖iteratedDeriv q f s‖ ≤ M
      rw [he]
      exact hb r ⟨hr.1,hr.2.le⟩
  · intro j s
    change HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f s) s
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) s).hasDerivAt

/-- Low Fourier coefficients decay at every polynomial order relative to k,
uniformly on compact direction sets, without assuming a spectral cutoff. -/
theorem low_modes {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) (q : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (k l : ℤ) (p : P), p ∈ K →
    |(k:ℝ)|^q*‖fourierCoeff (F.spectrum ha hA hp hT k p) l‖ ≤ C*(1+|(l:ℝ)|)^q := by
  obtain ⟨C,hC,hb⟩ := KGFourierBand.carrier_derivative_bound F.smooth_g
    ((isCompact_Icc (a := 0) (b := per)).prod hK) q _ (F.density_smooth ha)
  refine ⟨C,hC,fun k l p hpk => ?_⟩
  rw [F.coefficient_duality ha hA hp hT]
  have hh (s : ℝ) (hs : s ∈ Icc 0 per) := hb (-(l:ℝ)) (s,p) ⟨hs,hpk⟩
  have eqn : F.dualFun A l p = KGFourierBand.carrier (F.density A) F.g (-(l:ℝ)) p := by
    ext t; simp [dualFun,KGFourierBand.carrier,tone]
  have H := smooth_coeff_bound (F.dual_smooth ha l p) (F.dual_period hp hT l p) q (-k)
    (M := C*(1+|(l:ℝ)|)^q) (by positivity) (fun s hs => by simpa [eqn] using hh s hs)
  simpa only [Int.cast_neg,abs_neg,dualCircle] using H

/-- Taking k=J^4 makes both endpoints of the retained band integers. -/
def band (J : ℕ) : Finset ℤ :=
  (Finset.Icc (-(J:ℤ)^5) ((J:ℤ)^5)).filter (fun l => (J:ℤ)^3 ≤ |l|)

lemma band_mem (J : ℕ) (l : ℤ) :
    l ∈ band J ↔ (J:ℝ)^3 ≤ |(l:ℝ)| ∧ |(l:ℝ)| ≤ (J:ℝ)^5 := by
  rw [band,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by exact_mod_cast h',by exact_mod_cast abs_le.mpr h⟩
  · rintro ⟨h,h'⟩
    exact ⟨by exact_mod_cast abs_le.mp h',by exact_mod_cast h⟩

private lemma outside_bound {J v a C : ℝ} (hJ : 1 ≤ J) (hv : 0 ≤ v) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hlo : (J^4)^16*a ≤ C*(1+v)^16) (hhi : v^16*a ≤ C*(1+J^4)^16)
    (hout : v < J^3 ∨ J^5 < v) :
    (1+v/J^4)*a ≤ (2^19*C/J)*(1/(1+v)^2) := by
  have hJ' : 0 < J := by linarith
  have h4 : (1:ℝ) ≤ J^4 := one_le_pow₀ hJ
  have h3 : (1:ℝ) ≤ J^3 := one_le_pow₀ hJ
  have h34 : J^3 ≤ J^4 := pow_le_pow_right₀ hJ (by norm_num)
  have hpos : 0 < (1+v)^2 := by positivity
  rw [mul_one_div,le_div_iff₀ hpos,le_div_iff₀ hJ']
  rcases hout with h | h
  · have hs : 1+v ≤ 2*J^3 := by linarith
    have hscale : 1+v/J^4 ≤ 2 := by
      have hw : v/J^4 ≤ 1 := (div_le_one (by positivity)).mpr (h.le.trans h34)
      linarith
    have hb : (J^4)^16*a ≤ C*(2*J^3)^16 := hlo.trans (by gcongr)
    have hpow : J^7 ≤ J^16 := pow_le_pow_right₀ hJ (by norm_num)
    have haux : J^16*a ≤ 2^16*C := by
      apply le_of_mul_le_mul_left (a := J^48) _ (by positivity)
      calc
        _ = (J^4)^16*a := by ring
        _ ≤ _ := hb
        _ = _ := by ring
    calc
      _ ≤ 2*a*(2*J^3)^2*J := by gcongr
      _ = 8*(J^7*a) := by ring
      _ ≤ 8*(J^16*a) := by gcongr
      _ ≤ 8*(2^16*C) := by gcongr
      _ = _ := by ring
  · have hv1 : 1 ≤ v := (one_le_pow₀ hJ).trans h.le
    have hv' : 0 < v := by linarith
    have hs : 1+v ≤ 2*v := by linarith
    have hscale : 1+v/J^4 ≤ 2*v := by linarith [div_le_self hv h4]
    have hfreq : 1+J^4 ≤ 2*J^4 := by linarith
    have hb : v^16*a ≤ C*(2*J^4)^16 := hhi.trans (by gcongr)
    have hpow : J^65 ≤ v^13 := by
      calc
        _ = (J^5)^13 := by ring
        _ ≤ _ := by gcongr
    have haux : (v^3*a)*J ≤ 2^16*C := by
      apply le_of_mul_le_mul_left (a := J^64) _ (by positivity)
      calc
        _ = J^65*(v^3*a) := by ring
        _ ≤ v^13*(v^3*a) := by gcongr
        _ = v^16*a := by ring
        _ ≤ _ := hb
        _ = _ := by ring
    calc
      _ ≤ (2*v)*a*(2*v)^2*J := by gcongr
      _ = 8*((v^3*a)*J) := by ring
      _ ≤ 8*(2^16*C) := by gcongr
      _ = _ := by ring

def majorant (l : ℤ) : ℝ := 1/(1+|(l:ℝ)|)^2

lemma summable_majorant : Summable majorant := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have shifted := (summable_nat_add_iff 1).mpr h
  apply Summable.of_nat_of_neg
  · simpa [majorant,add_comm] using shifted
  · simpa [majorant,add_comm] using shifted

/-- The full omitted Fourier mass, including the weight for one normalized
spatial derivative, is O(1/J) uniformly on compact parameter sets. -/
theorem weighted_tail {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) :
    ∃ C ≥ (0:ℝ), ∀ (J : ℕ), 1 ≤ J → ∀ p ∈ K,
      let f := F.spectrum ha hA hp hT ((J:ℤ)^4) p
      let e := fun l : ℤ => if l ∈ band J then 0 else (1+|(l:ℝ)|/(J:ℝ)^4)*‖fourierCoeff f l‖
      Summable e ∧ (∑' l, e l) ≤ C/J := by
  obtain ⟨B,hB,hb⟩ := F.low_modes hK ha hA hp hT 16
  obtain ⟨D,hD,hd⟩ := F.high_modes hK ha hA hp hT 16
  let M := max B D
  have hM : 0 ≤ M := hB.trans (le_max_left _ _)
  have hmaj (l : ℤ) : 0 ≤ majorant l := by dsimp [majorant]; positivity
  refine ⟨(2^19*M)*(∑' l, majorant l),mul_nonneg (by positivity) (tsum_nonneg hmaj),fun J hJ p hpk => ?_⟩
  let f := F.spectrum ha hA hp hT ((J:ℤ)^4) p
  let e := fun l : ℤ => if l ∈ band J then 0 else (1+|(l:ℝ)|/(J:ℝ)^4)*‖fourierCoeff f l‖
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have he (l : ℤ) : 0 ≤ e l := by dsimp [e]; split <;> positivity
  have hub (l : ℤ) : e l ≤ (2^19*M/J)*majorant l := by
    unfold e
    split
    · exact mul_nonneg (by positivity) (hmaj _)
    next hn =>
      have h₁ := hb ((J:ℤ)^4) l p hpk
      have h₂ := hd ((J:ℤ)^4) l p hpk
      simp only [Int.cast_pow,Int.cast_natCast,abs_of_nonneg (show 0 ≤ (J:ℝ)^4 by positivity)] at h₁ h₂
      apply outside_bound hJ' (abs_nonneg _) (norm_nonneg _) hM
      · exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · rw [band_mem] at hn
        by_cases hl : (J:ℝ)^3 ≤ |(l:ℝ)|
        · exact Or.inr (lt_of_not_ge (fun h => hn ⟨hl,h⟩))
        · exact Or.inl (lt_of_not_ge hl)
  have hs := summable_majorant.mul_left (2^19*M/J)
  have hsum := Summable.of_nonneg_of_le he hub hs
  refine ⟨hsum,(hsum.tsum_le_tsum hub hs).trans_eq ?_⟩
  rw [tsum_mul_left]; ring

private lemma error_of_majorant (f : C(AddCircle per,ℂ)) (b : Finset ℤ)
    {e : ℤ → ℝ} (he : Summable e) (he₀ : ∀ l, 0 ≤ e l)
    (hb : ∀ l ∉ b, ‖fourierCoeff f l‖ ≤ e l) (s : ℝ) :
    ‖f (s:AddCircle per) - ∑ l ∈ b, fourierCoeff f l*tone l s‖ ≤ ∑' l, e l := by
  classical
  let a := fourierCoeff f
  let tail (l : ℤ) := if l ∈ b then 0 else a l
  let part (l : ℤ) := if l ∈ b then a l else 0
  have htn (l : ℤ) : ‖tail l‖ ≤ e l := by
    dsimp [tail]; split
    · simpa using he₀ l
    · exact hb l ‹_›
  have hsum : Summable a := by
    have h₁ : Summable tail := Summable.of_norm_bounded he htn
    have h₂ : Summable part := summable_of_ne_finset_zero (s := b) (fun i hi => if_neg hi)
    exact (h₁.add h₂).congr (fun l => by by_cases h : l ∈ b <;> simp [tail,part,h])
  let z (l : ℤ) := a l*tone l s
  have hnorm (l : ℤ) : ‖tone l s‖ = 1 := by simp [tone,Complex.norm_exp]
  have hfull : (∑' l, z l) = f (s:AddCircle per) := by
    simpa only [z,a,smul_eq_mul,tone_eq] using
      (has_pointwise_sum_fourier_series_of_summable hsum (s:AddCircle per)).tsum_eq
  let g (l : ℤ) := if l ∈ b then 0 else z l
  let q (l : ℤ) := if l ∈ b then z l else 0
  have ht (l : ℤ) : ‖g l‖ ≤ e l := by
    dsimp [g]; split
    · simpa using he₀ l
    · simpa only [z,norm_mul,hnorm,mul_one] using hb l ‹_›
  have hgs : Summable (fun l => ‖g l‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht he
  have hqs : Summable q := summable_of_ne_finset_zero (s := b) (fun i hi => if_neg hi)
  have hparts : (∑' l, z l) = (∑' l, g l) + ∑ l ∈ b, z l := by
    have hq : (∑' l, q l) = ∑ l ∈ b, z l := by
      rw [tsum_eq_sum (s := b) (fun i hi => if_neg hi)]
      exact Finset.sum_congr rfl (fun l hl => if_pos hl)
    rw [←hq,←hgs.of_norm.tsum_add hqs]
    apply tsum_congr
    intro l
    by_cases h : l ∈ b <;> simp [g,q,h]
  change ‖f (s:AddCircle per) - ∑ l ∈ b, z l‖ ≤ _
  rw [←hfull,hparts,add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hgs).trans (hgs.tsum_le_tsum ht he)

/-- Uniform whole-period value and scaled first derivative approximation by
the *same* finite band. The normalization is k=J^4. -/
theorem truncation {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) :
    ∃ C ≥ (0:ℝ), ∀ (J : ℕ), 1 ≤ J → ∀ p ∈ K, ∀ s : ℝ,
      let k := (J:ℤ)^4
      let u := fun r => F.signal (modulate A k) (r,p)
      let a := fourierCoeff (F.spectrum ha hA hp hT k p)
      let v := fun r : ℝ => ∑ l ∈ band J, a l*Complex.exp (((l:ℂ)*Complex.I)*(r:ℂ))
      ‖u s-v s‖ + ‖deriv u s-deriv v s‖/(J:ℝ)^4 ≤ C/J := by
  obtain ⟨C,hC,hb⟩ := F.weighted_tail hK ha hA hp hT
  refine ⟨2*C,by positivity,fun J hJ p hpk s => ?_⟩
  let k := (J:ℤ)^4
  let u := fun r => F.signal (modulate A k) (r,p)
  let f := F.spectrum ha hA hp hT k p
  let a := fourierCoeff f
  let v := fun r => ∑ l ∈ band J, a l*tone l r
  let e := fun l : ℤ => if l ∈ band J then 0 else (1+|(l:ℝ)|/(J:ℝ)^4)*‖a l‖
  obtain ⟨he,hs⟩ := hb J hJ p hpk
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ4 : 0 < (J:ℝ)^4 := by positivity
  have he' : Summable e := he
  have he₀ (l : ℤ) : 0 ≤ e l := by dsimp [e]; split <;> positivity
  have hval : ‖u s-v s‖ ≤ ∑' l, e l := by
    apply error_of_majorant f _ he' he₀
    intro l hl; dsimp [e]; rw [if_neg hl]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [div_nonneg (abs_nonneg (l:ℝ)) hJ4.le])
  have hus : ContDiff ℝ ∞ u := (F.smooth_signal (modulate_smooth ha k) (F.modulate_active hA k)).comp
    (contDiff_id.prodMk contDiff_const)
  have hper : Periodic u per := hT ▸ F.periodic_signal (F.modulate_period hp hT k) p
  let df := circleLift (hus.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)) (periodic_iter hper 1)
  have hj (r : ℝ) : df (r:AddCircle per) = deriv u r := by change iteratedDeriv 1 u r = _; simp
  have hcoeff (l : ℤ) : fourierCoeff df l = (l:ℂ)*Complex.I*a l := by
    apply KGFourierBand.coefficient_derivative f df l
    intro r; rw [hj]; exact (hus.differentiable (by simp) r).hasDerivAt
  have hv (r : ℝ) : deriv v r = ∑ l ∈ band J, fourierCoeff df l*tone l r := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro l _
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul ((l:ℂ)*Complex.I)).cexp
    rw [hcoeff]
    apply (hd.const_mul (a l)).congr_deriv
    simp [tone]; ring
  have hmul : Summable (fun l => (J:ℝ)^4*e l) := he'.mul_left _
  have hder := error_of_majorant df (band J) hmul (fun l => mul_nonneg hJ4.le (he₀ l)) (by
    intro l hl; rw [hcoeff]; simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast]
    dsimp [e]; rw [if_neg hl]
    calc
      _ ≤ ((J:ℝ)^4+|(l:ℝ)|)*‖a l‖ := by gcongr; linarith
      _ = _ := by field_simp) s
  rw [hj,←hv,tsum_mul_left] at hder
  have hd' := (div_le_iff₀ hJ4).mpr (hder.trans_eq (mul_comm _ _))
  change ‖u s-v s‖ + ‖deriv u s-deriv v s‖/(J:ℝ)^4 ≤ _
  change (∑' l, e l) ≤ C/J at hs
  rw [mul_div_assoc]
  linarith


end KGSignal.PeriodicPhase
end



/-! Cancellation on an angular coordinate chart with varying phases.
The domain is the two-dimensional parameter plane; amplitudes carry the
chart cutoff and surface density. Frequencies may be any positive reals. -/
noncomputable section
namespace KGOscillation
open MeasureTheory Filter Set
open scoped Topology ContDiff

abbrev Chart := ℝ × ℝ
abbrev Test := Chart → ℝ
def D (v : Chart) (f : Test) (x : Chart) := fderiv ℝ f x v
def C (k : ℝ) (f : Test) (x : Chart) := Real.cos (k*f x)
def S (k : ℝ) (f : Test) (x : Chart) := Real.sin (k*f x)
def integralCos (k : ℝ) (a f : Test) := ∫ x, a x * C k f x

private lemma dc {f : Test} (hf : ContDiff ℝ ∞ f) (v : Chart) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma compactD {f : Test} (hf : HasCompactSupport f) (v : Chart) :
    HasCompactSupport (D v f) :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Chart →L[ℝ] ℝ => L v) rfl

private lemma cc {f : Test} (hf : Continuous f) (k : ℝ) : Continuous (C k f) :=
  Real.continuous_cos.comp (continuous_const.mul hf)

private lemma sc {f : Test} (hf : Continuous f) (k : ℝ) : Continuous (S k f) :=
  Real.continuous_sin.comp (continuous_const.mul hf)

private lemma mul_int {a g : Test} (ha : Continuous a) (hc : HasCompactSupport a)
    (hg : Continuous g) : Integrable (fun x => a x * g x) :=
  (ha.mul hg).integrable_of_hasCompactSupport hc.mul_right

private lemma signal_bound (k : ℝ) (a f : Test) (ha : Continuous a)
    (hc : HasCompactSupport a) (hf : Continuous f) :
    |integralCos k a f| ≤ ∫ x, |a x| := by
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono (mul_int ha hc (cc hf k)).abs (ha.integrable_of_hasCompactSupport hc).abs
  intro x
  dsimp only
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

/-- One integration by parts. The constant depends on the fixed test function
b, independently of the size of higher derivatives of the oscillating phase. -/
theorem directional_bound (v : Chart) {b f : Test} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hf : ContDiff ℝ ∞ f) {k : ℝ} (hk : 0 < k) :
    |integralCos k (fun x => b x * D v f x) f| ≤ (∫ x, |D v b x|) / k := by
  have hs (x : Chart) : D v (S k f) x = k * (D v f x * C k f x) := by
    have h := (((hf.differentiable (by simp) x).hasFDerivAt.const_mul k).sin).fderiv
    change fderiv ℝ (fun y => Real.sin (k*f y)) x v = _
    rw [h]
    simp [D,C,smul_eq_mul]
    ring
  have hsmooth : ContDiff ℝ ∞ (S k f) := (contDiff_const.mul hf).sin
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (f := b) (g := S k f)
    (mul_int (dc hb v).continuous (compactD hc v) (sc hf.continuous k))
    (mul_int hb.continuous hc (dc hsmooth v).continuous)
    (mul_int hb.continuous hc (sc hf.continuous k))
    (fun x _ => hb.differentiable (by simp) x) (fun x _ => hsmooth.differentiable (by simp) x)
  change (∫ x, b x * D v (S k f) x) = -(∫ x, D v b x * S k f x) at he
  simp_rw [hs, show ∀ x, b x * (k * (D v f x * C k f x)) =
      k*(b x * D v f x * C k f x) by intro x; ring] at he
  rw [integral_const_mul] at he
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm, ← abs_of_pos hk, ← abs_mul,abs_of_pos hk, integralCos, he, abs_neg]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono (mul_int (dc hb v).continuous (compactD hc v) (sc hf.continuous k)).abs
    ((dc hb v).continuous.integrable_of_hasCompactSupport (compactD hc v)).abs
  intro x
  dsimp only
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

/-- Integral seminorm for real chart amplitudes. -/
def mass (b : Test) := ∫ x, |b x|

private lemma signal_diff {a b f : Test} (k : ℝ) (ha : Continuous a) (hca : HasCompactSupport a)
    (hb : Continuous b) (hcb : HasCompactSupport b) (hf : Continuous f) :
    |integralCos k a f - integralCos k b f| ≤ mass (a-b) := by
  have he : integralCos k a f - integralCos k b f = integralCos k (a-b) f := by
    unfold integralCos
    rw [← integral_sub (mul_int ha hca (cc hf k)) (mul_int hb hcb (cc hf k))]
    simp only [Pi.sub_apply,sub_mul]
  rw [he]
  exact signal_bound _ _ _ (ha.sub hb) (hca.sub hcb) hf

/-- Local uniform convergence of directional derivatives is tested only on
compact subsets of the coordinate plane. -/
def LocallySame (v : Chart) (f : ℕ → Test) (g : Test) : Prop :=
  ∀ K : Set Chart, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ x ∈ K, |D v (f n) x - D v g x| ≤ ε

private theorem weighted_change (v : Chart) {b g : Test} {f : ℕ → Test}
    (hb : Continuous b) (hc : HasCompactSupport b) (hg : ContDiff ℝ ∞ g)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hs : LocallySame v f g) :
    Tendsto (fun n => mass ((fun x => b x * D v g x) - (fun x => b x * D v (f n) x)))
      atTop (𝓝 0) := by
  let B := mass b
  have hB : 0 ≤ B := integral_nonneg (fun _ => abs_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (B+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [hs _ hc δ hδ] with n hn
  have hpt (x : Chart) : |b x * D v g x - b x * D v (f n) x| ≤ |b x| * δ := by
    rw [← mul_sub,abs_mul, abs_sub_comm]
    by_cases hx : x ∈ tsupport b
    · exact mul_le_mul_of_nonneg_left (hn x hx) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi := integral_mono (μ := volume)
    ((mul_int hb hc (dc hg v).continuous).sub (mul_int hb hc (dc (hf n) v).continuous)).abs
    ((hb.integrable_of_hasCompactSupport hc).abs.mul_const δ) hpt
  change (∫ x, |b x * D v g x - b x * D v (f n) x|) ≤ _ at hi
  rw [integral_mul_const] at hi
  change _ ≤ B * δ at hi
  have hlt : B * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < B+1)]
    nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ mass _ from integral_nonneg (fun _ => abs_nonneg _))]
  exact hi.trans_lt hlt

private theorem directional_limit (v : Chart) {b g : Test} {f : ℕ → Test} {k : ℕ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hg : ContDiff ℝ ∞ g)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hs : LocallySame v f g)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => integralCos (k n) (fun x => b x * D v g x) (f n)) atTop (𝓝 0) := by
  have hchange := weighted_change v hb.continuous hc hg hf hs
  have hdiv : Tendsto (fun n => (∫ x, |D v b x|) / k n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := (hchange.add hdiv).eventually_lt_const (show (0:ℝ)+0 < ε by linarith)
  filter_upwards [hu,hk.eventually_gt_atTop 0] with n hn hkn
  have hd := signal_diff (k n) (hb.continuous.mul (dc hg v).continuous) hc.mul_right
    (hb.continuous.mul (dc (hf n) v).continuous) hc.mul_right (hf n).continuous
  have he := directional_bound v hb hc (hf n) hkn
  rw [Real.dist_eq, sub_zero]
  have ht := abs_sub_le (integralCos (k n) (fun x => b x * D v g x) (f n))
    (integralCos (k n) (fun x => b x * D v (f n) x) (f n)) 0
  simp only [sub_zero] at ht
  exact ht.trans_lt ((add_le_add hd he).trans_lt hn)


private def δ (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
private lemma δpos (j : ℕ) : 0 < δ j := by unfold δ; positivity

private theorem residual_limit {a q : Test} (ha : Continuous a) (hc : HasCompactSupport a)
    (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x)
    (hn : ∀ᵐ x, a x ≠ 0 → q x ≠ 0) :
    Tendsto (fun j => ∫ x, |a x| * (δ j / (δ j + q x))) atTop (𝓝 0) := by
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (j : ℕ) (x : Chart) : 0 < δ j + q x := add_pos_of_pos_of_nonneg (δpos _) (hq0 _)
  have ht := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun j x => |a x| * (δ j / (δ j + q x))) (f := fun _ => (0:ℝ))
    (fun x => |a x|) (fun j => (ha.abs.mul (continuous_const.div
      (continuous_const.add hq) (fun x => (hpos j x).ne'))).aestronglyMeasurable)
    (ha.integrable_of_hasCompactSupport hc).abs (fun j => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (δpos j).le (hpos j x).le))]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (hpos j x)).mpr
        (le_add_of_nonneg_right (hq0 x))) (abs_nonneg _)).trans_eq (mul_one _))) (by
      filter_upwards [hn] with x hx
      by_cases hax : a x = 0
      · simp [hax]
      · have hden : Tendsto (fun j => δ j + q x) atTop (𝓝 (0 + q x)) := hd.add tendsto_const_nhds
        have hlim := (hd.div hden (by simpa using hx hax)).const_mul |a x|
        simpa using hlim)
  simpa using ht

/-- Qualitative stationary phase for a sequence of phases on a two-dimensional
chart. Only locally uniform first derivatives of the phases enter the estimate.
The limiting phase may have degenerate critical points on a null set. -/
theorem chart_decay {v w : Chart} {a g : Test} {f : ℕ → Test} {k : ℕ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hg : ContDiff ℝ ∞ g)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hv : LocallySame v f g) (hw : LocallySame w f g)
    (hn : ∀ᵐ x, a x ≠ 0 → D v g x ≠ 0 ∨ D w g x ≠ 0)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => integralCos (k n) a (f n)) atTop (𝓝 0) := by
  let q (x : Chart) := (D v g x)^2 + (D w g x)^2
  have hq : ContDiff ℝ ∞ q := ((dc hg v).pow 2).add ((dc hg w).pow 2)
  have hq0 (x) : 0 ≤ q x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos (j x) : 0 < δ j + q x := add_pos_of_pos_of_nonneg (δpos j) (hq0 x)
  have hmass := residual_limit ha.continuous hc hq.continuous hq0 (by
    filter_upwards [hn] with x hx
    intro hax
    rcases hx hax with h | h
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (hmass.eventually_lt_const (half_pos hε)).exists
  let b (d : Chart) (x : Chart) := a x * (D d g x / (δ j + q x))
  have hb (d) : ContDiff ℝ ∞ (b d) := ha.mul ((dc hg d).div (contDiff_const.add hq) (fun x => (hpos j x).ne'))
  have hbc (d) : HasCompactSupport (b d) := hc.mul_right
  let amp (d : Chart) (x : Chart) := b d x * D d g x
  have ham (d) : Continuous (amp d) := (hb d).continuous.mul (dc hg d).continuous
  have hac (d) : HasCompactSupport (amp d) := (hbc d).mul_right
  have heq : mass (a - (amp v + amp w)) = ∫ x, |a x| * (δ j / (δ j + q x)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change |a x - (b v x * D v g x + b w x * D w g x)| = _
      have he : a x - (b v x * D v g x + b w x * D w g x) = a x * (δ j / (δ j + q x)) := by
        dsimp [b]
        field_simp [(hpos j x).ne']
        dsimp [q]
        ring
      rw [he,abs_mul,abs_of_nonneg (div_nonneg (δpos j).le (hpos j x).le)])
  have hlim := (directional_limit v (hb v) (hbc v) hg hf hv hk).add
    (directional_limit w (hb w) (hbc w) hg hf hw hk)
  have hh := (Metric.tendsto_nhds.mp hlim) (ε/2) (half_pos hε)
  filter_upwards [hh] with n hn'
  let B := integralCos (k n) (amp v + amp w) (f n)
  have he : B = integralCos (k n) (amp v) (f n) + integralCos (k n) (amp w) (f n) := by
    dsimp [B,integralCos]
    simp only [add_mul]
    exact integral_add (mul_int (ham v) (hac v) (cc (hf n).continuous _))
      (mul_int (ham w) (hac w) (cc (hf n).continuous _))
  have hsmall : |B| < ε/2 := by
    rw [he]
    simpa [amp,Real.dist_eq] using hn'
  have he' := signal_diff (k n) ha.continuous hc ((ham v).add (ham w)) ((hac v).add (hac w)) (hf n).continuous
  rw [heq] at he'
  change |integralCos (k n) a (f n) - B| ≤ _ at he'
  have ht := abs_sub_le (integralCos (k n) a (f n)) B 0
  simp only [sub_zero] at ht
  rw [Real.dist_eq,sub_zero]
  linarith

/-- L¹ perturbations of the amplitudes preserve chart decay, including the
amplitudes obtained after taking one scaled spatial derivative of a packet. -/
theorem chart_decay_varying {v w : Chart} {a g : Test} {A f : ℕ → Test} {k : ℕ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hg : ContDiff ℝ ∞ g)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hv : LocallySame v f g) (hw : LocallySame w f g)
    (hn : ∀ᵐ x, a x ≠ 0 → D v g x ≠ 0 ∨ D w g x ≠ 0)
    (hk : Tendsto k atTop atTop) (hA : ∀ n, Continuous (A n))
    (hs : ∀ n, HasCompactSupport (A n)) (he : Tendsto (fun n => mass (A n-a)) atTop (𝓝 0)) :
    Tendsto (fun n => integralCos (k n) (A n) (f n)) atTop (𝓝 0) := by
  have hh := chart_decay ha hc hg hf hv hw hn hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)] with n h1 h2
  have h := signal_diff (k n) (hA n) (hs n) ha.continuous hc (hf n).continuous
  have ht := abs_sub_le (integralCos (k n) (A n) (f n)) (integralCos (k n) a (f n)) 0
  simp only [sub_zero] at ht
  rw [Real.dist_eq,sub_zero] at h2 ⊢
  linarith



/-- A smooth positive denominator equal to s once s ≥ 2d. -/
def buffer (d s : ℝ) := d + Real.smoothTransition ((s-d)/d) * (s-d)

/-- Latitude and azimuth are ordinary real coordinates on a spherical patch.
The horizontal projection of the unit observation direction has length H,
azimuth β, and vertical component Z. The velocity points along the third axis. -/
def angular (d V H β Z : ℝ) (y : Chart) : ℝ :=
  -(H * Real.cos y.1 * Real.cos (y.2-β) + Z * Real.sin y.1) /
    buffer d (1-V * Real.sin y.1)

section Blowup
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Uniform mean-value estimate with a moving parameter and an angular
variable in a compact patch. Applied once to the inverse branch and again
to each of its angular derivatives. -/
theorem slope_uniform {B G : ℝ × P × Chart → ℝ} (hG : Continuous G)
    (hB : ∀ s p x, HasDerivAt (fun q => B (q,p,x)) (G (s,p,x)) s)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    {K : Set Chart} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K,
      |(B (r n,p n,x)-B (0,p n,x))/r n - G (0,p₀,x)| ≤ ε := by
  let T := (Icc (0:ℝ) 1) ×ˢ ((insert p₀ (range p)) ×ˢ K)
  have hT : IsCompact T := isCompact_Icc.prod (hp.isCompact_insert_range.prod hK)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hG.continuousOn) ε hε
  filter_upwards [hr.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    hr.eventually_lt_const hδ,Metric.tendsto_nhds.mp hp δ hδ] with n hn hn' hpn
  intro x hx
  have hdif (s : ℝ) := hB s (p n) x
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun q => B (q,p n,x)) (fun q => G (q,p n,x))
    (hrp n) (continuous_iff_continuousAt.mpr (fun s => (hdif s).continuousAt)).continuousOn
    (fun s _ => hdif s)
  rw [sub_zero] at he
  have hc1 : (c,p n,x) ∈ T := ⟨⟨hc.1.le,hc.2.le.trans hn.le⟩,subset_insert _ _ (mem_range_self _),hx⟩
  have hc2 : (0,p₀,x) ∈ T := ⟨⟨le_rfl,zero_le_one⟩,mem_insert _ _,hx⟩
  have hd : dist (c,p n,x) (0,p₀,x) < δ := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hc.1,max_lt_iff,hδ] using
      And.intro (hc.2.trans hn') hpn
  simpa [Real.dist_eq,he] using (h _ hc1 _ hc2 hd).le

private def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (v : E) (y : E) := fderiv ℝ F y v

private lemma jet_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (h : ContDiff ℝ ∞ F) (v : E) : ContDiff ℝ ∞ (jet F v) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private lemma jets_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (h : ContDiff ℝ ∞ F) (v w y : E) :
    jet (jet F v) w y = jet (jet F w) v y := by
  have hd := (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiable (by simp) y
  unfold jet
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (h.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq w v

private lemma jet_radius {F : ℝ × P × Chart → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (p : P) (x : Chart) :
    HasDerivAt (fun q => F (q,p,x)) (jet F (1,0) (s,p,x)) s :=
  (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (p,x)))

private lemma jet_angle {F : ℝ × P × Chart → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (p : P) (v x : Chart) :
    D v (fun y => F (s,p,y)) x = jet F (0,0,v) (s,p,x) := by
  have hslice : HasFDerivAt (fun y : Chart => (s,p,y))
      ((0 : Chart →L[ℝ] ℝ).prod ((0 : Chart →L[ℝ] P).prod (ContinuousLinearMap.id ℝ Chart))) x :=
    (hasFDerivAt_const s x).prodMk ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
  have h := ((hF.differentiable (by simp) (s,p,x)).hasFDerivAt.comp x hslice).fderiv
  change fderiv ℝ (fun y => F (s,p,y)) x = _ at h
  unfold D
  rw [h]
  simp [jet]

/-- The scaled quotient of a smooth local inverse branch converges in angular
C¹ on compact sets, jointly along converging sequences of branch parameters.
The proof uses two ordinary mean-value estimates and symmetry of the Hessian.
There is no division-by-zero condition on the limiting branch. -/
theorem branch_blowup {F : ℝ × P × Chart → ℝ} (hF : ContDiff ℝ ∞ F)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) (v : Chart) :
    LocallySame v (fun n x => (F (r n,p n,x)-F (0,p n,x))/r n)
      (fun x => fderiv ℝ F (0,p₀,x) (1,0)) := by
  let u : ℝ × P × Chart := (0,0,v)
  let e : ℝ × P × Chart := (1,0)
  intro K hK ε hε
  have h := slope_uniform (jet_smooth (jet_smooth hF u) e).continuous
    (jet_radius (jet_smooth hF u)) hp hr hrp hK hε
  filter_upwards [h] with n hn
  intro x hx
  have hdiff (s : ℝ) : DifferentiableAt ℝ (fun y => F (s,p n,y)) x :=
    (hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) x
  have heq : D v (fun y => (F (r n,p n,y)-F (0,p n,y))/r n) x =
      (jet F u (r n,p n,x)-jet F u (0,p n,x))/r n := by
    have hd := ((hdiff (r n)).hasFDerivAt.sub (hdiff 0).hasFDerivAt).const_mul (r n)⁻¹
    simp only [D,div_eq_inv_mul]
    have hh := hd.fderiv
    change fderiv ℝ (fun y => (r n)⁻¹ * (F (r n,p n,y)-F (0,p n,y))) x = _ at hh
    rw [hh]
    simp only [smul_apply,sub_apply,smul_eq_mul]
    rw [← jet_angle hF (r n) (p n) v x, ← jet_angle hF 0 (p n) v x]
    rfl
  have heq' := jet_angle (jet_smooth hF e) 0 p₀ v x
  change D v _ x = jet (jet F e) u (0,p₀,x) at heq'
  rw [jets_commute hF e u] at heq'
  change |D v _ x - D v (fun z => jet F e (0,p₀,z)) x| ≤ ε
  rw [heq,heq']
  exact hn x hx


private def observation (H β Z : ℝ) (y : Chart) :=
  H*Real.cos y.1*Real.cos (y.2-β)+Z*Real.sin y.1

/-- Local scalar form of the retarded-time identity. Here b(s) = n·c(s),
so b'(t)=V sin(latitude), and the observation vector has coordinates
(H cos β,H sin β,Z) in the velocity frame. -/
def DiagonalEquation (V H β Z t : ℝ) (B : ℝ → ℝ) (y : Chart) : Prop :=
  B 0 = t ∧ ∃ b : ℝ → ℝ, HasDerivAt b (V*Real.sin y.1) t ∧
    (fun r => B r-b (B r)) =ᶠ[𝓝 0] (fun r => t-b t-r*observation H β Z y)

end Blowup


section OffDiagonal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma simple_roots_countable (Q : ℝ → ℝ) :
    {s | Q s = 0 ∧ deriv Q s ≠ 0}.Countable := by
  let S := {s | Q s = 0 ∧ deriv Q s ≠ 0}
  apply (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro s hs
  obtain ⟨h0,hder⟩ := hs
  have hd : DifferentiableAt ℝ Q s := differentiableAt_of_deriv_ne_zero hder
  have ht := hd.hasDerivAt.tendsto_slope.eventually_ne hder
  rw [inf_principal_eq_bot]
  filter_upwards [ht] with y hy
  intro hmem
  exact hy (by simp [slope,h0,(show Q y = 0 from hmem.1)])

/-- Conditions on one injective angular chart. Normality is the elementary
tangent-plane statement for a sphere chart, independent of any phase. -/
structure SpherePatch (n : Chart → E) (U : Set Chart) : Prop where
  diff : ∀ y ∈ U, DifferentiableAt ℝ n y
  unit : ∀ y ∈ U, ‖n y‖ = 1
  inj : InjOn n U
  normal : ∀ y ∈ U, ∀ z : E, inner ℝ (fderiv ℝ n y (1,0)) z = 0 →
    inner ℝ (fderiv ℝ n y (0,1)) z = 0 → z = (inner ℝ (n y) z) • n y

/-- For an off-diagonal lifted branch the critical time is a simple root of
Q(s)=‖c(s)−x‖²−(s−t)². At a critical point its direction is determined by s.
Consequently the whole critical set in an injective chart is countable. -/
theorem off_diagonal_critical_countable {n : Chart → E} {U : Set Chart} (hn : SpherePatch n U)
    {c : ℝ → E} (hc : Differentiable ℝ c) {g : Test} (hg : Differentiable ℝ g)
    (t : ℝ) (x : E)
    (he : ∀ y ∈ U, g =ᶠ[𝓝 y] fun z => t + inner ℝ (n z) (c (g z)-x))
    (hD : ∀ y ∈ U, 1-inner ℝ (n y) (deriv c (g y)) ≠ 0)
    (hoff : ∀ y ∈ U, g y ≠ t ∨ c (g y) ≠ x) :
    {y | y ∈ U ∧ D (1,0) g y = 0 ∧ D (0,1) g y = 0}.Countable := by
  let S := {y | y ∈ U ∧ D (1,0) g y = 0 ∧ D (0,1) g y = 0}
  let Q (s : ℝ) := ‖c s-x‖^2 - (s-t)^2
  have geom {y : Chart} (hy : y ∈ S) : c (g y)-x = (g y-t) • n y ∧ g y-t ≠ 0 := by
    obtain ⟨hU,h1,h2⟩ := hy
    have hid : g y = t+inner ℝ (n y) (c (g y)-x) := (he y hU).eq_of_nhds
    have hcomp := ((hc (g y)).hasFDerivAt.comp y (hg y).hasFDerivAt).sub_const x
    have h := (((hn.diff y hU).hasFDerivAt.inner ℝ hcomp).const_add t).fderiv
    change fderiv ℝ (fun z => t + inner ℝ (n z) (c (g z)-x)) y = _ at h
    have hgrad := ((he y hU).fderiv_eq (𝕜 := ℝ)).trans h
    have ht (v : Chart) (hz : D v g y = 0) : inner ℝ (fderiv ℝ n y v) (c (g y)-x) = 0 := by
      have hv := DFunLike.congr_fun hgrad v
      change (fderiv ℝ g y) v = 0 at hz
      simpa [hz] using hv.symm
    have hvec := hn.normal y hU _ (ht _ h1) (ht _ h2)
    rw [show inner ℝ (n y) (c (g y)-x) = g y-t by linarith] at hvec
    refine ⟨hvec,fun hzero => ?_⟩
    rw [hzero,zero_smul,sub_eq_zero] at hvec
    rcases hoff y hU with hne | hne
    · exact hne (sub_eq_zero.mp hzero)
    · exact hne hvec
  have hm : MapsTo g S {s | Q s = 0 ∧ deriv Q s ≠ 0} := by
    intro y hy
    obtain ⟨hv,hneq⟩ := geom hy
    constructor
    · simp [Q,hv,norm_smul,hn.unit y hy.1,Real.norm_eq_abs,sq_abs]
    · have hd := (((hc (g y)).hasDerivAt.sub_const x).norm_sq).fun_sub
        (((hasDerivAt_id (g y)).sub_const t).pow 2)
      change HasDerivAt Q _ (g y) at hd
      rw [hd.deriv]
      simp only [hv, real_inner_smul_left,id_eq, Nat.cast_ofNat, Nat.add_one_sub_one,pow_one,mul_one]
      have h' := mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hneq) (hD y hy.1)
      intro hz
      apply h'
      nlinarith only [hz]
  have hi : InjOn g S := by
    intro y hy z hz hyz
    obtain ⟨hv,hneq⟩ := geom hy
    have hw := (geom hz).1
    rw [←hyz] at hw
    apply hn.inj hy.1 hz.1
    have heq := congrArg (fun u : E => (g y-t)⁻¹ • u) (hv.symm.trans hw)
    simpa [smul_smul,hneq] using heq
  exact hm.countable_of_injOn hi (simple_roots_countable Q)

/-- Chart cancellation on every off-diagonal branch satisfying the genuine
retarded-time identity; phase and amplitude can vary with the frequency. -/
theorem off_diagonal_decay {n : Chart → E} {a g : Test} {A f : ℕ → Test} {k : ℕ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hg : ContDiff ℝ ∞ g)
    (hn : SpherePatch n {y | a y ≠ 0}) {c : ℝ → E} (hcurve : Differentiable ℝ c)
    (t : ℝ) (x : E) (heq : ∀ y, a y ≠ 0 → g =ᶠ[𝓝 y] fun z => t + inner ℝ (n z) (c (g z)-x))
    (hD : ∀ y, a y ≠ 0 → 1-inner ℝ (n y) (deriv c (g y)) ≠ 0)
    (hoff : ∀ y, a y ≠ 0 → g y ≠ t ∨ c (g y) ≠ x)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hv : LocallySame (1,0) f g) (hw : LocallySame (0,1) f g)
    (hk : Tendsto k atTop atTop) (hA : ∀ j, Continuous (A j)) (hs : ∀ j, HasCompactSupport (A j))
    (he : Tendsto (fun j => mass (A j-a)) atTop (𝓝 0)) :
    Tendsto (fun j => integralCos (k j) (A j) (f j)) atTop (𝓝 0) := by
  apply chart_decay_varying ha hc hg hf hv hw _ hk hA hs he
  have hcount := off_diagonal_critical_countable hn hcurve (hg.differentiable (by simp)) t x heq hD hoff
  have hnull := compl_mem_ae_iff.mpr (hcount.measure_zero volume)
  filter_upwards [hnull] with y hy
  change ¬ (a y ≠ 0 ∧ D (1,0) g y = 0 ∧ D (0,1) g y = 0) at hy
  tauto

end OffDiagonal



section Amplitudes
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- A smooth family of chart coefficients times a fixed compact cutoff
converges in the precise L¹ norm used in the cancellation estimates. -/
theorem compact_amplitude {b : Test} (hb : Continuous b) (hc : HasCompactSupport b)
    {A : P × Chart → ℝ} (hA : Continuous A) {p : ℕ → P} {p₀ : P}
    (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun j => mass ((fun y => b y*A (p j,y))-(fun y => b y*A (p₀,y)))) atTop (𝓝 0) := by
  let K := (insert p₀ (range p)) ×ˢ (tsupport b)
  have hK : IsCompact K := hp.isCompact_insert_range.prod hc
  obtain ⟨C,hC⟩ := hK.bddAbove_image hA.abs.continuousOn
  have hpt (p' : P) (hp' : p' ∈ insert p₀ (range p)) (y : Chart) (hy : y ∈ tsupport b) :
      |A (p',y)| ≤ C := hC (mem_image_of_mem _ (show (p',y) ∈ K from ⟨hp',hy⟩))
  have hsample (p' : P) : Continuous (fun y => A (p',y)) := hA.comp (continuous_const.prodMk continuous_id)
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun j y => |b y*A (p j,y)-b y*A (p₀,y)|) (f := fun _ => (0:ℝ))
    (fun y => |b y| * (2*C)) (fun j => ((hb.mul (hsample _)).sub (hb.mul (hsample _))).abs.aestronglyMeasurable)
    ((hb.integrable_of_hasCompactSupport hc).abs.mul_const _) (fun j => ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs,abs_abs,← mul_sub,abs_mul]
      by_cases hy : y ∈ tsupport b
      · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have ht := abs_sub (A (p j,y)) (A (p₀,y))
        linarith [hpt (p j) (subset_insert _ _ (mem_range_self j)) y hy,hpt p₀ (mem_insert _ _) y hy]
      · simp [image_eq_zero_of_notMem_tsupport hy])) (ae_of_all _ (fun y => by
        have hs := (hA.continuousAt (x := (p₀,y))).tendsto.comp (hp.prodMk_nhds (tendsto_const_nhds (x := y)))
        simpa using (((hs.const_mul (b y)).sub_const (b y*A (p₀,y))).abs)))
  simpa [mass] using h

private lemma sample {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : P × Y → ℝ} (hA : ContDiff ℝ ∞ A) (p : P) :
    ContDiff ℝ ∞ (fun y => A (p,y)) := hA.comp (contDiff_const.prodMk contDiff_id)

private lemma radius {F : ℝ × Chart → ℝ} (hF : ContDiff ℝ ∞ F) (s : ℝ) (y : Chart) :
    HasDerivAt (fun z => F (z,y)) (jet F (1,0) (s,y)) s :=
  (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))

/-- Differentiation under the angular integral, with explicit domination
derived from the fixed angular cutoff. -/
theorem deriv_chart_integral {b : Test} (hb : Continuous b) (hc : HasCompactSupport b)
    {G : ℝ × Chart → ℝ} (hG : ContDiff ℝ ∞ G) :
    deriv (fun s => ∫ y, b y*G (s,y)) 0 = ∫ y, b y*jet G (1,0) (0,y) := by
  let K := (Icc (-1:ℝ) 1) ×ˢ (tsupport b)
  have hK : IsCompact K := isCompact_Icc.prod hc
  have hj := (jet_smooth hG (1,0)).continuous
  obtain ⟨C,hC⟩ := hK.bddAbove_image hj.abs.continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => b y*G (s,y)) (F' := fun s y => b y*jet G (1,0) (s,y))
    (bound := fun y => |b y| * C) (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun s => (hb.mul (sample hG s).continuous).aestronglyMeasurable))
    (mul_int hb hc (sample hG 0).continuous)
    (hb.mul (sample (jet_smooth hG _) 0).continuous).aestronglyMeasurable
    (ae_of_all _ (fun y s hs => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hy : y ∈ tsupport b
      · exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (show (s,y) ∈ K from ⟨hs,hy⟩))) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hy]))
    ((hb.integrable_of_hasCompactSupport hc).abs.mul_const C)
    (ae_of_all _ (fun y s _ => (radius hG s y).const_mul (b y)))
  exact h.2.deriv

end Amplitudes



section Core
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

end Core


section Quadrature
variable {X Y E : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One finite positive angular quadrature works simultaneously over a
compact parameter space. Taking E a product handles the field and the
scaled spatial differential with the same nodes. The weights have exactly
the original total mass, even when the kernel depends on frequency. -/
theorem positive_quadrature (μ : Measure X) [IsFiniteMeasure μ] {F : X × Y → E}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (w : s → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = μ.real univ ∧
      ∀ p : Y, ‖(∫ x, F (x,p) ∂μ)-∑ i, w i • F (i,p)‖ ≤ ε*μ.real univ := by
  classical
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  obtain ⟨S,_,hS,hcov⟩ := (isCompact_univ (X := X)).finite_cover_balls hδ
  let s := hS.toFinset
  let U (i : s) := Metric.ball (i:X) δ
  have hcover : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨hc',hx'⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,hS.mem_toFinset.mpr hc'⟩,hx'⟩
  obtain ⟨u,hu⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U (fun _ => Metric.isOpen_ball) hcover
  have hone (x : X) : ∑ i, u i x = 1 := by simpa only [finsum_eq_sum_of_fintype] using u.sum_eq_one (mem_univ x)
  let w (i : s) := ∫ x, u i x ∂μ
  have intg {g : X → E} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (isClosed_tsupport g).isCompact
  refine ⟨s,w,fun i => integral_nonneg (u.nonneg i),?_,?_⟩
  · unfold w
    rw [← integral_finsetSum Finset.univ (fun i _ => (u i).continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)]
    simp_rw [hone]
    simp [Measure.real]
  · intro p
    let approx (x : X) := ∑ i : s, u i x • F (i,p)
    have ha : Continuous approx := continuous_finsetSum _ (fun i _ => (u i).continuous.smul continuous_const)
    have heq : ∫ x, approx x ∂μ = ∑ i, w i • F (i,p) := by
      unfold approx
      rw [integral_finsetSum Finset.univ (f := fun (i : s) x => u i x • F (i,p))
        (fun i _ => intg ((u i).continuous.smul continuous_const))]
      simp only [integral_smul_const,w]
    have hpoint (x : X) : ‖F (x,p)-approx x‖ ≤ ε := by
      have he : F (x,p)-approx x = ∑ i : s, u i x • (F (x,p)-F (i,p)) := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hone,one_smul,approx]
      rw [he]
      calc
        _ ≤ ∑ i : s, ‖u i x • (F (x,p)-F (i,p))‖ := norm_sum_le _ _
        _ ≤ ∑ i : s, u i x * ε := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.nonneg i x)]
          by_cases hx : u i x = 0
          · simp [hx]
          · have hdist := hu i (subset_tsupport _ (show x ∈ Function.support (u i) from hx))
            change dist x (i:X) < δ at hdist
            have hprod : dist (x,p) ((i:X),p) < δ := by simpa [Prod.dist_eq] using hdist
            exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hd hprod).le) (u.nonneg _ _)
        _ = ε := by rw [← Finset.sum_mul,hone,one_mul]
    have hf : Continuous (fun x : X => F (x,p)) := hF.comp (continuous_id.prodMk continuous_const)
    rw [← heq,← integral_sub (intg hf) (intg ha)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono (intg (hf.sub ha)).norm (integrable_const (μ := μ) ε) hpoint
    simpa [Measure.real,mul_comm] using h

end Quadrature


end KGOscillation
end



/-! Convert the actual periodic signal's finite spectrum into real, analytic
massive packets, preserving the coefficient mass under positive quadrature. -/
noncomputable section
namespace KGSignalPackets
open Function Set MeasureTheory AddCircle KGSignal KGSignal.PeriodicPhase KGAssembly OMA.S_mo_495160
open scoped Topology RealInnerProductSpace ContDiff
local instance : Fact (0 < per) := ⟨by dsimp [per,KGFourierBand.period]; positivity⟩

set_option maxHeartbeats 1200000 in
def oscillation (l s : ℝ) : ℂ := Complex.exp (((l:ℂ)*Complex.I)*(s:ℂ))

set_option maxHeartbeats 1200000 in
private lemma phase_eq (A : ℂ) (l s : ℝ) :
    (A*oscillation l s).re = ‖A‖*Real.cos (|l| *s+(if 0 ≤ l then A.arg else -A.arg)) := by
  have h : (A*oscillation l s).re = ‖A‖*Real.cos (l*s+A.arg) := by
    have he : oscillation l s = Complex.exp (((l*s:ℝ):ℂ)*Complex.I) := by
      unfold oscillation; push_cast; ring_nf
    rw [he,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      ←Complex.norm_mul_cos_arg A,←Complex.norm_mul_sin_arg A,Real.cos_add]
    ring
  rw [h]
  split
  next hh => rw [abs_of_nonneg hh]
  next hh =>
    rw [abs_of_neg (lt_of_not_ge hh),show -l*s+ -A.arg = -(l*s+A.arg) by ring,Real.cos_neg]

set_option maxHeartbeats 1200000 in
/-- Flatten any signed temporal spectrum to the project's real packet type.
Both frequency signs are kept; the negative modes reverse their phase. -/
theorem compile_modes {ι : Type*} [Fintype ι] {m L : ℝ} (hm : 0 ≤ m) (hL : m ≤ L)
    (n : ι → E3) (hn : ∀ i, ‖n i‖ = 1) (l : ι → ℝ) (hl : ∀ i, L ≤ |l i|) (A : ι → ℂ) :
    ∃ Q : Packet m, amplitude Q = ∑ i, ‖A i‖ ∧ (∀ j, L ≤ Q.temporal j) ∧ (∀ j, ∃ i, Q.temporal j = |l i|) ∧
    ∀ t x, Q.massless (t,x) = ∑ i, (A i*oscillation (l i) (t-⟪n i,x⟫)).re := by
  let e := (Fintype.equivFin ι).symm
  let Q : Packet m := {
    count := Fintype.card ι
    temporal := fun j => |l (e j)|
    phase := fun j => if 0 ≤ l (e j) then (A (e j)).arg else -(A (e j)).arg
    weight := fun j => ‖A (e j)‖
    direction := fun j => n (e j)
    unit := fun j => hn _
    band := fun j => pow_le_pow_left₀ hm (hL.trans (hl (e j))) 2
  }
  refine ⟨Q,?_,fun j => hl _,fun j => ⟨e j,rfl⟩,fun t x => ?_⟩
  · simpa [amplitude,Q] using e.sum_comp (fun i => ‖A i‖)
  · unfold Packet.massless
    simp_rw [phase_eq]
    rw [←e.sum_comp (fun i => ‖A i‖*Real.cos (|l i| *(t-⟪n i,x⟫)+(if 0 ≤ l i then (A i).arg else -(A i).arg)))]
    apply Finset.sum_congr rfl
    intro j _
    change ‖A (e j)‖*Real.cos (|l (e j)| *t-|l (e j)| *⟪n (e j),x⟫+_) = _
    rw [mul_sub]

set_option maxHeartbeats 1200000 in
def TimePeriodic (q : ℝ × E3 → ℝ) : Prop := ∀ x, Periodic (fun t => q (t,x)) per

set_option maxHeartbeats 1200000 in
private lemma periodic_field {m : ℝ} (Q : Packet m) (hl : ∀ j, ∃ l : ℤ, Q.temporal j = l) :
    TimePeriodic Q.field := by
  intro x t
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨l,he⟩ := hl j
  unfold KGModes.plane
  dsimp only
  rw [he]
  congr 1
  rw [show (l:ℝ)*(t+per)-KGModes.frequency m l*⟪Q.direction j,x⟫+Q.phase j =
    ((l:ℝ)*t-KGModes.frequency m l*⟪Q.direction j,x⟫+Q.phase j)+(l:ℝ)*per by ring]
  exact Real.cos_periodic.int_mul l _

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable (F : PeriodicPhase P)

set_option maxHeartbeats 1200000 in
def finiteWave (f : C(AddCircle per,ℂ)) (J : ℕ) (s : ℝ) : ℂ :=
  ∑ l ∈ band J, fourierCoeff f l*oscillation l s

set_option maxHeartbeats 1200000 in
/-- An actual analytic massive packet for each positive quadrature of the
retained signal, with an exact massless identity and uniform global mass bound. -/
theorem spectrum_packet {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) :
    ∃ B ≥ (0:ℝ), ∀ {ι : Type*} [Fintype ι] (J : ℕ) (m : ℝ), 0 ≤ m → m ≤ (J:ℝ)^3 →
    ∀ (p : ι → P), (∀ i, p i ∈ K) → ∀ (n : ι → E3), (∀ i, ‖n i‖ = 1) →
    ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) →
    ∃ Q : Packet m, TimePeriodic Q.field ∧ (∀ j, (J:ℝ)^3 ≤ Q.temporal j) ∧
      amplitude Q ≤ (∑ i, w i)*(Real.sqrt (band J).card*B) ∧
      ∀ t x, Q.massless (t,x) = ∑ i, w i*(finiteWave (F.spectrum ha hA hp hT ((J:ℤ)^4) (p i))
        J (t-⟪n i,x⟫)).re := by
  obtain ⟨B,hB,hb⟩ := F.signal_jet_bound hK ha hA hp hT 0
  refine ⟨B,hB,?_⟩
  intro ι inst J m hm hmJ p hpk n hn w hw
  let f (i : ι) := F.spectrum ha hA hp hT ((J:ℤ)^4) (p i)
  have hs (i : ι) (x : AddCircle per) : ‖f i x‖ ≤ B := by
    induction x using QuotientAddGroup.induction_on with
    | _ s =>
      dsimp only [f,KGSignal.PeriodicPhase.spectrum,ContinuousMap.coe_mk,Periodic.lift_coe]
      simpa only [iteratedDeriv_zero,pow_zero,mul_one] using hb ((J:ℤ)^4) s (p i) (hpk i)
  let β := ι × (band J)
  let freq (y : β) : ℝ := (y.2.1:ℤ)
  let coef (y : β) := (w y.1:ℂ)*fourierCoeff (f y.1) y.2.1
  have hl (y : β) : (J:ℝ)^3 ≤ |freq y| := ((band_mem _ _).mp y.2.2).1
  obtain ⟨Q,hq,hbnd,hint,he⟩ := compile_modes hm hmJ (fun y : β => n y.1) (fun y => hn _) freq hl coef
  have hper : TimePeriodic Q.field := periodic_field Q (fun j => by
    obtain ⟨i,hi⟩ := hint j
    exact ⟨|i.2.1|,hi.trans (by simp [freq])⟩)
  refine ⟨Q,hper,hbnd,?_,fun t x => ?_⟩
  · rw [hq,Fintype.sum_prod_type]
    calc
      _ = ∑ i, ∑ l ∈ band J, ‖(w i:ℂ)*fourierCoeff (f i) l‖ := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort (band J) (fun l => ‖(w i:ℂ)*fourierCoeff (f i) l‖)
      _ ≤ _ := KGFourierBand.quadrature_mass f w (band J) hB hw hs
  · rw [he,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [finiteWave,Complex.re_sum,Finset.mul_sum]
    calc
      _ = ∑ l : band J, w i*(fourierCoeff (f i) l.1*oscillation l.1 (t-⟪n i,x⟫)).re := by
        apply Finset.sum_congr rfl
        intro l _
        simp [coef,freq,mul_assoc]
      _ = _ := Finset.sum_coe_sort (band J) (fun l => w i*(fourierCoeff (f i) l*oscillation l (t-⟪n i,x⟫)).re)

set_option maxHeartbeats 1200000 in
abbrev Jet := ℝ × (E3 →L[ℝ] ℝ)

set_option maxHeartbeats 1200000 in
def rayJet (r : ℝ) (u : ℝ → ℂ) (n : E3) (z : ℝ × E3) : Jet :=
  let s := z.1-⟪n,z.2⟫
  ((u s).re,(-r*(deriv u s).re) • innerSL ℝ n)

set_option maxHeartbeats 1200000 in
private lemma ray_diff {u : ℝ → ℂ} (hu : Differentiable ℝ u) (n : E3) (t : ℝ) (x : E3) :
    HasFDerivAt (fun y => (u (t-⟪n,y⟫)).re)
      ((-(deriv u (t-⟪n,x⟫)).re) • innerSL ℝ n) x := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (t-⟪n,x⟫) (hu _).hasDerivAt
  have hz := (innerSL ℝ n).hasFDerivAt.const_sub t (x := x)
  simpa only [Function.comp_def,Complex.reCLM_apply,innerSL_apply_apply,neg_smul,smul_neg] using hd.comp_hasFDerivAt x hz

set_option maxHeartbeats 1200000 in
private lemma jet_error {u v : ℝ → ℂ} {C k : ℝ} (hk : 0 < k) (n : E3) (hn : ‖n‖ = 1)
    (z : ℝ × E3) (h : ∀ s, ‖u s-v s‖+‖deriv u s-deriv v s‖/k ≤ C) :
    ‖rayJet k⁻¹ u n z-rayJet k⁻¹ v n z‖ ≤ C := by
  let s := z.1-⟪n,z.2⟫
  have hi := h s
  apply norm_prod_le_iff.mpr
  constructor
  · change |(u s).re-(v s).re| ≤ C
    exact (Complex.abs_re_le_norm (u s-v s)).trans (by linarith [div_nonneg (norm_nonneg (deriv u s-deriv v s)) hk.le])
  · change ‖(-k⁻¹*(deriv u s).re) • innerSL ℝ n-(-k⁻¹*(deriv v s).re) • innerSL ℝ n‖ ≤ C
    rw [←sub_smul,show -k⁻¹*(deriv u s).re- -k⁻¹*(deriv v s).re =
      -(k⁻¹*((deriv u s-deriv v s).re)) by simp; ring,norm_smul,innerSL_apply_norm,hn,mul_one,
      Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hk)]
    calc
      _ ≤ k⁻¹*‖deriv u s-deriv v s‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ = ‖deriv u s-deriv v s‖/k := by ring
      _ ≤ _ := by linarith [norm_nonneg (u s-v s)]

set_option maxHeartbeats 1200000 in
private lemma smooth_finiteWave (f : C(AddCircle per,ℂ)) (J : ℕ) : ContDiff ℝ ∞ (finiteWave f J) :=
  ContDiff.sum (fun _ _ => contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)

set_option maxHeartbeats 1200000 in
/-- Differentiating a finite positive quadrature gives exactly the same
quadrature of spatial differentials. -/
private lemma sampled_jet {ι : Type*} [Fintype ι] (r : ℝ) (w : ι → ℝ) (n : ι → E3)
    (u : ι → ℝ → ℂ) (hu : ∀ i, Differentiable ℝ (u i))
    (q : ℝ × E3 → ℝ) (hq : ∀ t x, q (t,x) = ∑ i, w i*((u i) (t-⟪n i,x⟫)).re)
    (z : ℝ × E3) :
    (q z,r • spatial q z.1 z.2) = ∑ i, w i • rayJet r (u i) (n i) z := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact hq z.1 z.2
  · have H := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (ray_diff (hu i) (n i) z.1 z.2).const_mul (w i))
    have hh : (fun x => q (z.1,x)) = _ := funext (hq z.1)
    change r • fderiv ℝ (fun x => q (z.1,x)) z.2 = _
    rw [hh,H.fderiv,Finset.smul_sum]
    simp only [Prod.snd_sum,Prod.smul_snd,rayJet]
    apply Finset.sum_congr rfl
    intro i _
    ext y
    simp [smul_eq_mul]
    ring

set_option maxHeartbeats 1200000 in
private def tJet (U : ℝ × P → ℂ) (z : ℝ × P) := fderiv ℝ U z (1,0)

set_option maxHeartbeats 1200000 in
omit [CompleteSpace P] in
private lemma jetline {U : ℝ × P → ℂ} (hU : ContDiff ℝ ∞ U) (p : P) (s : ℝ) :
    deriv (fun t => U (t,p)) s = tJet U (s,p) := by
  apply HasDerivAt.deriv
  exact (hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))

set_option maxHeartbeats 1200000 in
omit [CompleteSpace P] in
private lemma continuous_rayJet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : ℝ × P → ℂ} (hU : ContDiff ℝ ∞ U) {p : X → P} (hp : Continuous p)
    {n : X → E3} (hn : Continuous n) {z : Y → ℝ × E3} (hz : Continuous z) (r : ℝ) :
    Continuous (fun y : X × Y => rayJet r (fun t => U (t,p y.1)) (n y.1) (z y.2)) := by
  have hs : Continuous (fun y : X × Y => (z y.2).1-⟪n y.1,(z y.2).2⟫) :=
    (continuous_fst.comp (hz.comp continuous_snd)).sub ((hn.comp continuous_fst).inner
      (continuous_snd.comp (hz.comp continuous_snd)))
  have ht' : ContDiff ℝ ∞ (tJet U) := (hU.fderiv_right (by simp)).clm_apply contDiff_const
  have ht := ht'.continuous
  simp only [rayJet,jetline hU]
  exact (Complex.continuous_re.comp (hU.continuous.comp (hs.prodMk (hp.comp continuous_fst)))).prodMk
    ((continuous_const.mul (Complex.continuous_re.comp (ht.comp (hs.prodMk (hp.comp continuous_fst))))).smul
      ((innerSL ℝ).continuous.comp (hn.comp continuous_fst)))

section Angular
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

set_option maxHeartbeats 1200000 in
def angularWave (U : ℝ × P → ℂ) (p : X → P) (n : X → E3) (z : ℝ × E3) : ℝ :=
  ∫ i, (U (z.1-⟪n i,z.2⟫,p i)).re ∂μ

set_option maxHeartbeats 1200000 in
private lemma derivative_integral {f : X × E3 → ℝ} {d : X × E3 → E3 →L[ℝ] ℝ}
    (hf : Continuous f) (hd : Continuous d) (hder : ∀ i x, HasFDerivAt (fun y => f (i,y)) (d (i,x)) x)
    (x : E3) : HasFDerivAt (fun y => ∫ i, f (i,y) ∂μ) (∫ i, d (i,x) ∂μ) x := by
  let B := Metric.closedBall x 1
  obtain ⟨C,hC⟩ := ((isCompact_univ (X := X)).prod (isCompact_closedBall x 1)).bddAbove_image hd.norm.continuousOn
  have hfc (y : E3) : Continuous (fun i : X => f (i,y)) := hf.comp (continuous_id.prodMk continuous_const)
  have hdc : Continuous (fun i : X => d (i,x)) := hd.comp (continuous_id.prodMk continuous_const)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun y i => f (i,y)) (F' := fun y i => d (i,y)) (bound := fun _ => C) (s := B)
    (Metric.closedBall_mem_nhds x one_pos) (Filter.Eventually.of_forall (fun y => (hfc y).aestronglyMeasurable))
    ((hfc x).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact) hdc.aestronglyMeasurable
    (ae_of_all _ (fun i y hy => hC (mem_image_of_mem _ (show (i,y) ∈ (univ : Set X) ×ˢ B from ⟨mem_univ _,hy⟩))))
    (integrable_const C) (ae_of_all _ (fun i y _ => hder i y))

set_option maxHeartbeats 1200000 in
omit [CompleteSpace P] in
/-- The differential of the genuine angular integral equals the integral of
the spatial differentials of its retarded rays. -/
theorem angular_jet {U : ℝ × P → ℂ} (hU : ContDiff ℝ ∞ U)
    {p : X → P} (hp : Continuous p) {n : X → E3} (hn : Continuous n) (r : ℝ) (z : ℝ × E3) :
    (angularWave μ U p n z,r • spatial (angularWave μ U p n) z.1 z.2) =
      ∫ i, rayJet r (fun t => U (t,p i)) (n i) z ∂μ := by
  let kernel (v : X × E3) := (U (z.1-⟪n v.1,v.2⟫,p v.1)).re
  let D (v : X × E3) := (rayJet 1 (fun t => U (t,p v.1)) (n v.1) (z.1,v.2)).2
  have cont := continuous_rayJet hU hp hn (z := fun x : E3 => (z.1,x)) (continuous_const.prodMk continuous_id) 1
  have hc : Continuous kernel := continuous_fst.comp cont
  have hd : Continuous D := continuous_snd.comp cont
  have hder (i : X) (x : E3) : HasFDerivAt (fun y => kernel (i,y)) (D (i,x)) x := by
    have hs : Differentiable ℝ (fun t => U (t,p i)) := (hU.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    simpa only [kernel,D,rayJet,neg_one_mul] using ray_diff hs (n i) z.1 x
  have hi := derivative_integral μ hc hd hder z.2
  have hc' := continuous_rayJet hU hp hn (z := fun _ : Unit => z) continuous_const r
  have hJ : Integrable (fun i => rayJet r (fun t => U (t,p i)) (n i) z) μ :=
    (hc'.comp (continuous_id.prodMk (continuous_const (y := ())))).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  apply Prod.ext
  · exact (fst_integral hJ).symm
  · change r • fderiv ℝ (fun x => ∫ i, kernel (i,x) ∂μ) z.2 = _
    rw [hi.fderiv,←integral_smul,snd_integral hJ]
    apply integral_congr_ae
    filter_upwards with i
    dsimp [D,rayJet]
    rw [smul_smul]
    congr 1; ring

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]

set_option maxHeartbeats 1200000 in
/-- Finite positive quadrature, truncation and exact massive replacement
for the constructed angular wave on any compact observation family. Both
constants are independent of the carrier, radius, observation space, mass,
measure and quadrature. -/
theorem massive_approximation {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) :
    ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (J : ℕ), 1 ≤ J →
    ∀ m : ℝ, 0 ≤ m → m ≤ (J:ℝ)^3 → ∀ (p : X → P), Continuous p → (∀ i, p i ∈ K) →
    ∀ n : X → E3, Continuous n → (∀ i, ‖n i‖ = 1) →
    ∀ z : Y → ℝ × E3, Continuous z → ∀ ε > (0:ℝ),
    ∃ Q : Packet m, TimePeriodic Q.field ∧ (∀ j, (J:ℝ)^3 ≤ Q.temporal j) ∧
      amplitude Q ≤ μ.real univ*(Real.sqrt (band J).card*B) ∧
      ∀ y, let k := (J:ℝ)^4
           let W := angularWave μ (F.signal (modulate A ((J:ℤ)^4))) p n
           ‖(W (z y),k⁻¹ • spatial W (z y).1 (z y).2) -
             (Q.field (z y),k⁻¹ • spatial Q.field (z y).1 (z y).2)‖ ≤
           μ.real univ*(ε+C/J) + amplitude Q * ((m^2/(J:ℝ)^3)*‖(z y).2‖+
             k⁻¹*(m^2/(J:ℝ)^3+m^2*‖(z y).2‖)) := by
  classical
  obtain ⟨B,hB,hpack⟩ := spectrum_packet F hK ha hA hp hT
  obtain ⟨C,hC,htr⟩ := F.truncation hK ha hA hp hT
  refine ⟨B,hB,C,hC,fun J hJ m hm hmJ p hpc hpk n hnc hn z hzc ε hε => ?_⟩
  let k := (J:ℝ)^4
  let r := k⁻¹
  let U := F.signal (modulate A ((J:ℤ)^4))
  have hU : ContDiff ℝ ∞ U := F.smooth_signal (modulate_smooth ha _) (F.modulate_active hA _)
  let V (i : X) := finiteWave (F.spectrum ha hA hp hT ((J:ℤ)^4) (p i)) J
  have hJpos : 0 < J := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨S,w,hw,hmass,hquad⟩ := KGOscillation.positive_quadrature μ (continuous_rayJet hU hpc hnc hzc r) hε
  obtain ⟨Q,hper,hfreq,hamp,heq⟩ := hpack J m hm hmJ (fun i : S => p i) (fun i => hpk _) (fun i => n i)
    (fun i => hn _) w hw
  rw [hmass] at hamp
  refine ⟨Q,hper,hfreq,hamp,fun y => ?_⟩
  let W := angularWave μ U p n
  let hjet (u : ℝ × E3 → ℝ) : Jet := (u (z y),r • spatial u (z y).1 (z y).2)
  let Z (u : X → ℝ → ℂ) (i : S) := rayJet r (u i) (n i) (z y)
  let u (i : X) (t : ℝ) := U (t,p i)
  have h₁ : ‖hjet W - ∑ i, w i • Z u i‖ ≤ ε*μ.real univ := by
    rw [show hjet W = _ from angular_jet μ hU hpc hnc r (z y)]
    exact hquad y
  have h₂ : ‖(∑ i, w i • Z u i)-(∑ i, w i • Z V i)‖ ≤ μ.real univ*(C/J) := by
    rw [←Finset.sum_sub_distrib,←hmass,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [←smul_sub (w i) (Z u i) (Z V i),norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact jet_error hk (n i) (hn i) (z y) (fun s => by
      dsimp [u,U,V,k]
      unfold finiteWave
      simpa only [oscillation,Complex.ofReal_intCast,Int.cast_pow,Int.cast_natCast] using htr J hJ (p i) (hpk i) s)
  have hsamp : hjet Q.massless = ∑ i, w i • Z V i :=
    sampled_jet r w (fun i : S => n i) (fun i => V i)
      (fun i => (smooth_finiteWave _ J).differentiable (by simp)) Q.massless heq (z y)
  have htrf := Q.transfer hk (L := (J:ℝ)^3) (by positivity) hfreq (z y).1 (z y).2
  let E := amplitude Q*((m^2/(J:ℝ)^3)*‖(z y).2‖+r*(m^2/(J:ℝ)^3+m^2*‖(z y).2‖))
  have h₃ : ‖hjet Q.massless-hjet Q.field‖ ≤ E := by
    rw [norm_sub_rev]
    apply norm_prod_le_iff.mpr
    have h₀ := norm_nonneg (k⁻¹ • (spatial Q.field (z y).1 (z y).2-spatial Q.massless (z y).1 (z y).2))
    constructor
    · exact (le_add_of_nonneg_right h₀).trans htrf
    · change ‖r • _ - r • _‖ ≤ _
      rw [←smul_sub r (spatial Q.field _ _) (spatial Q.massless _ _)]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans htrf
  have tri (a b c : Jet) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by simpa only [dist_eq_norm] using dist_triangle a b c
  have h₁₂ := (tri (hjet W) (∑ i, w i • Z u i) (∑ i, w i • Z V i)).trans (add_le_add h₁ h₂)
  rw [←hsamp] at h₁₂
  change ‖hjet W-hjet Q.field‖ ≤ _
  exact ((tri _ (hjet Q.massless) _).trans (add_le_add h₁₂ h₃)).trans_eq (by dsimp [E,r,k]; ring)

set_option maxHeartbeats 1200000 in
private lemma sqrt_band_card {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt (band (j^2)).card ≤ 2*(j:ℝ)^5 := by
  have hcard := Finset.card_le_card (t := Finset.Icc (-((j^2:ℕ):ℤ)^5) (((j^2:ℕ):ℤ)^5))
    (Finset.filter_subset (fun l : ℤ => (((j^2:ℕ):ℤ)^3 ≤ |l|)) _)
  change (band (j^2)).card ≤ _ at hcard
  rw [Int.card_Icc] at hcard
  have h' : (0:ℤ) ≤ ((j^2:ℕ):ℤ)^5+1-(-((j^2:ℕ):ℤ)^5) := by rw [sub_neg_eq_add]; positivity
  have h := Int.ofNat_le.mpr hcard
  rw [Int.toNat_of_nonneg h'] at h
  have hh : ((band (j^2)).card:ℝ) ≤ ((j:ℝ)^2)^5+1-(-((j:ℝ)^2)^5) := by exact_mod_cast h
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    nlinarith [one_le_pow₀ (n := 10) hj']

set_option maxHeartbeats 1200000 in
private lemma transfer_scale {j m R B : ℝ} (hj : 1 ≤ j) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    (2*j^5*B)*(m^2/(j^2)^3*R+((j^2)^4)⁻¹*(m^2/(j^2)^3+m^2*R)) ≤
      4*B*m^2*(1+R)/j := by
  have hj' : 0 < j := by linarith
  have h₁ : 1/j^6 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hj)
  have h₂ : 1/j^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hj)
  have h₃ : (1/j^2)*(1/j^6+R) ≤ 1+R :=
    (mul_le_of_le_one_left (by positivity) h₂).trans (add_le_add h₁ le_rfl)
  calc
    _ = (2*B*m^2/j)*(R+(1/j^2)*(1/j^6+R)) := by field_simp
    _ ≤ (2*B*m^2/j)*(R+(1+R)) := by gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ hj').mpr
      field_simp
      nlinarith [mul_nonneg hB (sq_nonneg m)]

set_option maxHeartbeats 1200000 in
/-- A quantitative sequence of genuine massive analytic fields. For carrier
j^8 the global amplitude is O(j^5) and the scaled C1 comparison error is
O((1+|x|)/j) on the chosen compact observation family. -/
theorem massive_sequence {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) (m : ℝ) (hm : 0 ≤ m) (p : X → P) (hpc : Continuous p) (hpk : ∀ i, p i ∈ K)
    (n : X → E3) (hnc : Continuous n) (hn : ∀ i, ‖n i‖ = 1) :
    ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (j : ℕ), 1 ≤ j → m ≤ ((j:ℝ)^2)^3 →
      ∀ z : Y → ℝ × E3, Continuous z → ∃ Q : Packet m,
        amplitude Q ≤ B*(j:ℝ)^5 ∧
        TimePeriodic Q.field ∧ ContDiff ℝ ⊤ Q.field ∧ (∀ t x, kg m Q.field t x = 0) ∧
        ∀ y, let W := angularWave μ (F.signal (modulate A (((j^2:ℕ):ℤ)^4))) p n
             let r := (((j:ℝ)^2)^4)⁻¹
             ‖(W (z y),r • spatial W (z y).1 (z y).2) -
               (Q.field (z y),r • spatial Q.field (z y).1 (z y).2)‖ ≤ C*(1+‖(z y).2‖)/j := by
  obtain ⟨B,hB,C,hC,h⟩ := massive_approximation F μ (Y := Y) hK ha hA hp hT
  let M := μ.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨2*M*B,by positivity,M*(1+C)+4*(M*B)*m^2,by positivity,fun j hj hjm z hz => ?_⟩
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hjp : 0 < (j:ℝ) := by linarith
  obtain ⟨Q,hper,_,ham,herr⟩ := h (j^2) (one_le_pow₀ hj) m hm (by simpa using hjm)
    p hpc hpk n hnc hn z hz (1/(j:ℝ)^2) (by positivity)
  have hamp : amplitude Q ≤ 2*(j:ℝ)^5*(M*B) := by
    calc
      _ ≤ _ := ham
      _ ≤ M*((2*(j:ℝ)^5)*B) := by gcongr; exact sqrt_band_card hj
      _ = _ := by ring
  refine ⟨Q,hamp.trans_eq (by ring),hper,Q.smooth,Q.solves,fun y => ?_⟩
  have he := herr y
  simp only [Nat.cast_pow] at he
  let R := ‖(z y).2‖
  have hR : 0 ≤ R := norm_nonneg _
  have htr := (mul_le_mul_of_nonneg_right hamp
    (show 0 ≤ m^2/((j:ℝ)^2)^3*R+(((j:ℝ)^2)^4)⁻¹*(m^2/((j:ℝ)^2)^3+m^2*R) by positivity)).trans
    (transfer_scale hj' hR (mul_nonneg hM hB))
  have herr₁ : M*(1/(j:ℝ)^2+C/(j:ℝ)^2) ≤ M*(1+C)*(1+R)/j := by
    have hjj : (j:ℝ) ≤ (j:ℝ)^2 := by nlinarith
    calc
      _ = (M*(1+C))/(j:ℝ)^2 := by ring
      _ ≤ (M*(1+C))/j := div_le_div_of_nonneg_left (by positivity) hjp hjj
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (show 0 ≤ M*(1+C) by positivity) hR]) hjp.le
  exact he.trans ((add_le_add herr₁ htr).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
private lemma same_time_jet {W : ℝ × E3 → ℝ} (hW : TimePeriodic W) (r : ℝ) (x : E3) :
    Periodic (fun t => (W (t,x),r • spatial W t x)) per := by
  intro t
  have hfun : (fun y => W (t+per,y)) = fun y => W (t,y) := funext (fun y => hW y t)
  exact Prod.ext (hW x t) (congrArg (fun f : E3 → ℝ => r • fderiv ℝ f x) hfun)

set_option maxHeartbeats 1200000 in
/-- One massive field works at every real time throughout any requested
spatial ball. The constants are independent of the ball, so its radius may
increase with j. -/
theorem cylinder_sequence {K : Set P} (hK : IsCompact K) {A : ℝ × P → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) (m : ℝ) (hm : 0 ≤ m) (p : X → P) (hpc : Continuous p) (hpk : ∀ i, p i ∈ K)
    (n : X → E3) (hnc : Continuous n) (hn : ∀ i, ‖n i‖ = 1) :
    ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ j : ℕ, 1 ≤ j → m ≤ ((j:ℝ)^2)^3 → ∀ R : ℝ,
      ∃ Q : Packet m, amplitude Q ≤ B*(j:ℝ)^5 ∧ TimePeriodic Q.field ∧
        ContDiff ℝ ⊤ Q.field ∧ (∀ t x, kg m Q.field t x = 0) ∧
        ∀ (t : ℝ) (x : E3), ‖x‖ ≤ R →
        let W := angularWave μ (F.signal (modulate A (((j^2:ℕ):ℤ)^4))) p n
        let r := (((j:ℝ)^2)^4)⁻¹
        ‖(W (t,x),r • spatial W t x) - (Q.field (t,x),r • spatial Q.field t x)‖ ≤ C*(1+‖x‖)/j := by
  let Y := Icc (0:ℝ) per × Metric.closedBall (0:E3) (1:ℝ)
  let z (R : ℝ) (y : Y) := (y.1.1,R • y.2.1)
  have hz (R : ℝ) : Continuous (z R) := (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B,hB,C,hC,h⟩ := massive_sequence F μ (Y := Y) hK ha hA hp hT m hm p hpc hpk n hnc hn
  refine ⟨B,hB,C,hC,fun j hj hmj R => ?_⟩
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Q,hamp,hper,han,hkg,herr⟩ := h j hj hmj (z S) (hz S)
  refine ⟨Q,hamp,hper,han,hkg,fun t x hx => ?_⟩
  let k := ((j^2:ℕ):ℤ)^4
  let W := angularWave μ (F.signal (modulate A k)) p n
  let r := (((j:ℝ)^2)^4)⁻¹
  have hW : TimePeriodic W := by
    intro x t
    apply integral_congr_ae
    filter_upwards with i
    change (F.signal (modulate A k) (t+per-⟪n i,x⟫,p i)).re = _
    rw [show t+per-⟪n i,x⟫ = (t-⟪n i,x⟫)+F.T by rw [hT]; ring]
    exact congrArg Complex.re (F.periodic_signal (F.modulate_period hp hT k) (p i) (t-⟪n i,x⟫))
  have htime := (same_time_jet hW r x).sub (same_time_jet hper r x)
  obtain ⟨t',ht',he⟩ := htime.exists_mem_Ico₀ (hT ▸ F.T_pos) t
  let xx := S⁻¹ • x
  have hxx : xx ∈ Metric.closedBall (0:E3) 1 := by
    simp only [Metric.mem_closedBall,dist_zero_right,xx,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hS]
    rw [inv_mul_eq_div,div_le_one hS]
    exact hx.trans (le_max_left _ _)
  let y : Y := (⟨t',ht'.1,ht'.2.le⟩,⟨xx,hxx⟩)
  have hz' : z S y = (t',x) := Prod.ext rfl (by simp [z,y,xx,smul_smul,hS.ne'])
  suffices hgoal : ‖(W (t,x),r • spatial W t x)-(Q.field (t,x),r • spatial Q.field t x)‖ ≤ C*(1+‖x‖)/j by
    simpa only [W,k,r,Int.cast_pow] using hgoal
  change (W (t,x),r • spatial W t x)-(Q.field (t,x),r • spatial Q.field t x) = _ at he
  rw [he]
  simpa only [Pi.sub_apply,hz',W,r,k,Int.cast_pow] using herr y

end Angular

end KGSignalPackets
end



/-! Cancellation of the assembled retarded-time signal at observations that
converge to a point away from the simultaneous track. -/
noncomputable section
namespace KGSignalLocalization
open KGSignal KGSignal.PeriodicPhase KGOscillation Set Filter MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : PeriodicPhase Chart)

set_option maxHeartbeats 800000 in
/-- Every other physical preimage of the focused time is uniformly
separated from an active preimage, even if the track is superluminal. -/
theorem active_root_gap {t u : ℝ} {p : Chart} (hD : 4*F.d ≤ F.D (u,p))
    (he : F.g (u,p) = F.g (t,p)) : u = t ∨ 2*F.h < |u-t| := by
  by_contra! h
  obtain ⟨hne,hclose⟩ := h
  have hc : Continuous (fun v => F.g (v,p)) := F.smooth_g.continuous.comp (continuous_id.prodMk continuous_const)
  have hnon (v : ℝ) (hv : |v-u| ≤ 2*F.h) : deriv (fun r => F.g (r,p)) v ≠ 0 := by
    rw [(F.derivative v p).deriv]
    linarith [(abs_le.mp (F.osc u v p hv)).1,F.dpos]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero hlt hc.continuousOn he
    apply hnon v _ hv'
    rw [abs_of_nonpos (by linarith : u-t ≤ 0)] at hclose
    rw [abs_of_nonneg (by linarith [hv.1] : 0 ≤ v-u)]
    linarith [hv.2]
  · obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_zero hlt hc.continuousOn he.symm
    apply hnon v _ hv'
    rw [abs_of_nonneg (by linarith : 0 ≤ u-t)] at hclose
    rw [abs_of_nonpos (by linarith [hv.2] : v-u ≤ 0)]
    linarith [hv.1]

set_option maxHeartbeats 800000 in
def diagonalCut (h s : ℝ) := Real.smoothTransition (2-(s/h)^2)

set_option maxHeartbeats 800000 in
lemma diagonalCut_smooth (h : ℝ) : ContDiff ℝ ∞ (diagonalCut h) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const h).pow 2))

set_option maxHeartbeats 800000 in
lemma diagonalCut_one {h s : ℝ} (hh : 0 < h) (hs : |s| ≤ h) : diagonalCut h s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hd : |s/h| ≤ 1 := by rw [abs_div,abs_of_pos hh]; exact (div_le_one hh).mpr hs
  nlinarith [sq_abs (s/h),abs_nonneg (s/h)]

set_option maxHeartbeats 800000 in
lemma diagonalCut_zero {h s : ℝ} (hh : 0 < h) (hs : 2*h ≤ |s|) : diagonalCut h s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hd : 2 ≤ |s/h| := by rw [abs_div,abs_of_pos hh]; exact (le_div_iff₀ hh).mpr hs
  nlinarith [sq_abs (s/h)]

set_option maxHeartbeats 800000 in
/-- A genuine smooth cutoff recovers precisely the diagonal density from
the global signal at focus. Its argument is invariant under simultaneous
period shifts of the observation and the chart index. -/
theorem diagonal_density {A : ℝ × Chart → ℂ} (hA : F.Active A) (t : ℝ) (p : Chart) :
    (∑' j : ℤ, (diagonalCut F.h (F.τ j (F.g (t,p),p)-t):ℂ)*
      F.piece A j (F.g (t,p),p)) = A (t,p) := by
  rw [←F.fiber_sum hA (s := F.g (t,p)) rfl]
  apply tsum_congr
  intro j
  by_cases he : F.τ j (F.g (t,p),p) = t
  · simp [he,diagonalCut_one F.hpos (show |(0:ℝ)| ≤ F.h by simpa using F.hpos.le)]
  rw [if_neg he]
  by_cases hz : F.piece A j (F.g (t,p),p) = 0
  · simp [hz]
  obtain ⟨hroot,_⟩ := F.piece_match hA hz
  have hg := active_root_gap F (hA _ _ (mul_ne_zero_iff.mp hz).2) hroot
  rw [diagonalCut_zero F.hpos (hg.resolve_left he).le]
  simp

set_option maxHeartbeats 800000 in
/-- The inverse branch through an active physical time has the actual
retarded slope. This is the first-order core phase before the angular integral. -/
theorem focus_jet {A : ℝ × Chart → ℂ} (hA : F.Active A) {j : ℤ} {t : ℝ} {p : Chart}
    (ha : A (t,p) ≠ 0) (hw : weight F.h (t-F.center j) ≠ 0) (v : ℝ) :
    HasDerivAt (fun r => F.τ j (F.g (t,p)+r*v,p)) (v/F.D (t,p)) 0 := by
  let a := F.center j
  have ht := weight_support F.hpos hw
  have hD := hA t p ha
  have ho := (abs_le.mp (F.osc a t p (by change |t-F.center j| ≤ _; linarith [F.hpos]))).2
  have gate : F.gate a p = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ F.dpos).mpr (by linarith))
  have hnear : (fun u => F.lift a (u,p)) =ᶠ[𝓝 t] fun u => F.g (u,p) := by
    have hn : ∀ᶠ u in 𝓝 t, |u-a| < F.h :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt continuousAt_const ht
    filter_upwards [hn] with u hu
    simp [Phase.lift,gate,clip_eq F.hpos hu.le]
  have hbase := F.τ_on_root hA (j := j) (s := F.g (t,p)) rfl ha hw
  let f (r : ℝ) := F.τ j (F.g (t,p)+r*v,p)
  have hf : ContDiff ℝ ∞ f := (F.smooth_inv a).comp
    ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const)
  have h₀ : f 0 = t := by simpa [f] using hbase
  have hlin : HasDerivAt (fun u => F.lift a (u,p)) (F.D (t,p)) (f 0) :=
    h₀ ▸ (F.derivative t p).congr_of_eventuallyEq hnear
  have hid (r : ℝ) : F.lift a (f r,p) = F.g (t,p)+r*v := F.lift_inv a _ p
  have hc := hlin.comp 0 ((hf.differentiable (by simp) 0).hasDerivAt)
  have he := hc.unique ((((hasDerivAt_id (0:ℝ)).mul_const v).const_add (F.g (t,p))).congr_of_eventuallyEq
    (Eventually.of_forall hid))
  apply (hf.differentiable (by simp) 0).hasDerivAt.congr_deriv
  apply (eq_div_iff (by linarith [F.dpos] : F.D (t,p) ≠ 0)).mpr
  simpa [mul_comm] using he


set_option maxHeartbeats 800000 in
lemma angular_same {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × Chart → ℝ} (hs : ContDiff ℝ ∞ G) {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    (v : Chart) (offset : ℕ → ℝ) :
    LocallySame v (fun j y => G (p j,y)+offset j) (fun y => G (p₀,y)) := by
  intro K hK ε hε
  let T := (insert p₀ (range p)) ×ˢ K
  let J (z : P × Chart) := fderiv ℝ G z (0,v)
  have hJs : ContDiff ℝ ∞ J := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hJ := hJs.continuous
  have hT : IsCompact T := hp.isCompact_insert_range.prod hK
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp (hT.uniformContinuousOn_of_continuous hJ.continuousOn) ε hε
  have he (t : P) (y : Chart) : D v (fun x => G (t,x)) y = J (t,y) := by
    have hh := (hs.differentiable (by simp) (t,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    unfold D J
    rw [show fderiv ℝ (fun x => G (t,x)) y = _ from hh.fderiv]
    simp
  filter_upwards [Metric.tendsto_nhds.mp hp δ hδ] with j hj
  intro y hy
  have hh : DifferentiableAt ℝ (fun x => G (p j,x)) y :=
    (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have h := hδ' (p j,y) ⟨subset_insert _ _ (mem_range_self j),hy⟩ (p₀,y) ⟨mem_insert _ _,hy⟩
    (by simpa [Prod.dist_eq] using hj)
  change |fderiv ℝ (fun x => G (p j,x)+offset j) y v-D v (fun x => G (p₀,x)) y| ≤ ε
  rw [(hh.hasFDerivAt.add_const _).fderiv]
  change |D v (fun x => G (p j,x)) y-D v (fun x => G (p₀,x)) y| ≤ ε
  simpa only [he,Real.dist_eq] using h.le

set_option maxHeartbeats 800000 in
def args (n : Chart → E) (z : (ℝ × E) × Chart) := (z.1.1-⟪n z.2,z.1.2⟫,z.2)

set_option maxHeartbeats 800000 in
lemma smooth_args {n : Chart → E} (hn : ContDiff ℝ ∞ n) : ContDiff ℝ ∞ (args n) :=
  ((contDiff_fst.comp contDiff_fst).sub ((hn.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd

set_option maxHeartbeats 800000 in
private lemma piece_decay {n : Chart → E} (hn : ContDiff ℝ ∞ n) {c : ℝ → E} (hc : Differentiable ℝ c)
    (hg : ∀ t p, F.g (t,p) = t-⟪n p,c t⟫) (hD : ∀ t p, F.D (t,p) = 1-⟪n p,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test}
    (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {z : ℕ → ℝ × E} {z₀ : ℝ × E} (hz : Tendsto z atTop (𝓝 z₀)) (hoff : z₀.2 ≠ c z₀.1)
    (j : ℤ) (Q : ℂ →L[ℝ] ℝ) {k : ℕ → ℝ} (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop) (θ : ℝ) :
    Tendsto (fun i => ∫ y, b y*Q (F.piece A j (args n (z i,y)))*
      Real.cos (k i*F.τ j (args n (z i,y))+θ)) atTop (𝓝 0) := by
  let G := F.τ j ∘ args n
  let a := F.piece A j ∘ args n
  let B := Q ∘ a
  have hG : ContDiff ℝ ∞ G := (F.smooth_inv (F.center j)).comp (smooth_args hn)
  have h₁ : ContDiff ℝ ∞ a := (F.smooth_piece ha j).comp (smooth_args hn)
  have hB : ContDiff ℝ ∞ B := Q.contDiff.comp h₁
  let g (y : Chart) := G (z₀,y)
  let limit (y : Chart) := b y * B (z₀,y)
  let wave (i : ℕ) (y : Chart) := b y * B (z i,y)
  let phase (i : ℕ) (y : Chart) := G (z i,y)+θ/k i
  have hsub {y} (hy : limit y ≠ 0) : b y ≠ 0 ∧ a (z₀,y) ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hy
    exact ⟨h₁,fun h => h₂ (by simp [B,h])⟩
  have hpatch' : SpherePatch n {y | limit y ≠ 0} :=
    ⟨fun y hy => hpatch.diff y (hsub hy).1,fun y hy => hpatch.unit y (hsub hy).1,
     hpatch.inj.mono (fun _ hy => (hsub hy).1),fun y hy => hpatch.normal y (hsub hy).1⟩
  have he (y : Chart) (hy : a (z₀,y) ≠ 0) : g y = z₀.1 + ⟪n y,c (g y)-z₀.2⟫ := by
    have hh := (F.piece_match hA hy).1
    change F.g (g y,y) = z₀.1-⟪n y,z₀.2⟫ at hh
    rw [hg] at hh
    rw [inner_sub_right]; linarith
  have heq (y : Chart) (hy : limit y ≠ 0) :
      g =ᶠ[𝓝 y] fun v => z₀.1+⟪n v,c (g v)-z₀.2⟫ := by
    have hcont : Continuous (fun v => a (z₀,v)) := h₁.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hcont.continuousAt.eventually_ne (hsub hy).2] with v hv
    exact he v hv
  have hv (y : Chart) (hy : limit y ≠ 0) : 1-⟪n y,deriv c (g y)⟫ ≠ 0 := by
    have ham := (mul_ne_zero_iff.mp (hsub hy).2).2
    have hh := hA (g y) y ham
    rw [hD] at hh
    linarith [F.dpos]
  have hlim := off_diagonal_decay (hg := hG.comp (contDiff_const.prodMk contDiff_id))
    (ha := hb.mul (hB.comp (contDiff_const.prodMk contDiff_id))) hs.mul_right hpatch' hc z₀.1 z₀.2
    heq hv (fun y _ => or_iff_not_imp_left.mpr (fun h => by rw [not_not.mp h]; exact hoff.symm))
    (f := phase) (fun i => (hG.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const)
    (angular_same hG hz _ _) (angular_same hG hz _ _) hk
    (A := wave) (fun i => hb.continuous.mul (hB.continuous.comp (continuous_const.prodMk continuous_id)))
    (fun _ => hs.mul_right) (compact_amplitude hb.continuous hs hB.continuous hz)
  apply hlim.congr
  intro i
  apply integral_congr_ae
  filter_upwards with y
  change _ * Real.cos (k i*(G (z i,y)+θ/k i)) = _
  rw [mul_add,mul_div_cancel₀ _ (hkp i).ne']
  rfl

set_option maxHeartbeats 800000 in
/-- The real, fully recombined signal on one compact injective angular chart
decays for *moving* observations with an off-track limit. No condition on the
speed of the original periodic track enters the cancellation. -/
theorem off_track {n : Chart → E} (hn : ContDiff ℝ ∞ n) (hnorm : ∀ y, ‖n y‖ ≤ 1)
    {c : ℝ → E} (hc : Differentiable ℝ c) (hg : ∀ t p, F.g (t,p) = t-⟪n p,c t⟫)
    (hD : ∀ t p, F.D (t,p) = 1-⟪n p,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test}
    (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {z : ℕ → ℝ × E} {z₀ : ℝ × E} (hz : Tendsto z atTop (𝓝 z₀)) (hoff : z₀.2 ≠ c z₀.1)
    {k : ℕ → ℝ} (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => ∫ y, b y*(F.signal (modulate A (k i)) (args n (z i,y))).re) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hz.isCompact_insert_range.bddAbove_image
    ((continuous_abs.comp continuous_fst).add continuous_snd.norm).continuousOn
  have hr (i : ℕ) (y : Chart) : |(args n (z i,y)).1| ≤ R := by
    have h := hR (mem_image_of_mem _ (subset_insert _ _ (mem_range_self i)))
    calc
      _ ≤ |(z i).1| + |⟪n y,(z i).2⟫| := abs_sub _ _
      _ ≤ |(z i).1| + ‖(z i).2‖ := add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hnorm _)))
      _ ≤ _ := h
  let piece (j : ℤ) (i : ℕ) (y : Chart) := b y*(F.piece (modulate A (k i)) j (args n (z i,y))).re
  have hi (j : ℤ) (i : ℕ) : Integrable (piece j i) := by
    have h : Continuous (fun y => F.piece (modulate A (k i)) j (args n (z i,y))) :=
      ((F.smooth_piece (modulate_smooth ha (k i)) j).comp ((smooth_args hn).comp
        (contDiff_const.prodMk contDiff_id))).continuous
    exact (hb.continuous.mul (Complex.continuous_re.comp h)).integrable_of_hasCompactSupport hs.mul_right
  have he (i : ℕ) : (∫ y, b y*(F.signal (modulate A (k i)) (args n (z i,y))).re) =
      ∑ j ∈ F.window R, ∫ y, piece j i y := by
    rw [←integral_finsetSum _ (fun j _ => hi j i)]
    apply integral_congr_ae
    filter_upwards with y
    rw [F.signal_eq_window (F.modulate_active hA _) (hr i y),Complex.re_sum,Finset.mul_sum]
  simp_rw [he]
  have perterm (j : ℤ) : Tendsto (fun i => ∫ y, piece j i y) atTop (𝓝 0) := by
    let a (i : ℕ) (y : Chart) := F.piece A j (args n (z i,y))
    let g (i : ℕ) (y : Chart) := F.τ j (args n (z i,y))
    have R := piece_decay F hn hc hg hD ha hA hb hs hpatch hz hoff j Complex.reCLM hkp hk 0
    have I := piece_decay F hn hc hg hD ha hA hb hs hpatch hz hoff j Complex.imCLM hkp hk (Real.pi/2)
    have hh := R.add I
    rw [zero_add] at hh
    apply hh.congr
    intro i
    have hsm : ContDiff ℝ ∞ (fun y => args n (z i,y)) := (smooth_args hn).comp (contDiff_const.prodMk contDiff_id)
    have ca : Continuous (a i) := ((F.smooth_piece ha j).comp hsm).continuous
    have cg : Continuous (g i) := ((F.smooth_inv (F.center j)).comp hsm).continuous
    have integ (q : ℂ →L[ℝ] ℝ) (θ : ℝ) : Integrable (fun y => b y*q (a i y)*Real.cos (k i*g i y+θ)) :=
      ((hb.continuous.mul (q.continuous.comp ca)).mul
        (Real.continuous_cos.comp ((continuous_const.mul cg).add continuous_const))).integrable_of_hasCompactSupport
        hs.mul_right.mul_right
    rw [←integral_add (integ Complex.reCLM 0) (integ Complex.imCLM (Real.pi/2))]
    apply integral_congr_ae
    filter_upwards with y
    have hex : F.piece (modulate A (k i)) j (args n (z i,y)) =
        a i y*Complex.exp (((k i*g i y:ℝ):ℂ)*Complex.I) := by
      simp [a,g,PeriodicPhase.piece,modulate,mul_assoc]; ring_nf; simp
    change b y*(a i y).re*Real.cos (k i*g i y+0) +
      b y*(a i y).im*Real.cos (k i*g i y+Real.pi/2) = b y*_
    rw [hex,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_add_pi_div_two]
    simp; ring
  simpa using tendsto_finsetSum (F.window R) (fun j _ => perterm j)

set_option maxHeartbeats 800000 in
/-- Freezing the chart amplitude at a second observation with the same limit
costs o(1) in angular L1. In particular this is uniform with respect to
multiplication by any unit-modulus oscillatory factor. -/
theorem freeze_piece {n : Chart → E} (hn : ContDiff ℝ ∞ n) {A : ℝ × Chart → ℂ}
    (ha : ContDiff ℝ ∞ A) (j : ℤ) {b : Test} (hb : Continuous b) (hc : HasCompactSupport b)
    {z z' : ℕ → ℝ × E} {q : ℝ × E} (hz : Tendsto z atTop (𝓝 q)) (hz' : Tendsto z' atTop (𝓝 q)) :
    Tendsto (fun i => ∫ y, |b y| * ‖F.piece A j (args n (z i,y)) -
      F.piece A j (args n (z' i,y))‖) atTop (𝓝 0) := by
  let a := F.piece A j ∘ args n
  have hs : Continuous a := ((F.smooth_piece ha j).comp (smooth_args hn)).continuous
  let B (v : ((ℝ × E) × (ℝ × E)) × Chart) := ‖a (v.1.1,v.2)-a (v.1.2,v.2)‖
  have hB : Continuous B :=
    ((hs.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (hs.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm
  have h := compact_amplitude hb hc hB (hz.prodMk_nhds hz')
  simpa [mass,B,a,abs_mul] using h

set_option maxHeartbeats 800000 in
/-- On a nonzero frozen diagonal piece the phase at zero spatial displacement
equals physical time exactly. This supplies the base-time condition of the
near-focus chart estimate on the frozen amplitude. -/
theorem frozen_base {A : ℝ × Chart → ℂ} (hA : F.Active A) (j : ℤ) (t : ℝ) (p : Chart)
    (hne : (diagonalCut F.h (F.τ j (F.g (t,p),p)-t):ℂ)*F.piece A j (F.g (t,p),p) ≠ 0) :
    F.τ j (F.g (t,p),p) = t := by
  obtain ⟨hd,ha⟩ := mul_ne_zero_iff.mp hne
  rcases active_root_gap F (hA _ _ (mul_ne_zero_iff.mp ha).2) (F.piece_match hA ha).1 with h|h
  · exact h
  · exact (hd (by rw [diagonalCut_zero F.hpos h.le,Complex.ofReal_zero])).elim

end KGSignalLocalization
end



/-! Finite massive approximation of the same compactly supported angular chart
integral that occurs in the focusing and derivative theorems. -/
noncomputable section
namespace KGChartPacket
open KGSignal KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGOscillation
open KGAssembly KGNormalization OMA.S_mo_495160 Set MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
variable (F : PeriodicPhase Chart)

set_option maxHeartbeats 800000 in
private def weighted (b : Test) (A : ℝ × Chart → ℂ) (z : ℝ × Chart) := (b z.2:ℂ)*A z

set_option maxHeartbeats 800000 in
private lemma signal_weight (b : Test) (A : ℝ × Chart → ℂ) (k : ℝ) (s : ℝ) (y : Chart) :
    F.signal (modulate (weighted b A) k) (s,y) = (b y:ℂ)*F.signal (modulate A k) (s,y) := by
  unfold signal
  rw [←tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [piece,modulate,weighted]
  ring

set_option maxHeartbeats 800000 in
/-- Given a signed smooth chart density, one genuine finite positive angular
quadrature produces a global periodic analytic massive solution approximating
the actual chart wave and its scaled spatial differential on the whole
requested cylinder. The constants do not depend on its radius. -/
theorem chart_cylinder {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    {n : Chart → E3} (hn : Continuous n) (hu : ∀ y, b y ≠ 0 → ‖n y‖ = 1)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t p, A (t+F.T,p) = A (t,p))
    (hT : F.T = per) (m : ℝ) (hm : 0 ≤ m) :
    ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ j : ℕ, 1 ≤ j → m ≤ ((j:ℝ)^2)^3 → ∀ R : ℝ,
      ∃ Q : Packet m, amplitude Q ≤ B*(j:ℝ)^5 ∧ TimePeriodic Q.field ∧
        ContDiff ℝ ⊤ Q.field ∧ (∀ t x, kg m Q.field t x = 0) ∧
        ∀ (t : ℝ) (x : E3), ‖x‖ ≤ R →
        let k : ℝ := (j:ℝ)^8
        let W (z : ℝ × E3) := ∫ y, b y*(F.signal (modulate A k) (args n (z,y))).re
        ‖(W (t,x),k⁻¹ • spatial W t x) - (Q.field (t,x),k⁻¹ • spatial Q.field t x)‖ ≤ C*(1+‖x‖)/j := by
  let S := tsupport b
  have hS : IsCompact S := hs
  have hsm : MeasurableSet S := hS.measurableSet
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let μ : Measure S := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := ⟨by
    change Measure.comap Subtype.val volume (univ : Set S) < ⊤
    rw [comap_subtype_coe_apply hsm,Set.image_univ,Subtype.range_coe]
    exact hS.measure_lt_top⟩
  have hunit : S ⊆ {y | ‖n y‖ = 1} := closure_minimal hu (isClosed_eq hn.norm continuous_const)
  have hw : ContDiff ℝ ∞ (weighted b A) := (Complex.ofRealCLM.contDiff.comp (hb.comp contDiff_snd)).mul ha
  have hac : F.Active (weighted b A) := fun t p h => hA t p (mul_ne_zero_iff.mp h).2
  have hper (t : ℝ) (y : Chart) : weighted b A (t+F.T,y) = weighted b A (t,y) := by simp [weighted,hp]
  have hwave (k : ℝ) : angularWave μ (F.signal (modulate (weighted b A) k)) Subtype.val (fun y : S => n y) =
      fun z : ℝ × E3 => ∫ y, b y*(F.signal (modulate A k) (args n (z,y))).re := by
    funext z
    unfold angularWave
    simp_rw [signal_weight,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (∫ y : S, b y.val*(F.signal (modulate A k) (args n (z,y.val))).re ∂Measure.comap Subtype.val volume) = _
    refine (integral_subtype_comap (μ := volume) hsm (fun y => b y*(F.signal (modulate A k) (args n (z,y))).re)).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨B,hB,C,hC,h⟩ := cylinder_sequence F μ hS hw hac hper hT m hm Subtype.val continuous_subtype_val
    (fun i => i.property) (fun i : S => n i) (hn.comp continuous_subtype_val) (fun i => hunit i.property)
  refine ⟨B,hB,C,hC,fun j hj hmj R => ?_⟩
  obtain ⟨Q,haQ,htQ,hsQ,hQ,he⟩ := h j hj hmj R
  refine ⟨Q,haQ,htQ,hsQ,hQ,fun t x hx => ?_⟩
  have hh := he t x hx
  dsimp only at hh ⊢
  rw [hwave] at hh
  simpa [←pow_mul] using hh

end KGChartPacket
end



/-! One fixed laboratory stereographic chart contains all the moving
southern caps. Its coordinate pullback has a fixed compact buffer. -/
noncomputable section
namespace KGMovingChart
open KGAperture KGCommonSpeed KGSignal KGOscillation OMA.S_mo_495160 Set Metric Filter Function
open scoped ContDiff Topology RealInnerProductSpace

set_option maxHeartbeats 800000 in
def stereo (p : ℂ) := xyz (((2:ℝ)/(1+‖p‖^2)) • p) ((‖p‖^2-1)/(1+‖p‖^2))
set_option maxHeartbeats 800000 in
def coord (n : E3) := (1-n 2)⁻¹ • xy n
set_option maxHeartbeats 800000 in
def lab (y : Chart) := stereo (Complex.equivRealProdCLM.symm y)
set_option maxHeartbeats 800000 in
def inverse (n : E3) := Complex.equivRealProdCLM (coord n)

set_option maxHeartbeats 800000 in
lemma stereo_smooth : ContDiff ℝ ∞ stereo :=
  xyz_smooth.comp ((((contDiff_const.div (contDiff_const.add (contDiff_id.norm_sq ℝ))
    (fun p => (show 0 < 1+‖p‖^2 by positivity).ne')).smul contDiff_id)).prodMk
      (((contDiff_id.norm_sq ℝ).sub contDiff_const).div (contDiff_const.add (contDiff_id.norm_sq ℝ))
        (fun p => (show 0 < 1+‖p‖^2 by positivity).ne')))

set_option maxHeartbeats 800000 in
lemma lab_smooth : ContDiff ℝ ∞ lab := stereo_smooth.comp Complex.equivRealProdCLM.symm.contDiff
set_option maxHeartbeats 800000 in
lemma stereo_unit (p : ℂ) : ‖stereo p‖ = 1 := by
  have h := xyz_norm (((2:ℝ)/(1+‖p‖^2)) • p) ((‖p‖^2-1)/(1+‖p‖^2))
  have hp : 0 < 1+‖p‖^2 := by positivity
  change ‖stereo p‖^2 = _ at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hp)] at h
  have he : ‖stereo p‖^2 = 1 := by rw [h]; field_simp; ring
  nlinarith [norm_nonneg (stereo p)]

set_option maxHeartbeats 800000 in
lemma stereo_coord (p : ℂ) : coord (stereo p) = p := by
  have h : 0 < 1+‖p‖^2 := by positivity
  simp only [coord,stereo,xyz2,xy_xyz,smul_smul]
  have he : (1-(‖p‖^2-1)/(1+‖p‖^2))⁻¹*(2/(1+‖p‖^2)) = 1 := by field_simp; ring
  rw [he,one_smul]

set_option maxHeartbeats 800000 in
lemma coord_stereo {n : E3} (hn : ‖n‖ = 1) (hz : n 2 < 1) : stereo (coord n) = n := by
  have hs := xyz_norm (xy n) (n 2)
  rw [xyz_xy,hn] at hs
  have hd : 0 < 1-n 2 := sub_pos.mpr hz
  have hq : ‖coord n‖^2 = (1+n 2)/(1-n 2) := by
    rw [coord,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
    field_simp
    nlinarith [hs]
  have ha : 2/(1+‖coord n‖^2)*(1-n 2)⁻¹ = 1 := by rw [hq]; field_simp; ring
  have hb : (‖coord n‖^2-1)/(1+‖coord n‖^2) = n 2 := by rw [hq]; field_simp; ring
  unfold stereo
  rw [hb]
  have he : (2/(1+‖coord n‖^2):ℝ) • coord n = xy n := by
    change (2/(1+‖coord n‖^2):ℝ) • ((1-n 2)⁻¹ • xy n) = _
    rw [smul_smul,ha,one_smul]
  rw [he,xyz_xy]

set_option maxHeartbeats 800000 in
lemma cap_vertical (R : E3 ≃ₗᵢ[ℝ] E3) (hz : |R (axis 2) 2| < 1/2)
    {q : ℂ} (hq : ‖q‖ ≤ 1/4) : |R (south q) 2| ≤ 3/4 := by
  have hor : ‖xyz q 0‖ = ‖q‖ := by nlinarith [xyz_norm q 0,norm_nonneg (xyz q 0),norm_nonneg q]
  have hb : |R (xyz q 0) 2| ≤ ‖q‖ := by simpa [Real.norm_eq_abs,hor] using PiLp.norm_apply_le (R (xyz q 0)) 2
  have he : xyz q (-1) = xyz q 0-axis 2 := by simp [xyz,sub_eq_add_neg]
  have hL : 1 ≤ length q := by nlinarith [length_sq q,length_pos q,sq_nonneg ‖q‖]
  have h := abs_sub (R (xyz q 0) 2) (R (axis 2) 2)
  change |R ((length q)⁻¹ • xyz q (-1)) 2| ≤ _
  rw [he,map_smul,map_sub]
  change |(length q)⁻¹*((R (xyz q 0)) 2-(R (axis 2)) 2)| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr (length_pos q)),inv_mul_eq_div,div_le_iff₀ (length_pos q)]
  linarith

set_option maxHeartbeats 800000 in
/-- Uniform coordinate and retarded-denominator buffer, with the true
framed physical phase at every time. -/
theorem moving_cap (R : E3 ≃ₗᵢ[ℝ] E3) (hz : |R (axis 2) 2| < 1/2)
    {V : ℝ} (hv : 0 < V) {q : ℂ} (hq : ‖q‖ ≤ 1/4) (z : E3) :
    let n := R (south q)
    lab (inverse n) = n ∧ ‖coord n‖ ≤ 4 ∧ 1 ≤ 1-⟪n,V • R (axis 2)⟫ ∧
      -⟪n,R z⟫/(1-⟪n,V • R (axis 2)⟫) = phase V z q := by
  let n := R (south q)
  have hn : ‖n‖ = 1 := by simp [n,south_unit]
  have hb := (abs_le.mp (cap_vertical R hz hq)).2
  change n 2 ≤ 3/4 at hb
  have hxy : ‖xy n‖ ≤ 1 := by
    have h := xyz_norm (xy n) (n 2)
    rw [xyz_xy,hn] at h
    nlinarith [sq_nonneg (n 2),norm_nonneg (xy n)]
  have den : ⟪n,V • R (axis 2)⟫ = -V/length q := by
    rw [←map_smul]
    simp [n,R.inner_map_map,south,real_inner_smul_left,real_inner_smul_right,axis,EuclideanSpace.inner_single_right]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · change stereo (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (coord n))) = n
    rw [ContinuousLinearEquiv.symm_apply_apply,coord_stereo hn (by linarith)]
  · change ‖coord n‖ ≤ _
    rw [coord,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith : 0 < 1-n 2)),inv_mul_eq_div,
      div_le_iff₀ (by linarith : 0 < 1-n 2)]
    linarith
  · change 1 ≤ 1-⟪n,V • R (axis 2)⟫
    rw [den,neg_div,sub_neg_eq_add]; linarith [div_pos hv (length_pos q)]
  · rw [←map_smul,R.inner_map_map,R.inner_map_map,retarded_phase hv]

set_option maxHeartbeats 800000 in
/-- A differentiable left inverse of the chart supplies an immersion.
The normal space is one-dimensional and contains the unit radius. -/
theorem sphere_patch_of_inverse (n : Chart → E3) (g : E3 → Chart) (hn : Differentiable ℝ n)
    (hg : ∀ y, DifferentiableAt ℝ g (n y)) (hinv : LeftInverse g n) (hu : ∀ y, ‖n y‖ = 1)
    (U : Set Chart) : SpherePatch n U := by
  refine ⟨fun y _ => hn y,fun y _ => hu y,hinv.injective.injOn,?_⟩
  intro y _ z h₁ h₂
  let L := fderiv ℝ n y
  let K := L.toLinearMap.range
  let S := Submodule.span ℝ {n y}
  have chain := (hg y).hasFDerivAt.comp y (hn y).hasFDerivAt
  have funeq : g ∘ n = id := funext hinv
  rw [funeq] at chain
  have hmap := chain.unique (hasFDerivAt_id y)
  have inj : Injective L.toLinearMap := by
    intro v w hv
    have he := congrArg (fderiv ℝ g (n y)) hv
    simpa [←ContinuousLinearMap.comp_apply,hmap,L] using he
  have hdim : Module.finrank ℝ K = 2 := by
    rw [show Module.finrank ℝ K = _ from LinearMap.finrank_range_of_inj inj]
    simp [Chart,Module.finrank_prod]
  have horth := K.finrank_add_finrank_orthogonal
  have hsum : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hnn : n y ≠ 0 := fun he => by simpa [he] using hu y
  have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hnn
  have dn := (hn y).hasFDerivAt.norm_sq
  have fone : (fun s => ‖n s‖^2) = fun _ => (1:ℝ) := by funext s; rw [hu]; norm_num
  rw [fone] at dn
  have dz := dn.unique (hasFDerivAt_const (1:ℝ) y)
  have hnK : n y ∈ Kᗮ := by
    rintro _ ⟨v,rfl⟩
    have h := DFunLike.congr_fun dz v
    simpa [K,L,real_inner_comm (n y)] using h
  have hsK : S ≤ Kᗮ := (Submodule.span_le.mpr (singleton_subset_iff.mpr hnK))
  have heq : S = Kᗮ := Submodule.eq_of_le_of_finrank_eq hsK (by omega)
  have hzK : z ∈ Kᗮ := by
    rintro _ ⟨v,rfl⟩
    have hv : v = v.1 • (1,0)+v.2 • (0,1) := by ext <;> simp
    change ⟪L v,z⟫ = 0
    rw [show L v = v.1 • L (1,0)+v.2 • L (0,1) from by calc
      _ = L (v.1 • (1,0)+v.2 • (0,1)) := congrArg L hv
      _ = _ := by rw [map_add,map_smul,map_smul]]
    simp [inner_add_left,real_inner_smul_left,L,h₁,h₂]
  rw [←heq] at hzK
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hzK
  rw [←hs,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  simp

set_option maxHeartbeats 800000 in
/-- The single laboratory chart verifies the full geometric hypothesis
of the checked angular localization lemmas on every support. -/
theorem lab_patch (U : Set Chart) : SpherePatch lab U := by
  apply sphere_patch_of_inverse lab inverse (lab_smooth.differentiable (by simp)) _ _ (fun y => stereo_unit _) U
  · intro y
    let p := Complex.equivRealProdCLM.symm y
    have hd : 0 < 1+‖p‖^2 := by positivity
    have hz : lab y 2 < 1 := by
      change stereo p 2 < 1
      rw [stereo,xyz2]
      rw [div_lt_one hd]; linarith
    apply Complex.equivRealProdCLM.differentiableAt.comp
    exact (((differentiableAt_const (c := (1:ℝ))).sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiableAt).inv (sub_ne_zero.mpr hz.ne')).smul
      (xy_smooth.differentiable (by simp) _)
  · intro y
    simp [inverse,lab,stereo_coord]

set_option maxHeartbeats 800000 in
/-- A positive smooth extension of the inverse body vertical coordinate.
On the part selected by the gate it equals the true denominator. -/
def buffer (s : ℝ) := 1/4+Real.smoothTransition (4*s-1)*(s-1/4)
set_option maxHeartbeats 800000 in
lemma buffer_pos (s : ℝ) : 0 < buffer s := by
  by_cases h : s ≤ 1/4
  · simp [buffer,Real.smoothTransition.zero_of_nonpos (by linarith : 4*s-1 ≤ 0)]
  · dsimp [buffer]; linarith [mul_nonneg (Real.smoothTransition.nonneg (4*s-1)) (by linarith : 0 ≤ s-1/4)]
set_option maxHeartbeats 800000 in
lemma buffer_eq {s : ℝ} (hs : 1/2 ≤ s) : buffer s = s := by
  simp [buffer,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*s-1)]
set_option maxHeartbeats 800000 in
lemma buffer_smooth : ContDiff ℝ ∞ buffer :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

set_option maxHeartbeats 800000 in
/-- The laboratory amplitude in body direction u, including the planar
stereographic density and the reciprocal central-projection area density. -/
def density (u : E3) (p : ℂ) : ℂ :=
  let s := -(u 2)
  let d := buffer s
  let q := d⁻¹ • xy u
  ((Real.smoothTransition (4*s-2)*4/((1+‖p‖^2)^2*d^3) : ℝ):ℂ)*aperture q

set_option maxHeartbeats 800000 in
lemma density_smooth : ContDiff ℝ ∞ (fun z : E3 × ℂ => density z.1 z.2) := by
  let s (z : E3 × ℂ) := -(z.1 2)
  have hs : ContDiff ℝ ∞ s := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp contDiff_fst).neg
  have hd := buffer_smooth.comp hs
  have hq := (hd.inv (fun z => (buffer_pos (s z)).ne')).smul (xy_smooth.comp contDiff_fst)
  have hp := (contDiff_const (c := (1:ℝ))).add (contDiff_snd.norm_sq ℝ : ContDiff ℝ ∞ (fun z : E3 × ℂ => ‖z.2‖^2))
  exact (Complex.ofRealCLM.contDiff.comp (((Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)).mul contDiff_const).div
    ((hp.pow 2).mul (hd.pow 3)) (fun z => mul_ne_zero (pow_ne_zero _ (show 0 < 1+‖z.2‖^2 by positivity).ne') (pow_ne_zero _ (buffer_pos _).ne')))).mul
    (aperture_smooth.comp hq)

set_option maxHeartbeats 800000 in
def chartBump (p : Chart) := Real.smoothTransition (17-‖Complex.equivRealProdCLM.symm p‖^2)
set_option maxHeartbeats 800000 in
lemma chartBump_smooth : ContDiff ℝ ∞ chartBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (Complex.equivRealProdCLM.symm.contDiff.norm_sq ℝ))

set_option maxHeartbeats 800000 in
lemma chartBump_compact : HasCompactSupport chartBump := by
  apply HasCompactSupport.intro ((isCompact_closedBall (0:ℂ) 5).image Complex.equivRealProdCLM.continuous)
  intro y hy
  have h : 5 < ‖Complex.equivRealProdCLM.symm y‖ := by
    by_contra! h
    exact hy ⟨_,by simpa using h,Complex.equivRealProdCLM.apply_symm_apply y⟩
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg (‖Complex.equivRealProdCLM.symm y‖-5)])

set_option maxHeartbeats 800000 in
/-- The actual laboratory input for the massive packet, including
the local value of the stationary positive background. -/
def input (m ell : ℝ) (c : ℝ → E3) (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (p : ℝ × Chart) :=
  ((KGModes.background m (p.1,c p.1)/ell : ℝ):ℂ)*
    density (R p.1 (lab p.2)) (Complex.equivRealProdCLM.symm p.2)

open KGAssembly KGSignalLocalization KGSignalPackets KGChartPacket KGSignal.PeriodicPhase MeasureTheory

end KGMovingChart
end



/-! Change of variables between the rotating body aperture and one
fixed laboratory chart, using the actual planar Jacobian. -/
noncomputable section
namespace KGChartChange
open KGMovingChart KGAperture KGCommonSpeed KGSignal KGAssembly OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 1000000 in
private abbrev Rot := E3 ≃ₗᵢ[ℝ] E3
set_option maxHeartbeats 1000000 in
def depth (R : Rot) (p : ℂ) := -(R.symm (stereo p) 2)
set_option maxHeartbeats 1000000 in
def body (R : Rot) (p : ℂ) := (buffer (depth R p))⁻¹ • xy (R.symm (stereo p))
set_option maxHeartbeats 1000000 in
def front (R : Rot) (q : ℂ) := coord (R (south q))
set_option maxHeartbeats 1000000 in
def disk := {q : ℂ | ‖q‖ < 1/4}
set_option maxHeartbeats 1000000 in
def region (R : Rot) := {p : ℂ | 1/2 < depth R p ∧ body R p ∈ disk}
set_option maxHeartbeats 1000000 in
def gate (s : ℝ) := Real.smoothTransition (8*s-5)
set_option maxHeartbeats 1000000 in
def jac (R : Rot) (p : ℂ) := |(fderiv ℝ (body R) p).det|
set_option maxHeartbeats 1000000 in
def weight (R : Rot) (p : ℂ) := ((gate (depth R p)*jac R p : ℝ):ℂ)*aperture (body R p)

set_option maxHeartbeats 1000000 in
lemma depth_smooth (R : Rot) : ContDiff ℝ ∞ (depth R) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp R.symm.toContinuousLinearEquiv.contDiff).comp stereo_smooth).neg
set_option maxHeartbeats 1000000 in
lemma body_smooth (R : Rot) : ContDiff ℝ ∞ (body R) :=
  ((buffer_smooth.comp (depth_smooth R)).inv (fun _ => (buffer_pos _).ne')).smul
    (xy_smooth.comp (R.symm.toContinuousLinearEquiv.contDiff.comp stereo_smooth))
set_option maxHeartbeats 1000000 in
lemma region_open (R : Rot) : IsOpen (region R) :=
  (isOpen_lt continuous_const (depth_smooth R).continuous).inter
    (isOpen_lt (body_smooth R).continuous.norm continuous_const)

set_option maxHeartbeats 1000000 in
private lemma cap_depth {q : ℂ} (hq : ‖q‖ ≤ 1/4) : 3/4 ≤ -(south q 2) := by
  have hL : length q ≤ 4/3 := by nlinarith [length_sq q,length_pos q,norm_nonneg q,mul_self_le_mul_self (norm_nonneg q) hq]
  simp only [south,PiLp.smul_apply,smul_eq_mul,xyz2,mul_neg_one,neg_neg]
  rw [inv_eq_one_div,le_div_iff₀ (length_pos q)]; linarith

set_option maxHeartbeats 1000000 in
private lemma recover {u : E3} (hu : ‖u‖=1) (hz : 0 < -(u 2)) :
    south ((-(u 2))⁻¹ • xy u) = u := by
  let s := -(u 2)
  have hs : 0 < s := hz
  let q := s⁻¹ • xy u
  have he := xyz_norm (xy u) (u 2)
  rw [xyz_xy,hu] at he
  have hq : ‖q‖ = s⁻¹*‖xy u‖ := by
    change ‖(s⁻¹:ℝ) • xy u‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  have hh : (length q*s)^2 = 1 := by
    rw [mul_pow,length_sq,hq]
    field_simp [hs.ne']
    dsimp [s]
    nlinarith
  have hl : length q*s=1 := by nlinarith [mul_pos (length_pos q) hs]
  have hL : (length q)⁻¹ = s := by rw [inv_eq_one_div,div_eq_iff (length_pos q).ne']; linarith only [hl]
  change (length q)⁻¹ • xyz q (-1) = u
  rw [hL]
  ext i
  fin_cases i <;> simp [q,s,xy,PiLp.smul_apply,show u 2 ≠ 0 by linarith]

set_option maxHeartbeats 1000000 in
lemma recover_body (R : Rot) {p : ℂ} (hp : 1/2 ≤ depth R p) : R (south (body R p)) = stereo p := by
  rw [body,buffer_eq hp,depth,recover (show ‖R.symm (stereo p)‖ = 1 by simp [stereo_unit])
    (show 0 < -(R.symm (stereo p) 2) from lt_of_lt_of_le (by norm_num) hp),R.apply_symm_apply]

set_option maxHeartbeats 1000000 in
lemma body_front (R : Rot) (hz : |R (axis 2) 2| < 1/2) {q : ℂ} (hq : q ∈ disk) :
    front R q ∈ region R ∧ body R (front R q) = q := by
  have hb := cap_vertical R hz (le_of_lt hq)
  have hu : ‖R (south q)‖ = 1 := by simp [south_unit]
  have h := coord_stereo hu (show R (south q) 2 < 1 by linarith [(abs_le.mp hb).2])
  have he : R.symm (stereo (front R q)) = south q := by rw [front,h,R.symm_apply_apply]
  have hh : depth R (front R q) = -(south q 2) := by unfold depth; rw [he]
  have hd := cap_depth (le_of_lt hq)
  have hxy : xy (south q) = (length q)⁻¹ • q := by apply Complex.ext <;> simp [xy,south]
  have hq' : body R (front R q)=q := by
    rw [body,buffer_eq (by linarith : 1/2 ≤ depth R (front R q)),hh,he,hxy]
    simp [south,(length_pos q).ne']
  exact ⟨⟨by linarith,by rwa [hq']⟩,hq'⟩

set_option maxHeartbeats 1000000 in
lemma front_body (R : Rot) {p : ℂ} (hp : 1/2 ≤ depth R p) : front R (body R p) = p := by
  rw [front,recover_body R hp,stereo_coord]

set_option maxHeartbeats 1000000 in
lemma gate_eq (R : Rot) {p : ℂ} (hp : p ∈ region R) : gate (depth R p) = 1 := by
  have h := recover_body R hp.1.le
  have he : R.symm (stereo p) = south (body R p) := by rw [←h,R.symm_apply_apply]
  have hd := cap_depth (le_of_lt hp.2)
  apply Real.smoothTransition.one_of_one_le
  unfold depth; rw [he]; linarith

set_option maxHeartbeats 1000000 in
lemma weight_off (R : Rot) {p : ℂ} (hp : p ∉ region R) : weight R p = 0 := by
  by_cases h : 1/2 < depth R p
  · have hh : 1/4 ≤ ‖body R p‖ := le_of_not_gt (fun hq => hp ⟨h,hq⟩)
    simp [weight,aperture,bump_zero hh]
  · have hh : gate (depth R p) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [le_of_not_gt h])
    simp [weight,hh]

set_option maxHeartbeats 1000000 in
/-- Exact pullback of every common body integrand. The cutoff in lab
coordinates equals one on the full moving support. -/
theorem integral_pullback (R : Rot) (hz : |R (axis 2) 2| < 1/2) (F : ℂ → ℂ) :
    (∫ p : ℂ, weight R p*F (body R p)) = ∫ q : ℂ, aperture q*F q := by
  let U := region R
  have hinj : InjOn (body R) U := by
    intro p hp p' hp' he
    simpa only [front_body R hp.1.le,front_body R hp'.1.le] using congrArg (front R) he
  have him : body R '' U = disk := by
    apply Subset.antisymm
    · rintro q ⟨p,hp,rfl⟩; exact hp.2
    · intro q hq
      exact ⟨_,(body_front R hz hq).1,(body_front R hz hq).2⟩
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (region_open R).measurableSet
    (fun p _ => ((body_smooth R).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun q : ℂ => aperture q*F q)
  rw [him] at h
  calc
    _ = ∫ p in U, weight R p*F (body R p) := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by simp [weight_off R hp])).symm
    _ = ∫ p in U, |(fderiv ℝ (body R) p).det| • (aperture (body R p)*F (body R p)) := by
      apply setIntegral_congr_fun (region_open R).measurableSet
      intro p hp
      simp [weight,gate_eq R hp,jac,Complex.real_smul,mul_assoc]
    _ = ∫ q in disk, aperture q*F q := h.symm
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
      have hh : 1/4 ≤ ‖q‖ := le_of_not_gt hq
      simp [aperture,bump_zero hh])

set_option maxHeartbeats 1000000 in
private lemma det_ne {R : Rot} {p : ℂ} (hp : 1/2 < depth R p) :
    (fderiv ℝ (body R) p).det ≠ 0 := by
  let q := body R p
  have hrec : R (south q) = stereo p := recover_body R hp.le
  have hz : R (south q) 2 < 1 := by
    rw [hrec,stereo,xyz2,div_lt_one (by positivity)]; linarith
  have hcoord : DifferentiableAt ℝ coord (R (south q)) :=
    (((differentiableAt_const (c := (1:ℝ))).sub (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).differentiableAt).inv
      (sub_ne_zero.mpr hz.ne')).smul (xy_smooth.differentiable (by simp) _)
  have hfr : DifferentiableAt ℝ (front R) q := hcoord.comp q
    (R.toContinuousLinearEquiv.differentiableAt.comp q ((south_smooth.differentiable (by simp)) q))
  have hbody := ((body_smooth R).differentiable (by simp) p).hasFDerivAt
  have heq : front R ∘ body R =ᶠ[𝓝 p] id :=
    ((depth_smooth R).continuous.continuousAt.eventually_const_lt hp).mono (fun x hx => front_body R hx.le)
  have h := ((hfr.hasFDerivAt.comp p hbody).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id p)
  change LinearMap.det (fderiv ℝ (body R) p).toLinearMap ≠ 0
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  intro v w hv
  have hh := congrArg (fderiv ℝ (front R) q) hv
  simpa [←ContinuousLinearMap.comp_apply,h] using hh

set_option maxHeartbeats 1000000 in
private lemma det2 (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re*(L Complex.I).im-(L Complex.I).re*(L 1).im := by
  change LinearMap.det L.toLinearMap = _
  rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr]

set_option maxHeartbeats 1000000 in
lemma weight_smooth {R : ℝ → Rot} (hr : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => weight (R p.1) p.2) := by
  let u (p : ℝ × ℂ) := (R p.1).symm (stereo p.2)
  let s (p : ℝ × ℂ) := depth (R p.1) p.2
  let B (p : ℝ × ℂ) := body (R p.1) p.2
  have hu : ContDiff ℝ ∞ u := hr.comp (contDiff_fst.prodMk (stereo_smooth.comp contDiff_snd))
  have hs : ContDiff ℝ ∞ s := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp hu).neg
  have hB : ContDiff ℝ ∞ B := ((buffer_smooth.comp hs).inv (fun _ => (buffer_pos _).ne')).smul (xy_smooth.comp hu)
  let J (p : ℝ × ℂ) := (fderiv ℝ B p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hj : ContDiff ℝ ∞ J := (hB.fderiv_right (by simp)).clm_comp contDiff_const
  have hj' (p : ℝ × ℂ) : fderiv ℝ (body (R p.1)) p.2 = J p := by
    have hpair : HasFDerivAt (fun y : ℂ => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact ((hB.differentiable (by simp) (p.1,p.2)).hasFDerivAt.comp p.2 hpair).fderiv
  have hdet : ContDiff ℝ ∞ (fun p => (J p).det) := by
    simp_rw [det2]
    have h₁ := hj.clm_apply (contDiff_const (c := (1:ℂ)))
    have hi := hj.clm_apply (contDiff_const (c := Complex.I))
    exact ((Complex.reCLM.contDiff.comp h₁).mul (Complex.imCLM.contDiff.comp hi)).sub
      ((Complex.reCLM.contDiff.comp hi).mul (Complex.imCLM.contDiff.comp h₁))
  have hg : ContDiff ℝ ∞ (fun p => gate (s p)) := Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : 1/2 < s p
  · have hne := det_ne hp
    rw [hj'] at hne
    have hab := hdet.contDiffAt.abs hne
    have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hg.contDiffAt.mul hab)).mul ((aperture_smooth.comp hB).contDiffAt)
    simp only [weight,jac,hj']
    exact h
  · have he : (fun x : ℝ × ℂ => weight (R x.1) x.2) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hs.continuous.continuousAt.eventually_lt_const (show s p < 5/8 by linarith [le_of_not_gt hp])] with x hx
      have hz : gate (s x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [weight,show gate (depth (R x.1) x.2) = 0 from hz]
    exact contDiffAt_const.congr_of_eventuallyEq he

set_option maxHeartbeats 1000000 in
/-- The compact lab cutoff used in quadrature is one on the
physical support. The complete core integral is the common body
profile evaluated in the inverse frame. -/
theorem physical_core (R : Rot) (hz : |R (axis 2) 2| < 1/2) {V : ℝ} (hv : 0 < V) (z : E3) :
    (∫ y : KGOscillation.Chart, (chartBump y:ℂ)*weight R (Complex.equivRealProdCLM.symm y)*
      cis (-⟪lab y,z⟫/(1-⟪lab y,V • R (axis 2)⟫))) = profile V (R.symm z) := by
  let G (y : KGOscillation.Chart) := (chartBump y:ℂ)*weight R (Complex.equivRealProdCLM.symm y)*
      cis (-⟪lab y,z⟫/(1-⟪lab y,V • R (axis 2)⟫))
  have hc := Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding G
  change (∫ y, G y) = _
  rw [←hc]
  unfold profile
  rw [←integral_pullback R hz (fun q => cis (phase V (R.symm z) q))]
  apply integral_congr_ae
  filter_upwards with p
  change ((chartBump (Complex.equivRealProdCLM p)):ℂ)*weight R p*
    cis (-⟪stereo p,z⟫/(1-⟪stereo p,V • R (axis 2)⟫)) = _
  by_cases h : p ∈ region R
  · have he := recover_body R h.1.le
    have mm := moving_cap R hz hv (le_of_lt h.2) (R.symm z)
    dsimp only at mm
    rw [he,R.apply_symm_apply] at mm
    have hb : chartBump (Complex.equivRealProdCLM p)=1 := by
      unfold chartBump
      rw [ContinuousLinearEquiv.symm_apply_apply]
      have hnorm := mm.2.1
      rw [stereo_coord] at hnorm
      exact Real.smoothTransition.one_of_one_le (by nlinarith [mul_self_le_mul_self (norm_nonneg p) hnorm])
    rw [hb,Complex.ofReal_one,one_mul,mm.2.2.2]
  · simp [weight_off R h]

open KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGChartPacket KGOscillation

set_option maxHeartbeats 1000000 in
/-- The same Jacobian weight as in the exact body integral, with the
background evaluated at the current track center. -/
def packetInput (m ell : ℝ) (c : ℝ → E3) (R : ℝ → Rot) (p : ℝ × Chart) :=
  ((KGModes.background m (p.1,c p.1)/ell : ℝ):ℂ)*weight (R p.1) (Complex.equivRealProdCLM.symm p.2)

set_option maxHeartbeats 1000000 in
lemma packetInput_smooth (m ell : ℝ) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) {R : ℝ → Rot}
    (hr : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2)) : ContDiff ℝ ∞ (packetInput m ell c R) := by
  have hbg : ContDiff ℝ ∞ (KGModes.background m) := by
    unfold KGModes.background
    apply ContDiff.sum
    intro i _
    have he : ContDiff ℝ ∞ (fun x : E3 => x i) := (PiLp.proj _ _ i : E3 →L[ℝ] ℝ).contDiff
    exact ((contDiff_const (c := m)).mul (he.comp contDiff_snd)).cosh
  have hB : ContDiff ℝ ∞ (fun p : ℝ × Chart => ((KGModes.background m (p.1,c p.1)/ell:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hbg.comp (contDiff_fst.prodMk (hc.comp contDiff_fst))).div_const ell)
  have hp : ContDiff ℝ ∞ (fun p : ℝ × Chart => (p.1,Complex.equivRealProdCLM.symm p.2)) :=
    contDiff_fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ (fun p : ℝ × Chart => weight (R p.1) (Complex.equivRealProdCLM.symm p.2)) :=
    (weight_smooth hr).comp (f := fun p : ℝ × Chart => (p.1,Complex.equivRealProdCLM.symm p.2)) hp
  unfold packetInput
  exact hB.mul hA

set_option maxHeartbeats 1000000 in
theorem jacobian_packet {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (hp : Periodic c period)
    {R : ℝ → Rot} (hr : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2))
    (hrp : Periodic R period) {V : ℝ} (hv : 0 < V) (hs : ∀ t, deriv c t = V • R t (axis 2))
    (m ell : ℝ) (hm : 0 ≤ m) : ∃ F : PeriodicPhase Chart, F.T = period ∧
      (∀ t y, F.g (t,y) = t-⟪lab y,c t⟫) ∧ (∀ t y, F.D (t,y) = 1-⟪lab y,deriv c t⟫) ∧
      F.Active (packetInput m ell c R) ∧ ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ j : ℕ, 1 ≤ j → m ≤ ((j:ℝ)^2)^3 → ∀ rad : ℝ, ∃ Q : Packet m,
        amplitude Q ≤ B*(j:ℝ)^5 ∧ TimePeriodic Q.field ∧ ContDiff ℝ ⊤ Q.field ∧
        (∀ t x, kg m Q.field t x = 0) ∧ ∀ t x, ‖x‖ ≤ rad →
        let k : ℝ := (j:ℝ)^8
        let W (p : ℝ × E3) := ∫ y, chartBump y*(F.signal (modulate (packetInput m ell c R) k) (args lab (p,y))).re
        ‖(W (t,x),k⁻¹ • spatial W t x)-(Q.field (t,x),k⁻¹ • spatial Q.field t x)‖ ≤ C*(1+‖x‖)/j := by
  have hu (y) : ‖lab y‖ = 1 := stereo_unit _
  obtain ⟨F,hT,hd,hg,hD⟩ := track_phase c lab hc lab_smooth (fun y => (hu y).le)
    (show 0 < period by dsimp [period,KGFourierBand.period]; positivity) (by norm_num : 0 < (1:ℝ)/8) hp
  have ha : F.Active (packetInput m ell c R) := by
    intro t y hy
    let p := Complex.equivRealProdCLM.symm y
    have hw : weight (R t) p ≠ 0 := (mul_ne_zero_iff.mp hy).2
    have hmem : p ∈ region (R t) := by by_contra hh; exact hw (weight_off _ hh)
    have hbody := recover_body (R t) hmem.1.le
    have hsouth : ⟪south (body (R t) p),V • axis 2⟫ ≤ 0 := by
      simp [axis,south,real_inner_smul_right,EuclideanSpace.inner_single_right]
      exact mul_nonneg hv.le (inv_nonneg.mpr (length_pos _).le)
    have hret : ⟪lab y,V • R t (axis 2)⟫ ≤ 0 := by
      change ⟪stereo p,V • R t (axis 2)⟫ ≤ 0
      rw [←hbody,←map_smul,LinearIsometryEquiv.inner_map_map]
      exact hsouth
    rw [hd,hD,hs]; linarith
  refine ⟨F,hT,hg,hD,ha,?_⟩
  apply chart_cylinder F chartBump_smooth chartBump_compact lab_smooth.continuous
    (fun y _ => hu y) (packetInput_smooth m ell hc hr) ha _ hT m hm
  intro t y
  simp [packetInput,hT,hp t,hrp t,KGModes.background]

end KGChartChange
end



/-! Differentiation of the reference angular wave and regularity of its
carrier-rotated profiles. -/
noncomputable section
namespace KGProfile
open KGAperture KGCommonSpeed KGSignal OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology ComplexConjugate RealInnerProductSpace

set_option maxHeartbeats 800000 in
private def pd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E3 × ℂ → F) (z : E3 × ℂ) :=
  (fderiv ℝ A z).comp (ContinuousLinearMap.inl ℝ E3 ℂ)

set_option maxHeartbeats 800000 in
private lemma pd_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E3 × ℂ → F}
    (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (pd A) :=
  (ha.fderiv_right (by simp)).clm_comp contDiff_const

set_option maxHeartbeats 800000 in
private def avg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E3 × ℂ → F) (z : E3) :=
  ∫ q : ℂ, bump q • A (z,q)

set_option maxHeartbeats 800000 in
private lemma avg_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E3 × ℂ → F} (ha : ContDiff ℝ ∞ A) (x : E3) :
    HasFDerivAt (avg A) (avg (pd A) x) x := by
  let B := closedBall x 1
  let S := tsupport bump
  have hc (z : E3) : Continuous (fun q : ℂ => bump q • A (z,q)) :=
    bump_smooth.continuous.smul (ha.continuous.comp (continuous_const.prodMk continuous_id))
  have hd (z : E3) : Continuous (fun q : ℂ => bump q • pd A (z,q)) :=
    bump_smooth.continuous.smul ((pd_smooth ha).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod bump_compact).bddAbove_image (pd_smooth ha).continuous.norm.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun y q => bump q • A (y,q)) (F' := fun y q => bump q • pd A (y,q))
    (bound := fun q => ‖bump q‖*C) (s := B)
    (closedBall_mem_nhds x one_pos) (Eventually.of_forall (fun z => (hc z).aestronglyMeasurable))
    ((hc x).integrable_of_hasCompactSupport bump_compact.smul_right) (hd x).aestronglyMeasurable
  · apply ae_of_all; intro q y hy
    rw [norm_smul]
    by_cases h : q ∈ S
    · exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (show (y,q) ∈ B ×ˢ S from ⟨hy,h⟩))) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport h]
  · exact (bump_smooth.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      bump_compact.norm.mul_right
  · apply ae_of_all; intro q y _
    have hpair : HasFDerivAt (fun z : E3 => (z,q)) (ContinuousLinearMap.inl ℝ E3 ℂ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const q y)
    exact ((ha.differentiable (by simp) (y,q)).hasFDerivAt.comp y hpair).const_smul (bump q)

set_option maxHeartbeats 800000 in
private lemma avg_n (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E3 × ℂ → F}, ContDiff ℝ ∞ A → ContDiff ℝ n (avg A) := by
  induction n with
  | zero =>
    intro F _ _ _ A h
    have hd : Differentiable ℝ (avg A) := fun x => (avg_deriv h x).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    intro F _ _ _ A h
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (avg_deriv h x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (avg A) = avg (pd A) := funext (fun x => (avg_deriv h x).fderiv)
    rw [he]
    exact ih (pd_smooth h)

set_option maxHeartbeats 800000 in
theorem smooth {V : ℝ} (hV : 0 < V) : ContDiff ℝ ∞ (profile V) := by
  let A (z : E3 × ℂ) := (Complex.I*z.2)*cis (phase V z.1 z.2)
  have hphase : ContDiff ℝ ∞ (fun z : E3 × ℂ => phase V z.1 z.2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp contDiff_fst).sub
      (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp contDiff_snd).mul (xy_smooth.comp contDiff_fst)))).div
      ((length_smooth.comp contDiff_snd).add contDiff_const) (fun z => (add_pos (length_pos _) hV).ne')
  have hcis : ContDiff ℝ ∞ cis := Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.mul contDiff_snd).mul (hcis.comp hphase)
  have he : profile V = avg A := by
    funext z
    unfold profile avg
    apply integral_congr_ae
    filter_upwards with q
    simp [A,aperture,Complex.real_smul,mul_assoc]
  rw [he]
  exact contDiff_infty.mpr (fun n => avg_n n hA)

end KGProfile
end



/-! The planar scalar critical-value theorem used by the meridional
profile. On the critical set the map is quadratically Hölder. Points
with nonzero Hessian form a planar null set, and where the Hessian
also vanishes the map is cubically Hölder on bounded balls. -/
noncomputable section
namespace KGRegularValue
open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Topology ContDiff ENNReal NNReal
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
abbrev Plane := ℝ × ℝ

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Where a differentiable map is constant, the part on which its
differential is nonzero has zero volume. The identity on this set
admits a singular within-derivative. -/
theorem nonflat_null {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Plane → F} (hg : Differentiable ℝ g) :
    volume {x | g x = 0 ∧ fderiv ℝ g x ≠ 0} = 0 := by
  classical
  let s := {x | g x = 0 ∧ fderiv ℝ g x ≠ 0}
  have H (x : Plane) (hx : x ∈ s) : ∃ L : Plane →L[ℝ] Plane,
      HasFDerivWithinAt id L s x ∧ L.det = 0 := by
    obtain ⟨u,hu⟩ : ∃ u, fderiv ℝ g x u ≠ 0 := by
      by_contra! h
      exact hx.2 (ContinuousLinearMap.ext h)
    obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (fderiv ℝ g x u) (norm_ne_zero_iff.mpr hu)
    let v := (‖fderiv ℝ g x u‖⁻¹) • u
    let p := l.comp (fderiv ℝ g x)
    have hp : p v = 1 := by
      simp [p,v,hl,norm_ne_zero_iff.mpr hu]
    let L := ContinuousLinearMap.id ℝ Plane - p.smulRight v
    refine ⟨L,?_,?_⟩
    · have hd := (hasFDerivAt_id x).sub ((l.hasFDerivAt.comp x (hg x).hasFDerivAt).smul_const v)
      exact hd.hasFDerivWithinAt.congr (fun y hy => by simp [hy.1]) (by simp [hx.1])
    · change LinearMap.det L.toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro h
      have hv : v ∈ L.toLinearMap.ker := by simp [LinearMap.mem_ker,L,hp]
      rw [h,Submodule.mem_bot] at hv
      simp [hv] at hp
  let L (x : Plane) := if h : x ∈ s then (H x h).choose else 0
  have H' (x : Plane) (hx : x ∈ s) : HasFDerivWithinAt id (L x) s x ∧ (L x).det = 0 := by
    simpa [L,hx] using (H x hx).choose_spec
  simpa using addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure Plane)
    (fun x hx => (H' x hx).1) (fun x hx => (H' x hx).2)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem holder_nat {s : Set Plane} {f : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f y-f x‖ ≤ C*‖y-x‖^n) :
    HolderOnWith ⟨C,hC⟩ (n:ℝ≥0) f s := by
  intro x hx y hy
  have H := ENNReal.ofReal_le_ofReal (h y hy x hx)
  simpa [edist_dist,dist_eq_norm,ENNReal.ofReal_mul hC,ENNReal.ofReal_pow,NNReal.coe_mk,
    ENNReal.ofReal_eq_coe_nnreal hC,NNReal.mk] using H

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma bounds {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : Plane → Y}
    (hq : ContDiff ℝ ∞ q) (R : ℝ) :
    ∃ C ≥ (0:ℝ), (∀ z ∈ closedBall (0:Plane) R, ‖q z‖ ≤ C) ∧
      ∀ x ∈ closedBall (0:Plane) R, q x = 0 → ∀ y ∈ closedBall (0:Plane) R, ‖q y‖ ≤ C*‖y-x‖ := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image hq.continuous.norm.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image (hq.continuous_fderiv (by simp)).norm.continuousOn
  let C := max 0 (max A B)
  refine ⟨C,le_max_left _ _,fun z hz => (hA (mem_image_of_mem _ hz)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro x hx hz y hy
  have hh := (convex_closedBall (0:Plane) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hq.differentiable (by simp) z)
    (fun z hmem => (show ‖fderiv ℝ q z‖ ≤ C from (hB (mem_image_of_mem _ hmem)).trans ((le_max_right _ _).trans (le_max_right _ _)))) hx hy
  simpa [hz] using hh

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma powers {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ C ≥ (0:ℝ),
      (∀ x ∈ closedBall 0 R, fderiv ℝ f x = 0 → ∀ y ∈ closedBall 0 R, ‖f y-f x‖ ≤ C*‖y-x‖^2) ∧
      (∀ x ∈ closedBall 0 R, fderiv ℝ f x = 0 → fderiv ℝ (fderiv ℝ f) x = 0 →
        ∀ y ∈ closedBall 0 R, ‖f y-f x‖ ≤ C*‖y-x‖^3) := by
  let d : Plane → Plane →L[ℝ] ℝ := fderiv ℝ f
  let e : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := fderiv ℝ d
  have hd : ContDiff ℝ ∞ d := hf.fderiv_right (by simp)
  have he : ContDiff ℝ ∞ e := hd.fderiv_right (by simp)
  let B := closedBall (0:Plane) R
  obtain ⟨C,hC,bound2,bound3⟩ := bounds he R
  have cv : Convex ℝ B := convex_closedBall _ _
  have H {x y : Plane} (hx : x ∈ B) (hy : y ∈ B) (h₁ : d x = 0) (K : ℝ) (hK : 0 ≤ K)
      (b : ∀ z ∈ B ∩ closedBall x ‖y-x‖, ‖e z‖ ≤ K) : ‖f y-f x‖ ≤ K*‖y-x‖^2 := by
    let U := B ∩ closedBall x ‖y-x‖
    have cvU : Convex ℝ U := cv.inter (convex_closedBall _ _)
    have xi : x ∈ U := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
    have yi : y ∈ U := ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩
    have bd (z : Plane) (hz : z ∈ U) : ‖d z‖ ≤ K*‖y-x‖ := by
      have hh := cvU.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hd.differentiable (by simp)) z) b xi hz
      rw [h₁,sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (show ‖z-x‖ ≤ ‖y-x‖ from hz.2) hK)
    have hh := cvU.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hf.differentiable (by simp)) z) bd xi yi
    simpa [pow_two,mul_assoc] using hh
  refine ⟨C,hC,fun x hx h₁ y hy => H hx hy h₁ C hC (fun z hz => bound2 z hz.1),?_⟩
  intro x hx h₁ h₂ y hy
  have b (z : Plane) (hz : z ∈ B ∩ closedBall x ‖y-x‖) : ‖e z‖ ≤ C*‖y-x‖ := by
    have hh := bound3 x hx h₂ z hz.1
    exact hh.trans (mul_le_mul_of_nonneg_left (show ‖z-x‖ ≤ ‖y-x‖ from hz.2) hC)
  have hh := H hx hy h₁ _ (mul_nonneg hC (norm_nonneg _)) b
  convert hh using 1; ring

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- All critical values of a smooth real function on the real plane
form a Lebesgue null set. -/
theorem scalar_sard {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    volume (f '' {x | fderiv ℝ f x = 0}) = 0 := by
  let d := fderiv ℝ f
  let e := fderiv ℝ d
  let s := {x | d x = 0}
  let u := {x | d x = 0 ∧ e x ≠ 0}
  let w := {x | d x = 0 ∧ e x = 0}
  have hd : ContDiff ℝ ∞ d := contDiff_infty_iff_fderiv.mp hf |>.2
  have hu : volume u = 0 := nonflat_null (hd.differentiable (by simp))
  have hr (R : ℕ) : volume (f '' (s ∩ closedBall 0 (R:ℝ))) = 0 := by
    let B := closedBall (0:Plane) (R:ℝ)
    obtain ⟨C,hC,h₂,h₃⟩ := powers hf R
    have H₂ := holder_nat (s := u ∩ B) hC 2 (fun x hx y hy => h₂ x hx.2 hx.1.1 y hy.2)
    have H₃ := holder_nat (s := w ∩ B) hC 3 (fun x hx y hy => h₃ x hx.2 hx.1.1 hx.1.2 y hy.2)
    have A := H₂.hausdorffMeasure_image_le (by norm_num) (d := 1) (by norm_num)
    have D := H₃.hausdorffMeasure_image_le (by norm_num) (d := 1) (by norm_num)
    have H : (hausdorffMeasure 3 : Measure Plane) = 0 := Real.hausdorffMeasure_of_finrank_lt (by norm_num [Plane,Module.finrank_prod])
    have hB : volume (u ∩ B) = 0 := measure_mono_null inter_subset_left hu
    norm_num [hausdorffMeasure_real,hausdorffMeasure_prod_real,hB] at A
    norm_num [hausdorffMeasure_real,H] at D
    have heq : s ∩ B = (u ∩ B) ∪ (w ∩ B) := by
      ext x; simp [s,u,w]; tauto
    rw [show s ∩ closedBall 0 (R:ℝ) = _ from heq, image_union]
    exact measure_union_null A D
  change volume (f '' s) = 0
  rw [← iUnion_inter_closedBall_nat s 0,image_iUnion]
  exact measure_iUnion_null hr

end KGRegularValue
end



/-! A common regular level for every carrier angle of the explicit
southern-aperture profile. -/
noncomputable section
namespace KGLevel
open KGProfile KGAperture KGCommonSpeed KGRegularValue KGSignal OMA.S_mo_495160 Set Metric Filter MeasureTheory
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
def scalar (V : ℝ) (a : Circle) (z : E3) := ((a:ℂ)*profile V z).re
set_option maxHeartbeats 800000 in
def meridian (w : Plane) := xyz (w.1:ℂ) w.2
set_option maxHeartbeats 800000 in
def energy (V : ℝ) (w : Plane) := ‖profile V (meridian w)‖^2

set_option maxHeartbeats 800000 in
lemma scalar_smooth {V : ℝ} (hv : 0 < V) (a : Circle) : ContDiff ℝ ∞ (scalar V a) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (smooth hv))

set_option maxHeartbeats 800000 in
lemma msmooth : ContDiff ℝ ∞ meridian := xyz_smooth.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)
set_option maxHeartbeats 800000 in
lemma esmooth {V : ℝ} (hv : 0 < V) : ContDiff ℝ ∞ (energy V) := ((smooth hv).comp msmooth).norm_sq ℝ

set_option maxHeartbeats 800000 in
private lemma spin_one (z : E3) : spin 1 z = z := by simp [spin]
set_option maxHeartbeats 800000 in
private lemma spsmooth (a : Circle) : ContDiff ℝ ∞ (spin a) :=
  xyz_smooth.comp ((contDiff_const.mul xy_smooth).prodMk (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff)

set_option maxHeartbeats 800000 in
private lemma imaginary_zero {V : ℝ} (hv : 0 < V) (a : Circle) (z : E3)
    (h : fderiv ℝ (scalar V a) z = 0) : ((a:ℂ)*profile V z).im = 0 := by
  let P (t : ℝ) := spin (Circle.exp t) z
  have hcis : ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t:ℂ)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hP : ContDiff ℝ ∞ P := xyz_smooth.comp ((hcis.mul contDiff_const).prodMk contDiff_const)
  have hP0 : P 0 = z := by simp [P,spin_one]
  have hd := ((scalar_smooth hv a).differentiable (by simp) (P 0)).hasFDerivAt.comp 0 ((hP.differentiable (by simp) 0).hasFDerivAt)
  rw [hP0,h,ContinuousLinearMap.zero_comp] at hd
  let u := (a:ℂ)*profile V z
  have he : scalar V a ∘ P = fun t => Real.cos t*u.re-Real.sin t*u.im := by
    funext t
    simp only [Function.comp_apply,scalar,P,equivariant]
    rw [show (a:ℂ)*((Circle.exp t:ℂ)*profile V z) = (Circle.exp t:ℂ)*u by dsimp [u]; ring]
    rw [Complex.mul_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rw [he] at hd
  have hd' := ((Real.hasDerivAt_cos 0).mul_const u.re).sub ((Real.hasDerivAt_sin 0).mul_const u.im)
  change u.im = 0
  simpa using (hd'.unique hd.hasDerivAt)

set_option maxHeartbeats 800000 in
/-- At a spatial critical point, the squared critical value is a
critical value of the two-variable meridional energy. -/
theorem critical_reduction {V : ℝ} (hv : 0 < V) (a : Circle) (z : E3)
    (h : fderiv ℝ (scalar V a) z = 0) : ∃ w : Plane, fderiv ℝ (energy V) w = 0 ∧ energy V w = (scalar V a z)^2 := by
  let w : Plane := (‖xy z‖,z 2)
  let c := Circle.exp (xy z).arg
  let P (y : Plane) := spin c (meridian y)
  let u (y : Plane) := (a:ℂ)*profile V (P y)
  have hm : P w = z := by
    change xyz ((c:ℂ)*xy (meridian w)) ((meridian w) 2) = z
    simp only [meridian,xy_xyz,xyz2,w]
    rw [mul_comm,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I,xyz_xy]
  have hp : ContDiff ℝ ∞ P := (spsmooth c).comp msmooth
  have hs : ContDiff ℝ ∞ u := contDiff_const.mul ((smooth hv).comp hp)
  have him : (u w).im = 0 := by simpa [u,hm] using imaginary_zero hv a z h
  have hre : ∀ y, (u y).re = scalar V a (P y) := fun _ => rfl
  have hd := ((scalar_smooth hv a).differentiable (by simp) (P w)).hasFDerivAt.comp w ((hp.differentiable (by simp) w).hasFDerivAt)
  rw [hm,h,ContinuousLinearMap.zero_comp] at hd
  have hrr : HasFDerivAt (fun y => (u y).re) 0 w := hd
  have hii := (Complex.imCLM.contDiff.comp hs).differentiable (by simp) w
  have he (y : Plane) : energy V y = (u y).re*(u y).re+(u y).im*(u y).im := by
    calc
      _ = ‖u y‖^2 := by simp [energy,u,P,equivariant,Circle.norm_coe]
      _ = _ := by rw [Complex.sq_norm,Complex.normSq_apply]
  refine ⟨w,?_,?_⟩
  · have he' := (hrr.mul hrr).add (hii.hasFDerivAt.mul hii.hasFDerivAt)
    rw [funext he]
    simpa [Function.comp_def,Pi.mul_def,Pi.add_def,Complex.imCLM_apply,him] using he'.fderiv
  · rw [he,him,zero_mul,add_zero,hre,hm,pow_two]

set_option maxHeartbeats 800000 in
/-- A *single* level applies simultaneously at every spatial point and
for every carrier angle, and lies strictly between the sign witnesses. -/
theorem shared_level {V : ℝ} (hv : 0 < V) :
    ∃ ell : ℝ, 0 < ell ∧ ell < (profile V (axis 0)).re ∧
      ∀ a z, scalar V a z = -ell → fderiv ℝ (scalar V a) z ≠ 0 := by
  let d := (profile V (axis 0)).re
  have hd : 0 < d := positive hv
  have hnull := scalar_sard (esmooth hv)
  have hex : ∃ s ∈ Ioo (0:ℝ) (d^2), s ∉ energy V '' {x | fderiv ℝ (energy V) x = 0} := by
    by_contra! hh
    have ho := measure_mono_null hh hnull
    rw [Real.volume_Ioo] at ho
    have hp : 0 < d^2 := sq_pos_of_pos hd
    simp [ENNReal.ofReal_eq_zero,hp.not_ge] at ho
  obtain ⟨s,hs,hn⟩ := hex
  have hsqrt := Real.sq_sqrt hs.1.le
  refine ⟨Real.sqrt s,Real.sqrt_pos.mpr hs.1,by nlinarith [hs.2,Real.sqrt_nonneg s],?_⟩
  intro a z hz hf
  obtain ⟨w,hw,he⟩ := critical_reduction hv a z hf
  apply hn
  exact ⟨w,hw,by rw [he,hz,neg_sq,hsqrt]⟩

set_option maxHeartbeats 800000 in
/-- A compact scaled ball has a single quantitative margin for both
signs and the derivative band, uniformly over every carrier phase. -/
theorem uniform_band {V : ℝ} (hv : 0 < V) :
    ∃ ell > (0:ℝ), ∀ M : ℝ, 1 ≤ M → ∃ η > (0:ℝ),
      (∀ a z, ‖z‖ ≤ M → |ell+scalar V a z| ≤ 2*η → 2*η < ‖fderiv ℝ (scalar V a) z‖) ∧
      (∀ a, ∃ z : E3, ‖z‖ = 1 ∧ ell+scalar V a z ≤ -(2*η) ∧ 2*η ≤ ell+scalar V a 0) := by
  obtain ⟨ell,hell,hsmall,hreg⟩ := shared_level hv
  refine ⟨ell,hell,fun M hM => ?_⟩
  let J (p : ℂ × E3) := (p.1 * profile V p.2).re
  have hJ : ContDiff ℝ ∞ J := Complex.reCLM.contDiff.comp (contDiff_fst.mul ((smooth hv).comp contDiff_snd))
  let D (p : ℂ × E3) := (fderiv ℝ J p).comp (ContinuousLinearMap.inr ℝ ℂ E3)
  have hD : ContDiff ℝ ∞ D := (hJ.fderiv_right (by simp)).clm_comp contDiff_const
  have hder (a : Circle) (z : E3) : fderiv ℝ (scalar V a) z = D (a,z) :=
    ((hJ.differentiable (by simp) ((a:ℂ),z)).hasFDerivAt.comp z
      ((hasFDerivAt_const (a:ℂ) z).prodMk (hasFDerivAt_id z))).fderiv
  let T := (univ : Set Circle) ×ˢ closedBall (0:E3) M
  let G (p : Circle × E3) := |ell+J (p.1,p.2)|+‖D (p.1,p.2)‖
  have hco : Continuous (fun p : Circle × E3 => ((p.1:ℂ),p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hG : Continuous G := (continuous_abs.comp (continuous_const.add (hJ.continuous.comp hco))).add (hD.continuous.comp hco).norm
  have hpos (p : Circle × E3) : 0 < G p := by
    by_cases h : J (p.1,p.2) = -ell
    · have hh := norm_pos_iff.mpr (hreg p.1 p.2 h)
      rw [hder] at hh
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) hh
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by intro he; apply h; linarith)) (norm_nonneg _)
  have hT : IsCompact T := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨p,hp,hmin⟩ := hT.exists_isMinOn (show T.Nonempty from ⟨(1,0),mem_univ _,mem_closedBall_self (by linarith)⟩) hG.continuousOn
  let η := min (G p/8) (min (ell/4) (((profile V (axis 0)).re-ell)/4))
  have he : 0 < η := lt_min (by linarith [hpos p]) (lt_min (by linarith) (by linarith))
  have e₁ : η ≤ G p/8 := min_le_left _ _
  have e₂ : η ≤ ell/4 := (min_le_right _ _).trans (min_le_left _ _)
  have e₃ : η ≤ ((profile V (axis 0)).re-ell)/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,he,?_,?_⟩
  · intro a z hz h
    have hh := hmin (show (a,z) ∈ T from ⟨mem_univ _,by simpa using hz⟩)
    change G p ≤ |ell+scalar V a z|+‖D ((a:ℂ),z)‖ at hh
    rw [hder]
    linarith
  · intro a
    let z := spin (-a⁻¹) (axis 0)
    have hz : scalar V a z = -(profile V (axis 0)).re := by
      simp only [scalar,z,equivariant,←mul_assoc]; simp
    refine ⟨z,by simp [z,spin_norm,axis_unit],?_,?_⟩
    · rw [hz]; linarith
    · simp only [scalar,KGAperture.center,mul_zero,Complex.zero_re,add_zero]; linarith

set_option maxHeartbeats 800000 in
/-- The derivative and sign bounds persist under all spatial frames
and every background scaling bounded below by one. These quantifiers
allow the scale and frame to vary at every real time. -/
theorem framed_band {V : ℝ} (hv : 0 < V) : ∃ ell > (0:ℝ), ∀ M, 1 ≤ M → ∃ eta > (0:ℝ),
    ∀ (R : E3 ≃ₗᵢ[ℝ] E3) (a : Circle) (B : ℝ), 1 ≤ B →
    let P (z : E3) := (B/ell)*(ell+scalar V a (R z))
    (∀ z, ‖z‖ ≤ M → |P z| ≤ 2*eta → 2*eta < ‖fderiv ℝ P z‖) ∧
      ∃ z : E3, ‖z‖ = 1 ∧ P z ≤ -(2*eta) ∧ 2*eta ≤ P 0 := by
  obtain ⟨ell,he,h⟩ := uniform_band hv
  refine ⟨ell,he,fun M hM => ?_⟩
  obtain ⟨d,hd,hreg,hsg⟩ := h M hM
  refine ⟨d/ell,div_pos hd he,fun R a B hB => ?_⟩
  have hb : 0 < B/ell := div_pos (by linarith) he
  have scale : 2*(d/ell) ≤ (B/ell)*(2*d) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) hd.le]
  constructor
  · intro z hz hval
    change |(B/ell)*(ell+scalar V a (R z))| ≤ _ at hval
    rw [abs_mul,abs_of_pos hb] at hval
    have hband := (mul_le_mul_iff_right₀ hb).mp (hval.trans scale)
    have hD := hreg a (R z) (by simpa using hz) hband
    have dh := ((((scalar_smooth hv a).differentiable (by simp) (R z)).hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt).const_add ell).const_smul (B/ell)
    change 2*(d/ell) < ‖fderiv ℝ ((B/ell) • fun x => ell+(scalar V a ∘ R) x) z‖
    rw [dh.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos hb,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    exact scale.trans_lt (mul_lt_mul_of_pos_left hD hb)
  · obtain ⟨w,hw,hn,hpos⟩ := hsg a
    refine ⟨R.symm w,by simpa using hw,?_,?_⟩
    · dsimp only
      rw [R.apply_symm_apply]
      nlinarith [mul_le_mul_of_nonneg_left hn hb.le]
    · dsimp only
      rw [map_zero]
      exact scale.trans (mul_le_mul_of_nonneg_left hpos hb.le)

end KGLevel
end



/-! Decay for shrinking distances that are large compared with the wavelength.
The first-order phase is a retarded phase of an auxiliary straight track. -/
noncomputable section
namespace KGSignalTransition
open KGSignal KGSignal.PeriodicPhase KGSignalLocalization KGOscillation Set Filter MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : PeriodicPhase Chart)

set_option maxHeartbeats 800000 in
private def ret {c : ℝ → E} (n : Chart → E) (z : ℝ × (ℝ × E) × Chart) :=
  (z.2.1.1-⟪n z.2.2,c z.2.1.1⟫-z.1*⟪n z.2.2,z.2.1.2⟫,z.2.2)

set_option maxHeartbeats 800000 in
private lemma ret_smooth {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n) :
    ContDiff ℝ ∞ (ret (c := c) n) := by
  let t : ℝ × (ℝ × E) × Chart → ℝ := fun z => z.2.1.1
  let w : ℝ × (ℝ × E) × Chart → E := fun z => z.2.1.2
  let y : ℝ × (ℝ × E) × Chart → Chart := fun z => z.2.2
  have ht : ContDiff ℝ ∞ t := contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have hw : ContDiff ℝ ∞ w := contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ y := contDiff_snd.comp contDiff_snd
  exact ((ht.sub ((hn.comp hy).inner ℝ (hc.comp ht))).sub (contDiff_fst.mul ((hn.comp hy).inner ℝ hw))).prodMk hy

set_option maxHeartbeats 800000 in
private def base (t : ℝ) (y : Chart) := (F.g (t,y),y)
set_option maxHeartbeats 800000 in
private def coeff (A : ℝ × Chart → ℂ) (j : ℤ) (diag : Bool) (Q : ℂ →L[ℝ] ℝ) (z : ℝ × Chart) :=
  let q := diagonalCut F.h (F.τ j (base F z.1 z.2)-z.1)
  (if diag then q else 1-q) * Q (F.piece A j (base F z.1 z.2))

set_option maxHeartbeats 800000 in
private lemma coeff_smooth {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (j : ℤ) (d : Bool) (Q : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (coeff F A j d Q) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Chart => base F z.1 z.2) := F.smooth_g.prodMk contDiff_snd
  have hq := (diagonalCut_smooth F.h).comp (((F.smooth_inv (F.center j)).comp hs).sub contDiff_fst)
  have hA := Q.contDiff.comp ((F.smooth_piece ha j).comp hs)
  cases d
  · exact (contDiff_const.sub hq).mul hA
  · exact hq.mul hA

set_option maxHeartbeats 800000 in
private lemma coeff_active {A : ℝ × Chart → ℂ} {j : ℤ} {d : Bool} {Q : ℂ →L[ℝ] ℝ} {t : ℝ} {y : Chart}
    (h : coeff F A j d Q (t,y) ≠ 0) : F.piece A j (base F t y) ≠ 0 := by
  intro he
  simp [coeff,he] at h

set_option maxHeartbeats 800000 in
private lemma coeff_diag {A : ℝ × Chart → ℂ} (hA : F.Active A) {j : ℤ} {Q : ℂ →L[ℝ] ℝ} {t : ℝ} {y : Chart}
    (h : coeff F A j true Q (t,y) ≠ 0) : F.τ j (base F t y) = t := by
  apply frozen_base F hA
  apply mul_ne_zero
  · exact_mod_cast (mul_ne_zero_iff.mp h).1
  · exact coeff_active F h

set_option maxHeartbeats 800000 in
private lemma coeff_off {A : ℝ × Chart → ℂ} {j : ℤ} {Q : ℂ →L[ℝ] ℝ} {t : ℝ} {y : Chart}
    (h : coeff F A j false Q (t,y) ≠ 0) : F.τ j (base F t y) ≠ t := by
  intro he
  simp [coeff,he,diagonalCut_one F.hpos (show |(0:ℝ)| ≤ F.h by simpa using F.hpos.le)] at h

set_option maxHeartbeats 800000 in
private lemma slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : ℝ × P × Chart → ℝ} (hG : ContDiff ℝ ∞ G) (s : ℝ) (p : P) :
    ContDiff ℝ ∞ (fun y => G (s,p,y)) := hG.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

set_option maxHeartbeats 800000 in
private lemma core_slope {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) {A : ℝ × Chart → ℂ} (hA : F.Active A)
    {j : ℤ} {Q : ℂ →L[ℝ] ℝ} {p : ℝ × E} {y : Chart} (hy : coeff F A j true Q (p.1,y) ≠ 0) :
    fderiv ℝ (F.τ j ∘ ret (c := c) n) (0,p,y) (1,0) = -⟪n y,p.2⟫ / F.D (p.1,y) := by
  let G := F.τ j ∘ ret (c := c) n
  have hG : ContDiff ℝ ∞ G := (F.smooth_inv (F.center j)).comp (ret_smooth hc hn)
  let g (y : Chart) := fderiv ℝ G (0,p,y) (1,0)
  have he := coeff_diag F hA hy
  have ham := mul_ne_zero_iff.mp (coeff_active F hy)
  change (weight F.h (F.τ j (base F p.1 y)-F.center j):ℂ) ≠ 0 ∧
    A (F.τ j (base F p.1 y),y) ≠ 0 at ham
  rw [he] at ham
  have hh := focus_jet F hA ham.2 (by exact_mod_cast ham.1) (-⟪n y,p.2⟫)
  have hrad := (hG.differentiable (by simp) (0,p,y)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (p,y)))
  change HasDerivAt (fun s => G (s,p,y)) (g y) 0 at hrad
  apply hrad.unique
  apply hh.congr_of_eventuallyEq
  filter_upwards with s
  simp [G,ret,hg,sub_eq_add_neg]

set_option maxHeartbeats 800000 in
private theorem diagonal {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀)) (hw : p₀.2 ≠ 0)
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hkr : Tendsto (fun i => k i*r i) atTop atTop) (j : ℤ) (Q : ℂ →L[ℝ] ℝ) (θ : ℝ) :
    Tendsto (fun i => ∫ y, b y*coeff F A j true Q ((p i).1,y)*
      Real.cos (k i*F.τ j (ret (c := c) n (r i,p i,y))+θ)) atTop (𝓝 0) := by
  let G := F.τ j ∘ ret (c := c) n
  have hG : ContDiff ℝ ∞ G := (F.smooth_inv (F.center j)).comp (ret_smooth hc hn)
  let g (y : Chart) := fderiv ℝ G (0,p₀,y) (1,0)
  let a (y : Chart) := b y*coeff F A j true Q (p₀.1,y)
  let wave (i : ℕ) (y : Chart) := b y*coeff F A j true Q ((p i).1,y)
  let f (i : ℕ) (y : Chart) := (G (r i,p i,y)-G (0,p i,y))/r i + (k i*(p i).1+θ)/(k i*r i)
  have hjet : ContDiff ℝ ∞ g :=
    ((hG.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := (((slice hG _ _).sub (slice hG _ _)).div_const _).add contDiff_const
  have hsame (v : Chart) : LocallySame v f g := by
    intro K hK ε hε
    filter_upwards [branch_blowup hG hp hr hrp v K hK ε hε] with i hi
    intro y hy
    have hq := ((((slice hG (r i) (p i)).sub (slice hG 0 (p i))).div_const (r i)).differentiable
      (by simp) y).hasFDerivAt
    have hq' := (hq.add_const ((k i*(p i).1+θ)/(k i*r i))).fderiv
    change fderiv ℝ (f i) y = _ at hq'
    simpa only [D,hq',g] using hi y hy
  have hcoef := coeff_smooth F ha j true Q
  have has : ContDiff ℝ ∞ a := hb.mul (hcoef.comp (contDiff_const.prodMk contDiff_id))
  have hsub {y} (hy : a y ≠ 0) := mul_ne_zero_iff.mp hy
  have hpatch' : SpherePatch n {y | a y ≠ 0} :=
    ⟨fun y hy => hpatch.diff y (hsub hy).1,fun y hy => hpatch.unit y (hsub hy).1,
     hpatch.inj.mono (fun _ hy => (hsub hy).1),fun y hy => hpatch.normal y (hsub hy).1⟩
  let V := deriv c p₀.1
  let line (s : ℝ) := s • V
  have hline (s : ℝ) : HasDerivAt line V s := by simpa [line] using (hasDerivAt_id s).smul_const V
  have den {y} (hy : a y ≠ 0) : F.D (p₀.1,y) ≠ 0 := by
    have he := coeff_diag F hA (hsub hy).2
    have h := (mul_ne_zero_iff.mp (coeff_active F (hsub hy).2)).2
    change A (F.τ j (base F p₀.1 y),y) ≠ 0 at h
    rw [he] at h
    linarith [hA _ _ h,F.dpos]
  have slope (y : Chart) (hy : a y ≠ 0) : g y = -⟪n y,p₀.2⟫ / F.D (p₀.1,y) :=
    core_slope F hc hn hg hA (hsub hy).2
  have eqn (y : Chart) (hy : a y ≠ 0) : g y = 0+⟪n y,line (g y)-p₀.2⟫ := by
    have he := (eq_div_iff (den hy)).mp (slope y hy)
    rw [hD] at he
    simp only [zero_add,inner_sub_right,line,real_inner_smul_right,V]
    linarith
  have hlim := off_diagonal_decay has hs.mul_right hjet hpatch' (fun s => (hline s).differentiableAt)
    0 p₀.2 (fun y hy => (has.continuous.continuousAt.eventually_ne hy).mono (fun _ h => eqn _ h))
    (fun y hy => by rw [(hline _).deriv,←hD]; exact den hy)
    (fun y _ => or_iff_not_imp_left.mpr (fun h => by rw [not_not.mp h]; simpa [line] using hw.symm))
    (f := f) hf (hsame _) (hsame _) hkr (A := wave)
    (fun _ => hb.continuous.mul (hcoef.continuous.comp (continuous_const.prodMk continuous_id)))
    (fun _ => hs.mul_right) (compact_amplitude hb.continuous hs hcoef.continuous (continuous_fst.tendsto _ |>.comp hp))
  apply hlim.congr
  intro i
  apply integral_congr_ae
  filter_upwards with y
  by_cases hh : wave i y = 0
  · change wave i y * _ = wave i y * _
    simp [hh]
  have hbase := coeff_diag F hA (mul_ne_zero_iff.mp hh).2
  have he : G (0,p i,y) = (p i).1 := by simpa [G,ret,base,hg] using hbase
  change wave i y * Real.cos ((k i*r i)*f i y) = wave i y * Real.cos (k i*G (r i,p i,y)+θ)
  congr 2
  dsimp [f]
  rw [he]
  field_simp [(hrp i).ne',(hkp i).ne']
  ring

set_option maxHeartbeats 800000 in
private theorem other {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀))
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop)
    (j : ℤ) (Q : ℂ →L[ℝ] ℝ) (θ : ℕ → ℝ) :
    Tendsto (fun i => ∫ y, b y*coeff F A j false Q ((p i).1,y)*
      Real.cos (k i*F.τ j (ret (c := c) n (r i,p i,y))+θ i)) atTop (𝓝 0) := by
  let G (z : (ℝ × (ℝ × E)) × Chart) := F.τ j (ret (c := c) n (z.1.1,z.1.2,z.2))
  have hG : ContDiff ℝ ∞ G := ((F.smooth_inv (F.center j)).comp (ret_smooth hc hn)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  let g (y : Chart) := G ((0,p₀),y)
  let a (y : Chart) := b y*coeff F A j false Q (p₀.1,y)
  let wave (i : ℕ) (y : Chart) := b y*coeff F A j false Q ((p i).1,y)
  let f (i : ℕ) (y : Chart) := G ((r i,p i),y)+θ i/k i
  have h₀ (y : Chart) : g y = F.τ j (base F p₀.1 y) := by simp [g,G,ret,base,hg]
  have hcoef := coeff_smooth F ha j false Q
  have has : ContDiff ℝ ∞ a := hb.mul (hcoef.comp (contDiff_const.prodMk contDiff_id))
  have hsub {y} (hy : a y ≠ 0) := mul_ne_zero_iff.mp hy
  have hpatch' : SpherePatch n {y | a y ≠ 0} :=
    ⟨fun y hy => hpatch.diff y (hsub hy).1,fun y hy => hpatch.unit y (hsub hy).1,
     hpatch.inj.mono (fun _ hy => (hsub hy).1),fun y hy => hpatch.normal y (hsub hy).1⟩
  have heq (y : Chart) (hy : a y ≠ 0) : g y = p₀.1+⟪n y,c (g y)-c p₀.1⟫ := by
    have he := (F.piece_match hA (coeff_active F (hsub hy).2)).1
    change F.g (F.τ j (base F p₀.1 y),y) = F.g (p₀.1,y) at he
    rw [←h₀,hg,hg] at he
    rw [inner_sub_right]
    linarith
  have den (y : Chart) (hy : a y ≠ 0) : 1-⟪n y,deriv c (g y)⟫ ≠ 0 := by
    rw [←hD,h₀]
    have hh := hA _ _ (mul_ne_zero_iff.mp (coeff_active F (hsub hy).2)).2
    change 4*F.d ≤ F.D (F.τ j (base F p₀.1 y),y) at hh
    linarith [F.dpos]
  have hl := off_diagonal_decay has hs.mul_right (hG.comp (contDiff_const.prodMk contDiff_id))
    hpatch' (hc.differentiable (by simp)) p₀.1 (c p₀.1)
    (fun y hy => (has.continuous.continuousAt.eventually_ne hy).mono (fun _ h => heq _ h)) den
    (fun y hy => Or.inl (by change g y ≠ p₀.1; rw [h₀]; exact coeff_off F (hsub hy).2))
    (f := f) (fun _ => (hG.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const)
    (angular_same hG (hr.prodMk_nhds hp) _ _) (angular_same hG (hr.prodMk_nhds hp) _ _) hk (A := wave)
    (fun _ => hb.continuous.mul (hcoef.continuous.comp (continuous_const.prodMk continuous_id)))
    (fun _ => hs.mul_right) (compact_amplitude hb.continuous hs hcoef.continuous (continuous_fst.tendsto _ |>.comp hp))
  apply hl.congr
  intro i
  apply integral_congr_ae
  filter_upwards with y
  change _*Real.cos (k i*(G ((r i,p i),y)+θ i/k i)) = _
  rw [mul_add,mul_div_cancel₀ _ (hkp i).ne']

set_option maxHeartbeats 800000 in
private theorem real_piece {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀)) (hw : p₀.2 ≠ 0)
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hk : Tendsto k atTop atTop) (hkr : Tendsto (fun i => k i*r i) atTop atTop)
    (j : ℤ) (Q : ℂ →L[ℝ] ℝ) (θ : ℝ) :
    Tendsto (fun i => ∫ y, b y*Q (F.piece A j (ret (c := c) n (r i,p i,y)))*
      Real.cos (k i*F.τ j (ret (c := c) n (r i,p i,y))+θ)) atTop (𝓝 0) := by
  let Z (i : ℕ) : ℝ × E := ((p i).1,c (p i).1+r i • (p i).2)
  let Z' (i : ℕ) : ℝ × E := ((p i).1,c (p i).1)
  have ht := (continuous_fst.tendsto p₀).comp hp
  have hx := (hc.continuous.tendsto p₀.1).comp ht
  have hZ' : Tendsto Z' atTop (𝓝 (p₀.1,c p₀.1)) := ht.prodMk_nhds hx
  have hZ : Tendsto Z atTop (𝓝 (p₀.1,c p₀.1)) := by
    simpa [Z] using ht.prodMk_nhds (hx.add (hr.smul ((continuous_snd.tendsto p₀).comp hp)))
  let a (i : ℕ) (y : Chart) := F.piece A j (ret (c := c) n (r i,p i,y))
  let a' (i : ℕ) (y : Chart) := F.piece A j (base F (p i).1 y)
  let co (i : ℕ) (y : Chart) := Real.cos (k i*F.τ j (ret (c := c) n (r i,p i,y))+θ)
  have ca (i : ℕ) : Continuous (a i) := ((F.smooth_piece ha j).comp (ret_smooth hc hn)).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have ca' (i : ℕ) : Continuous (a' i) := (F.smooth_piece ha j).continuous.comp
    ((F.smooth_g.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_id)
  have cc (i : ℕ) : Continuous (co i) := Real.continuous_cos.comp ((continuous_const.mul
    ((((F.smooth_inv (F.center j)).comp (ret_smooth hc hn)).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).add continuous_const)
  have heq (i : ℕ) (y : Chart) : args n (Z i,y) = ret (c := c) n (r i,p i,y) := by
    simp [Z,args,ret,inner_add_right,real_inner_smul_right,sub_sub]
  have heq' (i : ℕ) (y : Chart) : args n (Z' i,y) = base F (p i).1 y := by simp [Z',args,base,hg]
  have hfreeze : Tendsto (fun i => ∫ y, |b y| * ‖a i y-a' i y‖) atTop (𝓝 0) := by
    simpa only [heq,heq',a,a'] using freeze_piece F hn ha j hb.continuous hs hZ hZ'
  let err (i : ℕ) (y : Chart) := b y*(Q (a i y)-Q (a' i y))*co i y
  have herr (i : ℕ) : Integrable (err i) :=
    ((hb.continuous.mul ((Q.continuous.comp (ca i)).sub (Q.continuous.comp (ca' i)))).mul (cc i)).integrable_of_hasCompactSupport
      hs.mul_right.mul_right
  have elim : Tendsto (fun i => ∫ y, err i y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun i => ‖Q‖*(∫ y, |b y| * ‖a i y-a' i y‖)) _ (by simpa using hfreeze.const_mul ‖Q‖)
    intro i
    rw [←integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    have hbnd : Integrable (fun y => |b y| * ‖a i y-a' i y‖) := (hb.continuous.abs.mul (((ca i).sub (ca' i)).norm)).integrable_of_hasCompactSupport hs.abs.mul_right
    apply integral_mono (herr i).norm (hbnd.const_mul _) (fun y => ?_)
    calc
      ‖err i y‖ = |b y| * ‖Q (a i y-a' i y)‖ * |co i y| := by simp [err,Real.norm_eq_abs]
      _ ≤ |b y| * (‖Q‖*‖a i y-a' i y‖) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (abs_nonneg _)) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have d := diagonal F hc hn hg hD ha hA hb hs hpatch hp hw hr hrp hkp hkr j Q θ
  have o := other F hc hn hg hD ha hA hb hs hpatch hp hr hkp hk j Q (fun _ => θ)
  have hi (i : ℕ) (v : Bool) : Integrable (fun y => b y*coeff F A j v Q ((p i).1,y)*co i y) :=
    ((hb.continuous.mul ((coeff_smooth F ha j v Q).continuous.comp
      (continuous_const.prodMk continuous_id))).mul (cc i)).integrable_of_hasCompactSupport hs.mul_right.mul_right
  have total := (d.add o).add elim
  rw [zero_add,zero_add] at total
  apply total.congr
  intro i
  change ((∫ y, b y*coeff F A j true Q ((p i).1,y)*co i y)+
    (∫ y, b y*coeff F A j false Q ((p i).1,y)*co i y))+(∫ y, err i y) = _
  rw [←integral_add (hi i true) (hi i false)]
  let S (v : Bool) (y : Chart) := b y*coeff F A j v Q ((p i).1,y)*co i y
  change (∫ y, (S true+S false) y)+(∫ y,err i y) = _
  refine (integral_add (f := S true+S false) (g := err i) (μ := volume) ((hi i true).add (hi i false)) (herr i)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  simp only [S,Pi.add_apply,coeff,Bool.false_eq_true,if_true,if_false,err,a',a,co]
  ring

set_option maxHeartbeats 800000 in
/-- For observations at a shrinking distance r from the track with k*r tending
to infinity, the full recombined real angular field decays. Time and the
displacement direction may both vary, with any nonzero limiting direction. -/
theorem transition {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hnorm : ∀ y, ‖n y‖ ≤ 1) (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫)
    (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀)) (hw : p₀.2 ≠ 0)
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hkr : Tendsto (fun i => k i*r i) atTop atTop) :
    Tendsto (fun i => ∫ y, b y*(F.signal (modulate A (k i))
      (args n (((p i).1,c (p i).1+r i • (p i).2),y))).re) atTop (𝓝 0) := by
  let z (i : ℕ) : ℝ × E := ((p i).1,c (p i).1+r i • (p i).2)
  have ht := (continuous_fst.tendsto p₀).comp hp
  have hz : Tendsto z atTop (𝓝 (p₀.1,c p₀.1)) := by
    simpa [z] using ht.prodMk_nhds (((hc.continuous.tendsto p₀.1).comp ht).add
      (hr.smul ((continuous_snd.tendsto p₀).comp hp)))
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono' (l := atTop) _ hkr
    filter_upwards [hr.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with i hi
    exact mul_le_of_le_one_right (hkp i).le hi.le
  have heq (i : ℕ) (y : Chart) : ret (c := c) n (r i,p i,y) = args n (z i,y) := by
    simp [z,args,ret,inner_add_right,real_inner_smul_right,sub_sub]
  change Tendsto (fun i => ∫ y, b y*(F.signal (modulate A (k i)) (args n (z i,y))).re) atTop (𝓝 0)

  obtain ⟨R,hR⟩ := hz.isCompact_insert_range.bddAbove_image
    ((continuous_abs.comp continuous_fst).add continuous_snd.norm).continuousOn
  have hwindow (i : ℕ) (y : Chart) : |(args n (z i,y)).1| ≤ R := by
    have h := hR (mem_image_of_mem _ (subset_insert _ _ (mem_range_self i)))
    calc
      _ ≤ |(z i).1| + |⟪n y,(z i).2⟫| := abs_sub _ _
      _ ≤ |(z i).1| + ‖(z i).2‖ := add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hnorm _)))
      _ ≤ _ := h
  let piece (j : ℤ) (i : ℕ) (y : Chart) := b y*(F.piece (modulate A (k i)) j (args n (z i,y))).re
  have hi (j : ℤ) (i : ℕ) : Integrable (piece j i) := by
    have h : Continuous (fun y => F.piece (modulate A (k i)) j (args n (z i,y))) :=
      ((F.smooth_piece (modulate_smooth ha (k i)) j).comp ((smooth_args hn).comp
        (contDiff_const.prodMk contDiff_id))).continuous
    exact (hb.continuous.mul (Complex.continuous_re.comp h)).integrable_of_hasCompactSupport hs.mul_right
  have he (i : ℕ) : (∫ y, b y*(F.signal (modulate A (k i)) (args n (z i,y))).re) =
      ∑ j ∈ F.window R, ∫ y, piece j i y := by
    rw [←integral_finsetSum _ (fun j _ => hi j i)]
    apply integral_congr_ae
    filter_upwards with y
    rw [F.signal_eq_window (F.modulate_active hA _) (hwindow i y),Complex.re_sum,Finset.mul_sum]
  simp_rw [he]
  have perterm (j : ℤ) : Tendsto (fun i => ∫ y, piece j i y) atTop (𝓝 0) := by
    let a (i : ℕ) (y : Chart) := F.piece A j (args n (z i,y))
    let g (i : ℕ) (y : Chart) := F.τ j (args n (z i,y))
    have R := real_piece F hc hn hg hD ha hA hb hs hpatch hp hw hr hrp hkp hk hkr j Complex.reCLM 0
    have I := real_piece F hc hn hg hD ha hA hb hs hpatch hp hw hr hrp hkp hk hkr j Complex.imCLM (Real.pi/2)
    simp only [heq] at R I
    have hh := R.add I
    rw [zero_add] at hh
    apply hh.congr
    intro i
    have hsm : ContDiff ℝ ∞ (fun y => args n (z i,y)) := (smooth_args hn).comp (contDiff_const.prodMk contDiff_id)
    have ca : Continuous (a i) := ((F.smooth_piece ha j).comp hsm).continuous
    have cg : Continuous (g i) := ((F.smooth_inv (F.center j)).comp hsm).continuous
    have integ (q : ℂ →L[ℝ] ℝ) (θ : ℝ) : Integrable (fun y => b y*q (a i y)*Real.cos (k i*g i y+θ)) :=
      ((hb.continuous.mul (q.continuous.comp ca)).mul
        (Real.continuous_cos.comp ((continuous_const.mul cg).add continuous_const))).integrable_of_hasCompactSupport
        hs.mul_right.mul_right
    rw [←integral_add (integ Complex.reCLM 0) (integ Complex.imCLM (Real.pi/2))]
    apply integral_congr_ae
    filter_upwards with y
    have hex : F.piece (modulate A (k i)) j (args n (z i,y)) =
        a i y*Complex.exp (((k i*g i y:ℝ):ℂ)*Complex.I) := by
      simp [a,g,PeriodicPhase.piece,modulate,mul_assoc]; ring_nf; simp
    change b y*(a i y).re*Real.cos (k i*g i y+0) +
      b y*(a i y).im*Real.cos (k i*g i y+Real.pi/2) = b y*_
    rw [hex,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_add_pi_div_two]
    simp; ring
  simpa using tendsto_finsetSum (F.window R) (fun j _ => perterm j)

set_option maxHeartbeats 800000 in
/-- Retarded phase slope in a displacement direction, defined everywhere by
real division. Its value is used only where the physical aperture is active. -/
def profilePhase (n : Chart → E) (t : ℝ) (w : E) (y : Chart) := -⟪n y,w⟫/F.D (t,y)

set_option maxHeartbeats 800000 in
private theorem core_piece {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀))
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hk : Tendsto k atTop atTop) {μ : ℝ} (hkr : Tendsto (fun i => k i*r i) atTop (𝓝 μ))
    (j : ℤ) (Q : ℂ →L[ℝ] ℝ) (θ : ℝ) :
    Tendsto (fun i => ∫ y, b y*Q (F.piece A j (ret (c := c) n (r i,p i,y)))*
      Real.cos (k i*(F.τ j (ret (c := c) n (r i,p i,y))-(p i).1)+θ))
      atTop (𝓝 (∫ y, b y*coeff F A j true Q (p₀.1,y)*Real.cos (μ*profilePhase F n p₀.1 p₀.2 y+θ))) := by
  let G := F.τ j ∘ ret (c := c) n
  have hG : ContDiff ℝ ∞ G := (F.smooth_inv (F.center j)).comp (ret_smooth hc hn)
  let J (z : ℝ × (ℝ × E) × Chart) := fderiv ℝ G z (1,0)
  have hJ : ContDiff ℝ ∞ J := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hd (s : ℝ) (p : ℝ × E) (y : Chart) : HasDerivAt (fun v => G (v,p,y)) (J (s,p,y)) s :=
    (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (p,y)))
  let B (z : (ℝ × (ℝ × E)) × Chart) := Q (F.piece A j (ret (c := c) n (z.1.1,z.1.2,z.2))) -
    coeff F A j false Q (z.1.2.1,z.2)
  have hB : Continuous B :=
    ((Q.continuous.comp (((F.smooth_piece ha j).comp (ret_smooth hc hn)).continuous)).comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).sub
      ((coeff_smooth F ha j false Q).continuous.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  have baseB (y : Chart) : B ((0,p₀),y) = coeff F A j true Q (p₀.1,y) := by
    simp [B,coeff,ret,base,hg]; ring
  let C (i : ℕ) (y : Chart) := Real.cos (k i*(G (r i,p i,y)-(p i).1)+θ)
  have hC (i : ℕ) : Continuous (C i) := Real.continuous_cos.comp
    ((continuous_const.mul ((slice hG _ _).continuous.sub continuous_const)).add continuous_const)
  have hw := hr.prodMk_nhds hp
  obtain ⟨M,hM⟩ := (hw.isCompact_insert_range.prod hs).bddAbove_image hB.abs.continuousOn
  have hcore : Tendsto (fun i => ∫ y, b y*B ((r i,p i),y)*C i y) atTop
      (𝓝 (∫ y, b y*coeff F A j true Q (p₀.1,y)*Real.cos (μ*profilePhase F n p₀.1 p₀.2 y+θ))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => |b y| * M)
    · intro i
      exact ((hb.continuous.mul (hB.comp (continuous_const.prodMk continuous_id))).mul (hC i)).aestronglyMeasurable
    · exact (hb.continuous.integrable_of_hasCompactSupport hs).abs.mul_const M
    · intro i
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      by_cases hy : y ∈ tsupport b
      · have he := hM (mem_image_of_mem _ (show ((r i,p i),y) ∈ (insert ((0:ℝ),p₀) (range (fun l => (r l,p l)))) ×ˢ tsupport b
          from ⟨subset_insert _ _ (mem_range_self i),hy⟩))
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (mul_le_mul_of_nonneg_left he (abs_nonneg _))
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · filter_upwards with y
      have hh := (hB.continuousAt (x := ((0,p₀),y))).tendsto.comp (hw.prodMk_nhds (tendsto_const_nhds (x := y)))
      simp only [baseB] at hh
      by_cases hy : coeff F A j true Q (p₀.1,y) = 0
      · rw [hy,mul_zero,zero_mul]
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero (fun _ => norm_nonneg _)
          (g := fun i => ‖b y*B ((r i,p i),y)‖) (fun i => ?_) (by simpa [hy] using (hh.const_mul (b y)).norm)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
      have hseq := ((coeff_smooth F ha j true Q).continuous.continuousAt (x := (p₀.1,y))).tendsto.comp
        (((continuous_fst.tendsto p₀).comp hp).prodMk_nhds (tendsto_const_nhds (x := y)))
      have hb₀ : ∀ᶠ i in atTop, G (0,p i,y) = (p i).1 := by
        filter_upwards [hseq.eventually_ne hy] with i hi
        simpa [G,ret,base,hg] using coeff_diag F hA hi
      have hjet : Tendsto (fun i => (G (r i,p i,y)-G (0,p i,y))/r i) atTop (𝓝 (J (0,p₀,y))) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [slope_uniform hJ.continuous hd hp hr hrp (isCompact_singleton (x := y)) (half_pos hε)] with i hi
        exact (hi y (mem_singleton y)).trans_lt (half_lt_self hε)
      have hphase := (hkr.mul hjet).add_const θ
      rw [show J (0,p₀,y) = profilePhase F n p₀.1 p₀.2 y from core_slope F hc hn hg hA hy] at hphase
      have hpoint : Tendsto (fun i => k i*(G (r i,p i,y)-(p i).1)+θ) atTop
          (𝓝 (μ*profilePhase F n p₀.1 p₀.2 y+θ)) := by
        apply hphase.congr'
        filter_upwards [hb₀] with i hi
        rw [hi]
        field_simp [(hrp i).ne']
      exact (hh.const_mul (b y)).mul (Real.continuous_cos.continuousAt.tendsto.comp hpoint)
  have hother := other F hc hn hg hD ha hA hb hs hpatch hp hr hkp hk j Q (fun i => θ-k i*(p i).1)
  have htotal := hcore.add hother
  rw [add_zero] at htotal
  apply htotal.congr
  intro i
  let c₁ (y : Chart) := Real.cos (k i*G (r i,p i,y)+(θ-k i*(p i).1))
  have he (y : Chart) : c₁ y = C i y := by unfold c₁ C; congr 1; ring
  have hi₁ : Integrable (fun y => b y*B ((r i,p i),y)*C i y) := ((hb.continuous.mul
    (hB.comp (continuous_const.prodMk continuous_id))).mul (hC i)).integrable_of_hasCompactSupport hs.mul_right.mul_right
  have hi₂ : Integrable (fun y => b y*coeff F A j false Q ((p i).1,y)*C i y) := ((hb.continuous.mul
    ((coeff_smooth F ha j false Q).continuous.comp (continuous_const.prodMk continuous_id))).mul (hC i)).integrable_of_hasCompactSupport hs.mul_right.mul_right
  change (∫ y, b y*B ((r i,p i),y)*C i y)+(∫ y, b y*coeff F A j false Q ((p i).1,y)*c₁ y) = _
  simp_rw [he]
  rw [←integral_add hi₁ hi₂]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [B,C,G,Function.comp_apply]
  ring

set_option maxHeartbeats 800000 in
private def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

set_option maxHeartbeats 800000 in
private lemma cis_add (u v : ℝ) : cis (u+v) = cis u * cis v := by
  simp [cis,add_mul,Complex.exp_add]

set_option maxHeartbeats 800000 in
private lemma re_cis (b t : ℝ) (a : ℂ) :
    b*a.re*Real.cos t + b*a.im*Real.cos (t+Real.pi/2) = b*(a*cis t).re := by
  rw [Real.cos_add_pi_div_two,Complex.mul_re,cis,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

set_option maxHeartbeats 800000 in
/-- After demodulating the actual signal, its whole chart integral on the
bounded core scale converges to the explicit retarded angular profile.
The arbitrary phase offset recovers both real and imaginary parts. -/
theorem core {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hunit : ∀ y, ‖n y‖ ≤ 1) (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫)
    (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀))
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hk : Tendsto k atTop atTop) {μ : ℝ} (hkr : Tendsto (fun i => k i*r i) atTop (𝓝 μ)) (θ : ℝ) :
    Tendsto (fun i => ∫ y, b y*((F.signal (modulate A (k i))
      (args n (((p i).1,c (p i).1+r i • (p i).2),y)))*
        Complex.exp (((θ-k i*(p i).1:ℝ):ℂ)*Complex.I)).re)
      atTop (𝓝 (∫ y, b y*(A (p₀.1,y)*Complex.exp (((μ*profilePhase F n p₀.1 p₀.2 y+θ:ℝ):ℂ)*Complex.I)).re)) := by
  let z (i : ℕ) : ℝ × E := ((p i).1,c (p i).1+r i • (p i).2)
  have ht := (continuous_fst.tendsto p₀).comp hp
  have hz : Tendsto z atTop (𝓝 (p₀.1,c p₀.1)) := by
    simpa [z] using ht.prodMk_nhds (((hc.continuous.tendsto p₀.1).comp ht).add
      (hr.smul ((continuous_snd.tendsto p₀).comp hp)))
  have heq (i : ℕ) (y : Chart) : ret (c := c) n (r i,p i,y) = args n (z i,y) := by
    simp [z,args,ret,inner_add_right,real_inner_smul_right,sub_sub]
  let K := insert (p₀.1,c p₀.1) (range z)
  obtain ⟨R,hR⟩ := hz.isCompact_insert_range.bddAbove_image
    ((continuous_abs.comp continuous_fst).add continuous_snd.norm).continuousOn
  have hwin (q : ℝ × E) (hq : q ∈ K) (y : Chart) : |(args n (q,y)).1| ≤ R := by
    calc
      _ ≤ |q.1|+|⟪n y,q.2⟫| := abs_sub _ _
      _ ≤ |q.1|+‖q.2‖ := add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hunit _)))
      _ ≤ _ := hR (mem_image_of_mem _ hq)
  let S := F.window R
  let a₀ (j : ℤ) (y : Chart) := (diagonalCut F.h (F.τ j (base F p₀.1 y)-p₀.1):ℂ)*F.piece A j (base F p₀.1 y)
  let H (y : Chart) := μ*profilePhase F n p₀.1 p₀.2 y+θ
  let δ (i : ℕ) := θ-k i*(p i).1
  let P (j : ℤ) (i : ℕ) (y : Chart) := b y*(F.piece (modulate A (k i)) j (args n (z i,y))*cis (δ i)).re
  let L (j : ℤ) (y : Chart) := b y*(a₀ j y*cis (H y)).re
  have harg (i : ℕ) : Continuous (fun y => args n (z i,y)) := (smooth_args hn).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hP (j : ℤ) (i : ℕ) : Integrable (P j i) := by
    have ca := (F.smooth_piece (modulate_smooth ha (k i)) j).continuous.comp (harg i)
    exact (hb.continuous.mul (Complex.continuous_re.comp (ca.mul continuous_const))).integrable_of_hasCompactSupport hs.mul_right
  have hH : Measurable H := ((measurable_const.mul (((hn.continuous.inner continuous_const).neg.measurable).div
    (F.smooth_D.continuous.comp (continuous_const.prodMk continuous_id)).measurable))).add measurable_const
  have limreal (j : ℤ) (Q : ℂ →L[ℝ] ℝ) (β : ℝ) :
      Integrable (fun y => b y*coeff F A j true Q (p₀.1,y)*Real.cos (H y+β)) := by
    exact ((hb.continuous.mul ((coeff_smooth F ha j true Q).continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hs.mul_right).mul_bdd
        ((Real.continuous_cos.measurable.comp (hH.add measurable_const)).aestronglyMeasurable)
        (ae_of_all _ (fun y => Real.abs_cos_le_one _))
  have lval (j : ℤ) (y : Chart) : b y*coeff F A j true Complex.reCLM (p₀.1,y)*Real.cos (H y+0)+
      b y*coeff F A j true Complex.imCLM (p₀.1,y)*Real.cos (H y+Real.pi/2) = L j y := by
    simpa [a₀,L,coeff,mul_assoc] using re_cis (b y) (H y) (a₀ j y)
  have hL (j : ℤ) : Integrable (L j) := ((limreal j Complex.reCLM 0).add
    (limreal j Complex.imCLM (Real.pi/2))).congr (ae_of_all _ (lval j))
  have perterm (j : ℤ) : Tendsto (fun i => ∫ y, P j i y) atTop (𝓝 (∫ y, L j y)) := by
    let τ (i : ℕ) (y : Chart) := F.τ j (args n (z i,y))
    let B (i : ℕ) (y : Chart) := F.piece A j (args n (z i,y))
    let h (i : ℕ) (y : Chart) := k i*(τ i y-(p i).1)+θ
    have he (i : ℕ) (y : Chart) : F.piece (modulate A (k i)) j (args n (z i,y))*cis (δ i) = B i y*cis (h i y) := by
      have hx : h i y = (k i*τ i y)+δ i := by dsimp [h,δ]; ring
      rw [hx,cis_add]
      simp [piece,modulate,B,τ,cis,mul_assoc]; ring_nf; simp
    have hh (Q : ℂ →L[ℝ] ℝ) (β : ℝ) : Tendsto (fun i => ∫ y, b y*Q (B i y)*Real.cos (h i y+β))
        atTop (𝓝 (∫ y, b y*coeff F A j true Q (p₀.1,y)*Real.cos (H y+β))) := by
      simpa only [B,h,H,τ,heq,add_assoc] using core_piece F hc hn hg hD ha hA hb hs hpatch hp hr hrp hkp hk hkr j Q (θ+β)
    have integ (i : ℕ) (Q : ℂ →L[ℝ] ℝ) (β : ℝ) : Integrable (fun y => b y*Q (B i y)*Real.cos (h i y+β)) := by
      have ca : Continuous (B i) := (F.smooth_piece ha j).continuous.comp (harg i)
      have cg : Continuous (τ i) := (F.smooth_inv (F.center j)).continuous.comp (harg i)
      exact ((hb.continuous.mul (Q.continuous.comp ca)).mul (Real.continuous_cos.comp
        (((continuous_const.mul (cg.sub continuous_const)).add continuous_const).add continuous_const))).integrable_of_hasCompactSupport
          hs.mul_right.mul_right
    have hsum := (hh Complex.reCLM 0).add (hh Complex.imCLM (Real.pi/2))
    rw [←integral_add (limreal j _ 0) (limreal j _ (Real.pi/2)),
      integral_congr_ae (ae_of_all _ (lval j))] at hsum
    apply hsum.congr
    intro i
    rw [←integral_add (integ i _ 0) (integ i _ (Real.pi/2))]
    apply integral_congr_ae
    filter_upwards with y
    calc
      _ = b y*(B i y*cis (h i y)).re := by simpa only [Complex.reCLM_apply,Complex.imCLM_apply,add_zero] using re_cis (b y) (h i y) (B i y)
      _ = _ := congrArg (fun u : ℂ => b y*u.re) (he i y).symm
  have full (y : Chart) : ∑ j ∈ S, a₀ j y = A (p₀.1,y) := by
    rw [←diagonal_density F hA p₀.1 y]
    symm
    apply tsum_eq_sum
    intro j hj
    have hz' : F.piece A j (base F p₀.1 y) = 0 := by
      by_contra hh
      apply hj
      apply F.piece_window hA _ hh
      simpa [base,hg,args] using hwin (p₀.1,c p₀.1) (mem_insert _ _) y
    change _*F.piece A j (base F p₀.1 y) = 0
    rw [hz',mul_zero]
  have limit : ∑ j ∈ S, ∫ y, L j y = ∫ y, b y*(A (p₀.1,y)*cis (H y)).re := by
    rw [←integral_finsetSum _ (fun j _ => hL j)]
    apply integral_congr_ae
    filter_upwards with y
    rw [←full y,Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
  change Tendsto _ atTop (𝓝 (∫ y, b y*(A (p₀.1,y)*cis (H y)).re))
  rw [←limit]
  apply (tendsto_finsetSum S (fun j _ => perterm j)).congr
  intro i
  rw [←integral_finsetSum _ (fun j _ => hP j i)]
  apply integral_congr_ae
  filter_upwards with y
  rw [F.signal_eq_window (F.modulate_active hA _) (hwin (z i) (subset_insert _ _ (mem_range_self i)) y),
    Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
  rfl

end KGSignalTransition
end



/-! The principal time derivative of the real-angular signal is another
pushforward of the same form. The lower-order remainder is uniform on compacts. -/
noncomputable section
namespace KGSignalDerivative
open KGSignal KGSignal.PeriodicPhase KGSignalLocalization KGSignalTransition KGOscillation Set Filter MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
variable (F : PeriodicPhase Chart)

set_option maxHeartbeats 800000 in
private def denom (z : ℝ × Chart) := buffer F.d (F.D z)

set_option maxHeartbeats 800000 in
private lemma denom_smooth : ContDiff ℝ ∞ (denom F) := by
  unfold denom buffer
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((F.smooth_D.sub contDiff_const).div_const F.d)).mul (F.smooth_D.sub contDiff_const))

set_option maxHeartbeats 800000 in
private lemma denom_pos (z : ℝ × Chart) : 0 < denom F z := by
  unfold denom buffer
  by_cases hs : F.D z ≤ F.d
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) F.dpos.le)]
    simpa using F.dpos
  · exact add_pos_of_pos_of_nonneg F.dpos (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

set_option maxHeartbeats 800000 in
private lemma denom_eq {z : ℝ × Chart} (he : 4*F.d ≤ F.D z) : denom F z = F.D z := by
  unfold denom buffer
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ F.dpos).mpr (by linarith [F.dpos]))]
  ring

set_option maxHeartbeats 800000 in
/-- Physical amplitude for the leading signal-time derivative divided by k. -/
def principal (A : ℝ × Chart → ℂ) (z : ℝ × Chart) := (Complex.I*A z)*((denom F z)⁻¹ : ℝ)

set_option maxHeartbeats 800000 in
theorem principal_smooth {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (principal F A) := by
  exact (contDiff_const.mul ha).mul (Complex.ofRealCLM.contDiff.comp ((denom_smooth F).inv (fun z => (denom_pos F z).ne')))

set_option maxHeartbeats 800000 in
theorem principal_active {A : ℝ × Chart → ℂ} (ha : F.Active A) : F.Active (principal F A) := by
  intro t p h
  apply ha t p
  intro he
  simp [principal,he] at h

set_option maxHeartbeats 800000 in
private def jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × Chart → V) (z : ℝ × Chart) := fderiv ℝ f z (1,0)

set_option maxHeartbeats 800000 in
private lemma jet_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × Chart → V} (hf : ContDiff ℝ ∞ f) (s : ℝ) (p : Chart) :
    HasDerivAt (fun v => f (v,p)) (jet f (s,p)) s :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))

set_option maxHeartbeats 800000 in
private lemma slope {A : ℝ × Chart → ℂ} (hA : F.Active A) {j : ℤ} {s : ℝ} {p : Chart}
    (h : F.piece A j (s,p) ≠ 0) : jet (F.τ j) (s,p) = (denom F (F.τ j (s,p),p))⁻¹ := by
  let u := F.τ j (s,p)
  have hm := (F.piece_match hA h).1
  have hh := mul_ne_zero_iff.mp h
  change (weight F.h (u-F.center j):ℂ) ≠ 0 ∧ A (u,p) ≠ 0 at hh
  have hd := focus_jet F hA hh.2 (by exact_mod_cast hh.1) 1
  change F.g (u,p) = s at hm
  rw [hm] at hd
  have q := ((jet_line (F.smooth_inv (F.center j)) (s+0) p).comp 0 ((hasDerivAt_id (0:ℝ)).const_add s))
  simp only [Function.comp_def,add_zero,mul_one] at q
  rw [denom_eq F (hA _ _ hh.2)]
  rw [←one_div]
  apply q.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards with v
  simp [PeriodicPhase.τ]

set_option maxHeartbeats 800000 in
private lemma deriv_piece {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    (j : ℤ) (k s : ℝ) (p : Chart) :
    deriv (fun v => F.piece (modulate A k) j (v,p)) s -
      (k:ℂ)*F.piece (modulate (principal F A) k) j (s,p) =
    jet (F.piece A j) (s,p)*Complex.exp (((k:ℂ)*Complex.I)*(F.τ j (s,p):ℂ)) := by
  let a := F.piece A j
  let g := F.τ j
  let z := (s,p)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (jet_line (F.smooth_inv (F.center j)) s p)
  have h := ((jet_line (F.smooth_piece ha j) s p).fun_mul ((hd.const_mul ((k:ℂ)*Complex.I)).cexp)).deriv
  have he : (fun v => F.piece (modulate A k) j (v,p)) = fun v =>
      a (v,p)*Complex.exp (((k:ℂ)*Complex.I)*(g (v,p):ℂ)) := by
    ext v; simp [a,g,piece,modulate,mul_assoc]
  change deriv (fun v => a (v,p)*Complex.exp (((k:ℂ)*Complex.I)*(g (v,p):ℂ))) s = _ at h
  rw [he,h]
  change jet a z*_ + a z*(_*((k:ℂ)*Complex.I*((jet g z:ℝ):ℂ))) - _ = _
  have hp : F.piece (modulate (principal F A) k) j z =
      (Complex.I*a z*((denom F (g z,p))⁻¹:ℝ))*Complex.exp (((k:ℂ)*Complex.I)*(g z:ℂ)) := by
    simp [a,g,z,piece,modulate,principal]; ring
  rw [hp]
  by_cases hne : a z = 0
  · simp only [hne,zero_mul,mul_zero,sub_zero,add_zero]
    rfl
  · rw [slope F hA hne]
    dsimp only [a,g,z,Function.comp_apply,PeriodicPhase.τ,Complex.ofRealCLM_apply]
    ring

set_option maxHeartbeats 800000 in
/-- On every compact time and direction set the unscaled derivative has a
uniformly bounded error after subtracting k times the principal signal. The
constant is independent of the real carrier, including its sign. -/
theorem derivative_remainder {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    {K : Set (ℝ × Chart)} (hK : IsCompact K) :
    ∃ C ≥ (0:ℝ), ∀ k : ℝ, ∀ z ∈ K,
      ‖deriv (fun v => F.signal (modulate A k) (v,z.2)) z.1 -
        (k:ℂ)*F.signal (modulate (principal F A) k) z‖ ≤ C := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_abs.comp continuous_fst).continuousOn
  let S := F.window (R+1)
  have hjet (j : ℤ) : Continuous (jet (F.piece A j)) :=
    (((F.smooth_piece ha j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  let M (z : ℝ × Chart) := ∑ j ∈ S, ‖jet (F.piece A j) z‖
  have hM : Continuous M := continuous_finsetSum _ (fun j _ => (hjet j).norm)
  obtain ⟨C,hC⟩ := hK.bddAbove_image hM.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun k z hz => ?_⟩
  have hsmall := hR (mem_image_of_mem _ hz)
  change |z.1| ≤ R at hsmall
  have hlt : |z.1| < R+1 := by linarith
  have hloc : (fun v => F.signal (modulate A k) (v,z.2)) =ᶠ[𝓝 z.1]
      fun v => ∑ j ∈ S, F.piece (modulate A k) j (v,z.2) :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const hlt).mono
      (fun _ h => F.signal_eq_window (F.modulate_active hA k) h.le)
  have hd (j : ℤ) (_ : j ∈ S) : DifferentiableAt ℝ (fun v => F.piece (modulate A k) j (v,z.2)) z.1 :=
    ((F.smooth_piece (modulate_smooth ha k) j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  rw [hloc.deriv_eq,deriv_fun_sum hd,
    F.signal_eq_window (F.modulate_active (principal_active F hA) k) hlt.le,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = M z := by
      apply Finset.sum_congr rfl
      intro j _
      rw [deriv_piece F ha hA j k z.1 z.2,norm_mul,Complex.norm_exp]
      simp
    _ ≤ _ := (hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)

section Spatial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
def wave (b : Test) (n : Chart → E) (U : ℝ × Chart → ℂ) (z : ℝ × E) :=
  ∫ y, b y*(U (args n (z,y))).re

set_option maxHeartbeats 800000 in
def directional (b : Test) (n : Chart → E) (U : ℝ × Chart → ℂ) (z : ℝ × E) (v : E) :=
  deriv (fun h : ℝ => wave b n U (z.1,z.2+h • v)) 0

set_option maxHeartbeats 800000 in
def density (b : Test) (n : Chart → E) (v : E) (y : Chart) := b y * (-⟪n y,v⟫)

set_option maxHeartbeats 800000 in
private lemma density_smooth {b : Test} (hb : ContDiff ℝ ∞ b) {n : Chart → E} (hn : ContDiff ℝ ∞ n) (v : E) :
    ContDiff ℝ ∞ (density b n v) := hb.mul ((hn.inner ℝ contDiff_const).neg)

set_option maxHeartbeats 800000 in
private lemma expression {U : ℝ × Chart → ℂ} (hU : ContDiff ℝ ∞ U) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    {b : Test} (hb : Continuous b) (hs : HasCompactSupport b) (z : ℝ × E) (v : E) :
    directional b n U z v = ∫ y, density b n v y*(jet U (args n (z,y))).re := by
  let e (q : ℝ × Chart) := (z.1-⟪n q.2,z.2+q.1 • v⟫,q.2)
  let G (q : ℝ × Chart) := (U (e q)).re
  have he : ContDiff ℝ ∞ e := (contDiff_const.sub ((hn.comp contDiff_snd).inner ℝ
    (contDiff_const.add (contDiff_fst.smul contDiff_const)))).prodMk contDiff_snd
  have hG : ContDiff ℝ ∞ G := Complex.reCLM.contDiff.comp (hU.comp he)
  change deriv (fun h => ∫ y, b y*G (h,y)) 0 = _
  rw [deriv_chart_integral hb hs hG]
  apply integral_congr_ae
  filter_upwards with y
  let s := (args n (z,y)).1
  let w := -⟪n y,v⟫
  have hlin : HasDerivAt (fun h : ℝ => s+h*w) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const w).const_add s)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (s+0*w) (jet_line hU (s+0*w) y)
  have h := hr.comp 0 hlin
  have heq : (fun h => G (h,y)) =
      ((Complex.reCLM ∘ fun u => U (u,y)) ∘ fun h => s+h*w) := by
    ext h
    simp [G,e,s,w,args,inner_add_right,real_inner_smul_right,sub_eq_add_neg,add_comm,add_left_comm]
  have hj := (jet_line hG 0 y).deriv
  rw [heq] at hj
  change b y * jet G (0,y) = _
  rw [←hj,h.deriv]
  simp [density,w,s,args,mul_assoc,mul_comm]

set_option maxHeartbeats 800000 in
/-- The comparison here is between the derivative of the actual angular
integral and another retarded angular integral; the implied constant is
independent of the carrier and uniform on each compact observation set. -/
theorem directional_remainder {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    {n : Chart → E} (hn : ContDiff ℝ ∞ n) {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (v : E) {K : Set (ℝ × E)} (hK : IsCompact K) :
    ∃ C ≥ (0:ℝ), ∀ k : ℝ, ∀ z ∈ K,
      |directional b n (F.signal (modulate A k)) z v -
        k*wave (density b n v) n (F.signal (modulate (principal F A) k)) z| ≤ C := by
  let d := density b n v
  have hd : Continuous d := (density_smooth hb hn v).continuous
  have hs' : HasCompactSupport d := hs.mul_right
  let L := (args n) '' (K ×ˢ tsupport d)
  have hL : IsCompact L := (hK.prod hs').image (smooth_args hn).continuous
  obtain ⟨C,hC,hbnd⟩ := derivative_remainder F ha hA hL
  refine ⟨(∫ y, |d y|)*C,mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hC,fun k z hz => ?_⟩
  let S := F.signal (modulate A k)
  let P := F.signal (modulate (principal F A) k)
  have hS : ContDiff ℝ ∞ S := F.smooth_signal (modulate_smooth ha k) (F.modulate_active hA k)
  have hP : ContDiff ℝ ∞ P := F.smooth_signal (modulate_smooth (principal_smooth F ha) k)
    (F.modulate_active (principal_active F hA) k)
  have harg : Continuous (fun y => args n (z,y)) := (smooth_args hn).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hjet : Continuous (jet S) := ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hi : Integrable (fun y => d y*(jet S (args n (z,y))).re) :=
    (hd.mul (Complex.continuous_re.comp (hjet.comp harg))).integrable_of_hasCompactSupport hs'.mul_right
  have hi' : Integrable (fun y => d y*(P (args n (z,y))).re) :=
    (hd.mul (Complex.continuous_re.comp (hP.continuous.comp harg))).integrable_of_hasCompactSupport hs'.mul_right
  rw [expression hS hn hb.continuous hs]
  change |(∫ y, d y*(jet S (args n (z,y))).re)-k*(∫ y, d y*(P (args n (z,y))).re)| ≤ _
  rw [←integral_const_mul,←integral_sub hi (hi'.const_mul k),←integral_mul_const]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub (hi'.const_mul k)).norm (((hd.abs.integrable_of_hasCompactSupport hs'.abs)).mul_const C)
  intro y
  let w := args n (z,y)
  by_cases hy : y ∈ tsupport d
  · have h := hbnd k w (mem_image_of_mem _ (show (z,y) ∈ K ×ˢ tsupport d from ⟨hz,hy⟩))
    rw [(jet_line hS w.1 w.2).deriv] at h
    have hh := (Complex.abs_re_le_norm (jet S w - (k:ℂ)*P w)).trans h
    simp [Complex.mul_re] at hh
    change ‖d y*(jet S w).re-k*(d y*(P w).re)‖ ≤ _
    rw [show d y*(jet S w).re-k*(d y*(P w).re) = d y*((jet S w).re-k*(P w).re) by ring]
    exact (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  · simp [image_eq_zero_of_notMem_tsupport hy]

set_option maxHeartbeats 800000 in
private lemma density_patch {b : Test} {n : Chart → E} (h : SpherePatch n {y | b y ≠ 0}) (v : E) :
    SpherePatch n {y | density b n v y ≠ 0} := by
  have hsub {y : Chart} (hy : density b n v y ≠ 0) := (mul_ne_zero_iff.mp hy).1
  exact ⟨fun y hy => h.diff y (hsub hy),fun y hy => h.unit y (hsub hy),h.inj.mono (fun _ hy => hsub hy),
    fun y hy => h.normal y (hsub hy)⟩

set_option maxHeartbeats 800000 in
private lemma scaled_error {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    {n : Chart → E} (hn : ContDiff ℝ ∞ n) {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (v : E) {z : ℕ → ℝ × E} {z₀ : ℝ × E} (hz : Tendsto z atTop (𝓝 z₀))
    {k : ℕ → ℝ} (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop)
    : Tendsto (fun i => directional b n (F.signal (modulate A (k i))) (z i) v/k i -
        wave (density b n v) n (F.signal (modulate (principal F A) (k i))) (z i)) atTop (𝓝 0) := by
  let Z (i : ℕ) := directional b n (F.signal (modulate A (k i))) (z i) v
  let W (i : ℕ) := wave (density b n v) n (F.signal (modulate (principal F A) (k i))) (z i)
  obtain ⟨C,_,hC⟩ := directional_remainder F ha hA hn hb hs v hz.isCompact_insert_range
  have he : Tendsto (fun i => Z i/k i-W i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun i => C/k i) _ (tendsto_const_nhds.div_atTop hk)
    intro i
    rw [Real.norm_eq_abs,show Z i/k i-W i=(Z i-k i*W i)/k i by field_simp [(hkp i).ne'],abs_div,abs_of_pos (hkp i)]
    exact div_le_div_of_nonneg_right (hC (k i) (z i) (subset_insert _ _ (mem_range_self i))) (hkp i).le
  exact he

set_option maxHeartbeats 800000 in
private lemma scaled_limit {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    {n : Chart → E} (hn : ContDiff ℝ ∞ n) {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (v : E) {z : ℕ → ℝ × E} {z₀ : ℝ × E} (hz : Tendsto z atTop (𝓝 z₀))
    {k : ℕ → ℝ} (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop)
    (hlim : Tendsto (fun i => wave (density b n v) n (F.signal (modulate (principal F A) (k i))) (z i))
        atTop (𝓝 0)) :
    Tendsto (fun i => directional b n (F.signal (modulate A (k i))) (z i) v/k i) atTop (𝓝 0) := by
  simpa only [sub_add_cancel,zero_add] using (scaled_error F ha hA hn hb hs v hz hkp hk).add hlim

set_option maxHeartbeats 800000 in
/-- Each fixed spatial directional derivative of the actual angular field
divided by k decays away from the simultaneous focus. -/
theorem off_track_scaled {n : Chart → E} (hn : ContDiff ℝ ∞ n) (hunit : ∀ y, ‖n y‖ ≤ 1)
    {c : ℝ → E} (hc : Differentiable ℝ c)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {z : ℕ → ℝ × E} {z₀ : ℝ × E} (hz : Tendsto z atTop (𝓝 z₀)) (hoff : z₀.2 ≠ c z₀.1)
    {k : ℕ → ℝ} (hkp : ∀ i, 0 < k i) (hk : Tendsto k atTop atTop) (v : E) :
    Tendsto (fun i => directional b n (F.signal (modulate A (k i))) (z i) v/k i) atTop (𝓝 0) := by
  apply scaled_limit F ha hA hn hb hs v hz hkp hk
  exact off_track F hn hunit hc hg hD (principal_smooth F ha) (principal_active F hA) (density_smooth hb hn v)
    hs.mul_right (density_patch hpatch v) hz hoff hkp hk

set_option maxHeartbeats 800000 in
/-- Each fixed spatial directional derivative divided by k also decays at
shrinking distances r with k*r tending to infinity. -/
theorem transition_scaled {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hunit : ∀ y, ‖n y‖ ≤ 1) (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫)
    (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀)) (hw : p₀.2 ≠ 0)
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hkr : Tendsto (fun i => k i*r i) atTop atTop) (v : E) :
    Tendsto (fun i => directional b n (F.signal (modulate A (k i)))
      ((p i).1,c (p i).1+r i • (p i).2) v/k i) atTop (𝓝 0) := by
  have ht := (continuous_fst.tendsto p₀).comp hp
  have hz : Tendsto (fun i => ((p i).1,c (p i).1+r i • (p i).2)) atTop (𝓝 (p₀.1,c p₀.1)) := by
    simpa using ht.prodMk_nhds (((hc.continuous.tendsto p₀.1).comp ht).add
      (hr.smul ((continuous_snd.tendsto p₀).comp hp)))
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono' (l := atTop) _ hkr
    filter_upwards [hr.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with i hi
    exact mul_le_of_le_one_right (hkp i).le hi.le
  apply scaled_limit F ha hA hn hb hs v hz hkp hk
  exact transition F hc hn hunit hg hD (principal_smooth F ha) (principal_active F hA) (density_smooth hb hn v)
    hs.mul_right (density_patch hpatch v) hp hw hr hrp hkp hkr

set_option maxHeartbeats 800000 in
/-- Real profile at a fixed carrier angle, time, and scaled displacement. -/
def profile (b : Test) (n : Chart → E) (A : ℝ × Chart → ℂ) (t : ℝ) (w : E) (μ θ : ℝ) :=
  ∫ y, b y*(A (t,y)*Complex.exp (((μ*profilePhase F n t w y+θ:ℝ):ℂ)*Complex.I)).re

set_option maxHeartbeats 800000 in
def rotating (b : Test) (n : Chart → E) (A : ℝ × Chart → ℂ) (t : ℝ) (w : E) (μ θ : ℝ) :=
  Real.cos θ*profile F b n A t w μ 0 + Real.sin θ*profile F b n A t w μ (Real.pi/2)

set_option maxHeartbeats 800000 in
private lemma recover (s : ℝ) (a : ℂ) :
    Real.cos s*(a*Complex.exp ((((0:ℝ)-s:ℝ):ℂ)*Complex.I)).re +
      Real.sin s*(a*Complex.exp (((Real.pi/2-s:ℝ):ℂ)*Complex.I)).re = a.re := by
  simp only [zero_sub,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Real.cos_neg,Real.sin_neg,Real.cos_sub,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  linear_combination a.re * Real.sin_sq_add_cos_sq s

set_option maxHeartbeats 800000 in
private lemma small {f g : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (hg : ∀ i, |g i| ≤ 1) :
    Tendsto (fun i => g i*f i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun i => ‖f i‖) _ (by simpa using h.norm)
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg i)

set_option maxHeartbeats 800000 in
/-- The real wave has its full rotating profile at bounded scaled
displacements, with no convergence assumption on the carrier angles. -/
theorem core_value {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hunit : ∀ y, ‖n y‖ ≤ 1) (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫)
    (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀))
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hk : Tendsto k atTop atTop) {μ : ℝ} (hkr : Tendsto (fun i => k i*r i) atTop (𝓝 μ)) :
    Tendsto (fun i => wave b n (F.signal (modulate A (k i))) ((p i).1,c (p i).1+r i • (p i).2) -
      rotating F b n A p₀.1 p₀.2 μ (k i*(p i).1)) atTop (𝓝 0) := by
  let z (i : ℕ) := ((p i).1,c (p i).1+r i • (p i).2)
  let κ (i : ℕ) := k i*(p i).1
  let U (i : ℕ) (y : Chart) := F.signal (modulate A (k i)) (args n (z i,y))
  let D (θ : ℝ) (i : ℕ) (y : Chart) := b y*(U i y*Complex.exp (((θ-κ i:ℝ):ℂ)*Complex.I)).re
  let P := profile F b n A p₀.1 p₀.2 μ
  have ht (θ : ℝ) : Tendsto (fun i => (∫ y, D θ i y)-P θ) atTop (𝓝 0) := by
    have h := core F hc hn hunit hg hD ha hA hb hs hpatch hp hr hrp hkp hk hkr θ
    exact (sub_self (P θ)) ▸ (h.sub_const (P θ))
  have hi (θ : ℝ) (i : ℕ) : Integrable (D θ i) := by
    have hu : Continuous (U i) := (F.smooth_signal (modulate_smooth ha _) (F.modulate_active hA _)).continuous.comp
      ((smooth_args hn).continuous.comp (continuous_const.prodMk continuous_id))
    exact (hb.continuous.mul (Complex.continuous_re.comp (hu.mul continuous_const))).integrable_of_hasCompactSupport hs.mul_right
  have he (i : ℕ) : Real.cos (κ i)*(∫ y, D 0 i y)+Real.sin (κ i)*(∫ y, D (Real.pi/2) i y) =
      wave b n (F.signal (modulate A (k i))) (z i) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((hi 0 i).const_mul _) ((hi (Real.pi/2) i).const_mul _)]
    apply integral_congr_ae
    filter_upwards with y
    have h := congrArg (fun x : ℝ => b y*x) (recover (κ i) (U i y))
    dsimp only [D]
    change _ = b y*(U i y).re
    linarith only [h]
  have hh := (small (ht 0) (fun i => Real.abs_cos_le_one (κ i))).add
    (small (ht (Real.pi/2)) (fun i => Real.abs_sin_le_one (κ i)))
  rw [zero_add] at hh
  apply hh.congr
  intro i
  change _ = wave b n (F.signal (modulate A (k i))) (z i) - (Real.cos (κ i)*P 0+Real.sin (κ i)*P (Real.pi/2))
  rw [←he]
  ring

set_option maxHeartbeats 800000 in
/-- The first scaled directional derivative at bounded core displacement
has its explicit rotating profile, including at zero displacement. -/
theorem core_scaled {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {n : Chart → E} (hn : ContDiff ℝ ∞ n)
    (hunit : ∀ y, ‖n y‖ ≤ 1) (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫)
    (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) {b : Test} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    {p : ℕ → ℝ × E} {p₀ : ℝ × E} (hp : Tendsto p atTop (𝓝 p₀))
    {r k : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ i, 0 < r i) (hkp : ∀ i, 0 < k i)
    (hk : Tendsto k atTop atTop) {μ : ℝ} (hkr : Tendsto (fun i => k i*r i) atTop (𝓝 μ)) (v : E) :
    Tendsto (fun i => directional b n (F.signal (modulate A (k i))) ((p i).1,c (p i).1+r i • (p i).2) v/k i -
      rotating F (density b n v) n (principal F A) p₀.1 p₀.2 μ (k i*(p i).1)) atTop (𝓝 0) := by
  have ht := (continuous_fst.tendsto p₀).comp hp
  have hz : Tendsto (fun i => ((p i).1,c (p i).1+r i • (p i).2)) atTop (𝓝 (p₀.1,c p₀.1)) := by
    simpa using ht.prodMk_nhds (((hc.continuous.tendsto p₀.1).comp ht).add
      (hr.smul ((continuous_snd.tendsto p₀).comp hp)))
  have h := (scaled_error F ha hA hn hb hs v hz hkp hk).add
    (core_value F hc hn hunit hg hD (principal_smooth F ha) (principal_active F hA) (density_smooth hb hn v)
      hs.mul_right (density_patch hpatch v) hp hr hrp hkp hk hkr)
  simpa only [sub_add_sub_cancel,zero_add] using h

end Spatial

end KGSignalDerivative
end



/-! Compactness glues both actual angular decay regimes into a uniform
estimate on the whole bounded spatial core outside a single scaled tube. -/
noncomputable section
namespace KGUniformTube
open KGSignal KGSignal.PeriodicPhase KGSignalLocalization KGSignalTransition KGSignalDerivative
open KGOscillation OMA.S_mo_495160 Set Metric Function Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxHeartbeats 1000000 in
private lemma glue {Y : Type*} [NormedAddCommGroup Y] (G : ℝ → ℝ × E3 → Y)
    {c : ℝ → E3} (hc : Continuous c) (K : Set (ℝ × E3)) (hK : IsCompact K)
    (off : ∀ {p : ℕ → ℝ × E3} {p₀ : ℝ × E3} {k : ℕ → ℝ}, Tendsto p atTop (𝓝 p₀) →
      p₀.2 ≠ c p₀.1 → (∀ i, 0 < k i) → Tendsto k atTop atTop → Tendsto (fun i => G (k i) (p i)) atTop (𝓝 0))
    (near : ∀ {p : ℕ → ℝ × E3} {p₀ : ℝ × E3} {r k : ℕ → ℝ}, Tendsto p atTop (𝓝 p₀) →
      p₀.2 ≠ 0 → Tendsto r atTop (𝓝 0) → (∀ i, 0 < r i) → (∀ i, 0 < k i) →
      Tendsto (fun i => k i*r i) atTop atTop →
        Tendsto (fun i => G (k i) ((p i).1,c (p i).1+r i • (p i).2)) atTop (𝓝 0))
    {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℝ, N+1 ≤ k → ∀ p ∈ K, N+1 ≤ k*dist p.2 (c p.1) → ‖G k p‖ < eps := by
  by_contra! h
  choose k hk p hp hdist hbad using h
  have hkp (i : ℕ) : 0 < k i := by linarith [hk i,Nat.cast_nonneg (α := ℝ) i]
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ k i by linarith [hk i])) tendsto_natCast_atTop_atTop
  obtain ⟨p₀,_,j,hj,hlim⟩ := hK.tendsto_subseq hp
  have bad (l : ℕ → ℕ) (h : Tendsto (fun i => G (k (l i)) (p (l i))) atTop (𝓝 0)) : False := by
    have hl := h.norm.eventually_lt_const (show ‖(0:Y)‖ < eps by simpa using he)
    obtain ⟨i,hi⟩ := hl.exists
    exact (not_lt_of_ge (hbad (l i))) hi
  by_cases hh : p₀.2 = c p₀.1
  · let r (i : ℕ) := dist (p (j i)).2 (c (p (j i)).1)
    have hr (i : ℕ) : 0 < r i := by
      by_contra! hzero
      have hz : r i = 0 := le_antisymm hzero dist_nonneg
      have hbound := hdist (j i)
      change (j i:ℝ)+1 ≤ k (j i)*r i at hbound
      rw [hz,mul_zero] at hbound
      linarith [Nat.cast_nonneg (α := ℝ) (j i)]
    have hr₀ : Tendsto r atTop (𝓝 0) := by
      have H := ((continuous_snd.tendsto _).comp hlim).dist (hc.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp hlim))
      simpa [r,Function.comp_def,hh] using H
    let w (i : ℕ) := (r i)⁻¹ • ((p (j i)).2-c (p (j i)).1)
    have hw (i : ℕ) : ‖w i‖ = 1 := by
      simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos (hr i),←dist_eq_norm,←show dist (p (j i)).2 (c (p (j i)).1) = r i from rfl,(hr i).ne',r]
    obtain ⟨w₀,hw₀,l,hl,hwl⟩ := (isCompact_sphere (0:E3) 1).tendsto_subseq
      (show ∀ i, w i ∈ sphere 0 1 from fun i => by simpa [mem_sphere,dist_zero_right] using hw i)
    have ht := ((continuous_fst.tendsto p₀).comp hlim).comp hl.tendsto_atTop
    have hparam := ht.prodMk_nhds hwl
    have hkr : Tendsto (fun i => k (j i)*r i) atTop atTop := by
      apply tendsto_atTop_mono (fun i => (show (j i:ℝ) ≤ k (j i)*r i by linarith [hdist (j i)]))
      exact tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop
    have hnear := near (p₀ := (p₀.1,w₀)) hparam (by intro hz; change w₀=0 at hz; simp [hz] at hw₀) (hr₀.comp hl.tendsto_atTop)
      (fun i => hr (l i)) (fun i => hkp (j (l i))) (hkr.comp hl.tendsto_atTop)
    apply bad (j ∘ l)
    apply hnear.congr
    intro i
    have hs : r (l i) • w (l i) = (p (j (l i))).2-c (p (j (l i))).1 := by simp [w,smul_smul,(hr _).ne']
    change G _ (_,c (p (j (l i))).1+r (l i) • w (l i)) = _
    rw [hs,add_sub_cancel]
    rfl
  · exact bad j (off hlim hh (fun i => hkp (j i)) (hk'.comp hj.tendsto_atTop))

set_option maxHeartbeats 1000000 in
/-- A field and one scaled spatial derivative are uniformly small off
one wavelength-sized tube, simultaneously throughout a prescribed
compact spacetime set as the frequency tends to infinity. -/
theorem angular_away (F : PeriodicPhase Chart) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    {n : Chart → E3} (hn : ContDiff ℝ ∞ n) (hunit : ∀ y, ‖n y‖ ≤ 1)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A)
    {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) (hpatch : SpherePatch n {y | b y ≠ 0})
    (v : E3) {K : Set (ℝ × E3)} (hK : IsCompact K) {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℝ, N+1 ≤ k → ∀ p ∈ K, N+1 ≤ k*dist p.2 (c p.1) →
      |wave b n (F.signal (modulate A k)) p| < eps ∧
      |directional b n (F.signal (modulate A k)) p v/k| < eps := by
  let G (k : ℝ) (p : ℝ × E3) := (wave b n (F.signal (modulate A k)) p,directional b n (F.signal (modulate A k)) p v/k)
  apply Exists.imp _ (glue G hc.continuous K hK ?_ ?_ he)
  · intro N h k hk p hp hh
    simpa [G,Prod.norm_def,Real.norm_eq_abs,max_lt_iff,abs_div] using h k hk p hp hh
  · intro p p₀ k hlim hoff hkp hk
    exact (off_track F hn hunit (hc.differentiable (by simp)) hg hD ha hA hb hs hpatch hlim hoff hkp hk).prodMk_nhds
      (off_track_scaled F hn hunit (hc.differentiable (by simp)) hg hD ha hA hb hs hpatch hlim hoff hkp hk v)
  · intro p p₀ r k hlim hw hr hrp hkp hk
    exact (transition F hc hn hunit hg hD ha hA hb hs hpatch hlim hw hr hrp hkp hk).prodMk_nhds
      (transition_scaled F hc hn hunit hg hD ha hA hb hs hpatch hlim hw hr hrp hkp hk v)

set_option maxHeartbeats 1000000 in
private lemma coeff_norm (L : E3 →L[ℝ] ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |L (KGCommonSpeed.axis i)| ≤ s) : ‖L‖ ≤ 3*s := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hsum : x = ∑ i : Fin 3, x i • KGCommonSpeed.axis i := by ext j; fin_cases j <;> simp [KGCommonSpeed.axis,Fin.sum_univ_three]
  calc
    ‖L x‖ = |∑ i : Fin 3, x i*L (KGCommonSpeed.axis i)| := by
      conv_lhs => rw [hsum,map_sum]
      simp [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 3, ‖x‖*s := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (abs_nonneg _) (norm_nonneg _)))
    _ = _ := by simp; ring

set_option maxHeartbeats 1000000 in
/-- Every real time and the full scaled spatial differential in operator
norm. The massless signal is the same periodic signal used in quadrature. -/
theorem period_away (F : PeriodicPhase Chart) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (hper : Periodic c F.T)
    {n : Chart → E3} (hn : ContDiff ℝ ∞ n) (hunit : ∀ y, ‖n y‖ ≤ 1)
    (hg : ∀ t y, F.g (t,y) = t-⟪n y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪n y,deriv c t⟫)
    {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (hp : ∀ t y, A (t+F.T,y) = A (t,y))
    (hT : F.T = period) {b : Test} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hpatch : SpherePatch n {y | b y ≠ 0}) (R : ℝ) {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℤ, N+1 ≤ (k:ℝ) → ∀ t x, ‖x‖ ≤ R → N+1 ≤ (k:ℝ)*dist x (c t) →
      let W := wave b n (F.signal (modulate A (k:ℝ)))
      |W (t,x)| ≤ eps ∧ ‖(k:ℝ)⁻¹ • KGAssembly.spatial W t x‖ ≤ eps := by
  classical
  let S := Icc (0:ℝ) F.T ×ˢ closedBall (0:E3) R
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  choose N hN using fun i : Fin 3 => angular_away F hc hn hunit hg hD ha hA hb hs hpatch
    (KGCommonSpeed.axis i) hS (show 0 < eps/3 by linarith)
  let L := ∑ i, N i
  have hnL (i : Fin 3) : (N i : ℝ) ≤ (L:ℝ) := by exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
  refine ⟨L,fun k hk t x hx hdist => ?_⟩
  let U := F.signal (modulate A (k:ℝ))
  let W := wave b n U
  have hwp (u : ℝ) (y : E3) : W (u+F.T,y) = W (u,y) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with q
    change b q*(U (u+F.T-⟪n q,y⟫,q)).re = _
    rw [show u+F.T-⟪n q,y⟫ = (u-⟪n q,y⟫)+F.T by ring]
    rw [show U ((u-⟪n q,y⟫)+F.T,q)=U (u-⟪n q,y⟫,q) from F.periodic_signal (F.modulate_period hp hT k) q _]
    rfl
  let P (u : ℝ) := (c u,fun y : E3 => W (u,y))
  have pp : Periodic P F.T := fun u => Prod.ext (hper u) (funext (hwp u))
  obtain ⟨u,hu,heq⟩ := pp.exists_mem_Ico₀ F.T_pos t
  have hct : c t = c u := congrArg Prod.fst heq
  have hwt : (fun y : E3 => W (t,y)) = fun y => W (u,y) := congrArg Prod.snd heq
  rw [hct] at hdist
  have good (i : Fin 3) := hN i (k:ℝ) (by linarith [hnL i]) (u,x)
    (show (u,x) ∈ S from ⟨⟨hu.1,hu.2.le⟩,by simpa using hx⟩) (by linarith [hnL i])
  change |W (t,x)| ≤ eps ∧ ‖(k:ℝ)⁻¹ • fderiv ℝ (fun y => W (t,y)) x‖ ≤ eps
  rw [show W (t,x)=W (u,x) from congrFun hwt x,hwt]
  refine ⟨by linarith [(good 0).1],?_⟩
  by_cases hd : DifferentiableAt ℝ (fun y => W (u,y)) x
  · apply (coeff_norm _ (show 0 ≤ eps/3 by linarith) ?_).trans (by linarith)
    intro i
    let v := KGCommonSpeed.axis i
    have he : directional b n U (u,x) v = fderiv ℝ (fun y => W (u,y)) x v := by
      have hline : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
      have hh := (show HasFDerivAt (fun y => W (u,y)) (fderiv ℝ (fun y => W (u,y)) x) (x+(0:ℝ) • v) by simpa using hd.hasFDerivAt).comp_hasDerivAt 0 hline
      exact hh.deriv
    have hh := (good i).2.le
    change |directional b n U (u,x) v/(k:ℝ)| ≤ _ at hh
    rw [he] at hh
    simpa [v,div_eq_inv_mul] using hh
  · simp [fderiv_zero_of_not_differentiableAt hd,he.le]

end KGUniformTube
end



/-! Identification of the actual rotating chart limit and the full-period
exterior estimate for exactly the constructed massive packets. -/
noncomputable section
namespace KGFramedCore
open KGAperture KGLevel KGCommonSpeed KGUniformTube KGChartChange KGMovingChart
open KGAssembly KGSignal KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGOscillation
open OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 800000 in
private abbrev Rot := E3 ≃ₗᵢ[ℝ] E3

set_option maxHeartbeats 800000 in
private lemma real_mul_re (s : ℝ) (z : ℂ) : ((s:ℂ)*z).re = s*z.re := by simp [Complex.mul_re]

set_option maxHeartbeats 800000 in
private lemma cis_add (a b : ℝ) : cis (a+b) = cis a*cis b := by simp [cis,add_mul,Complex.exp_add]
set_option maxHeartbeats 800000 in
private lemma cap_kernel (R : Rot) (hz : |R (axis 2) 2| < 1/2) {V : ℝ} (hv : 0 < V) (z : E3)
    (y : Chart) :
    (chartBump y:ℂ)*weight R (Complex.equivRealProdCLM.symm y)*cis (-⟪lab y,z⟫/(1-⟪lab y,V • R (axis 2)⟫)) =
    (chartBump y:ℂ)*weight R (Complex.equivRealProdCLM.symm y)*cis (phase V (R.symm z) (body R (Complex.equivRealProdCLM.symm y))) := by
  let p := Complex.equivRealProdCLM.symm y
  by_cases h : p ∈ region R
  · have hm := moving_cap R hz hv (le_of_lt h.2) (R.symm z)
    dsimp only at hm
    rw [recover_body R h.1.le,R.apply_symm_apply] at hm
    exact congrArg (fun x => (chartBump y:ℂ)*weight R p*cis x) hm.2.2.2
  · change (chartBump y:ℂ)*weight R p*_ = (chartBump y:ℂ)*weight R p*_
    simp [weight_off R h]

set_option maxHeartbeats 800000 in
private lemma kernel_integrable (R : Rot) (hz : |R (axis 2) 2| < 1/2) {V : ℝ} (hv : 0 < V) (z : E3) :
    Integrable (fun y : Chart => (chartBump y:ℂ)*weight R (Complex.equivRealProdCLM.symm y)*cis (-⟪lab y,z⟫/(1-⟪lab y,V • R (axis 2)⟫))) := by
  simp_rw [cap_kernel R hz hv]
  have hW : ContDiff ℝ ∞ (weight R) := by
    have h := weight_smooth (R := fun _ => R) (R.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
    have hpair : ContDiff ℝ ∞ (fun p : ℂ => ((0:ℝ),p)) := contDiff_const.prodMk contDiff_id
    exact h.comp (f := fun p : ℂ => ((0:ℝ),p)) hpair
  let q (y : Chart) := body R (Complex.equivRealProdCLM.symm y)
  have hq : Continuous q := (body_smooth R).continuous.comp Complex.equivRealProdCLM.symm.continuous
  have hden := (length_smooth.continuous.comp hq).add (continuous_const (y := V))
  have hph : Continuous (fun y => phase V (R.symm z) (q y)) := (continuous_const.sub
    (Complex.continuous_re.comp ((continuous_star.comp hq).mul continuous_const))).div hden (fun y => (add_pos (length_pos _) hv).ne')
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have b := Complex.continuous_ofReal.comp chartBump_smooth.continuous
  apply ((b.mul (hW.continuous.comp Complex.equivRealProdCLM.symm.continuous)).mul (hcis.comp hph)).integrable_of_hasCompactSupport
  exact ((chartBump_compact.comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)).mul_right).mul_right

set_option maxHeartbeats 800000 in
/-- Exact real angular limit, including the phase offset and the
background normalization in the signal sent to quadrature. -/
theorem shifted_profile (F : PeriodicPhase Chart) {c : ℝ → E3} {R : ℝ → Rot} (t : ℝ)
    (hz : |R t (axis 2) 2| < 1/2) {V : ℝ} (hv : 0 < V)
    (hD : ∀ y, F.D (t,y) = 1-⟪lab y,V • R t (axis 2)⟫) (m ell : ℝ) (z : E3) (θ : ℝ) :
    KGSignalDerivative.profile F chartBump lab (packetInput m ell c R) t z 1 θ =
      (KGModes.background m (t,c t)/ell)*scalar V (Circle.exp θ) ((R t).symm z) := by
  let s := KGModes.background m (t,c t)/ell
  let K (y : Chart) := (chartBump y:ℂ)*weight (R t) (Complex.equivRealProdCLM.symm y)*
    cis (-⟪lab y,z⟫/(1-⟪lab y,V • R t (axis 2)⟫))
  have hi : Integrable K := kernel_integrable (R t) hz hv z
  have hfoo : (∫ y, K y) = profile V ((R t).symm z) := physical_core (R t) hz hv z
  calc
    _ = ∫ y, (((s:ℂ)*cis θ)*K y).re := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [KGSignalTransition.profilePhase,hD,packetInput,one_mul]
      change chartBump y*((↑s*weight (R t) _)*cis (_+θ)).re = _
      rw [cis_add,←real_mul_re]
      apply congrArg Complex.re
      dsimp only [K]
      ring
    _ = (∫ y, ((s:ℂ)*cis θ)*K y).re := integral_re (hi.const_mul _)
    _ = _ := by rw [integral_const_mul,hfoo,mul_assoc,real_mul_re]; rfl

set_option maxHeartbeats 800000 in
/-- The profile returned by the checked core convergence theorem is
the genuine rotated common profile, for the same Jacobian packets. -/
theorem rotating_eq (F : PeriodicPhase Chart) {c : ℝ → E3} {R : ℝ → Rot} (t : ℝ)
    (hz : |R t (axis 2) 2| < 1/2) {V : ℝ} (hv : 0 < V)
    (hD : ∀ y, F.D (t,y) = 1-⟪lab y,V • R t (axis 2)⟫) (m ell : ℝ) (z : E3) (θ : ℝ) :
    KGSignalDerivative.rotating F chartBump lab (packetInput m ell c R) t z 1 θ =
      (KGModes.background m (t,c t)/ell)*scalar V (Circle.exp θ) ((R t).symm z) := by
  unfold KGSignalDerivative.rotating
  rw [shifted_profile F t hz hv hD,shifted_profile F t hz hv hD]
  simp [scalar,Circle.coe_exp,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

set_option maxHeartbeats 800000 in
/-- Along every convergent sequence of times and scaled displacements,
the actual field limit has the common carrier-rotating shape. -/
theorem core_value (F : PeriodicPhase Chart) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) {R : ℝ → Rot}
    (hr : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2)) (hz : ∀ t, |R t (axis 2) 2| < 1/2)
    {V : ℝ} (hv : 0 < V) (hs : ∀ t, deriv c t = V • R t (axis 2))
    (hg : ∀ t y, F.g (t,y) = t-⟪lab y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪lab y,deriv c t⟫)
    (m ell : ℝ) (ha : F.Active (packetInput m ell c R))
    {p : ℕ → ℝ × E3} {p₀ : ℝ × E3} (hp : Tendsto p atTop (𝓝 p₀))
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hkp : ∀ i, 0 < k i) :
    Tendsto (fun i => KGSignalDerivative.wave chartBump lab (F.signal (modulate (packetInput m ell c R) (k i)))
      ((p i).1,c (p i).1+(k i)⁻¹ • (p i).2) -
        (KGModes.background m (p₀.1,c p₀.1)/ell)*scalar V (Circle.exp (k i*(p i).1)) ((R p₀.1).symm p₀.2)) atTop (𝓝 0) := by
  have h := KGSignalDerivative.core_value F hc lab_smooth (fun y => (stereo_unit _).le) hg hD
    (packetInput_smooth m ell hc hr) ha chartBump_smooth chartBump_compact (lab_patch _) hp
    (tendsto_inv_atTop_zero.comp hk) (fun i => inv_pos.mpr (hkp i)) hkp hk
    (show Tendsto (fun i => k i*(k i)⁻¹) atTop (𝓝 1) by simp [mul_inv_cancel₀ (hkp _).ne'])
  simpa only [Function.comp_apply,rotating_eq F p₀.1 (hz _) hv (fun y => (hD _ y).trans (by rw [hs]))] using h

set_option maxHeartbeats 800000 in
/-- The global reference profile tends uniformly to zero at spatial
infinity, for every carrier phase. An auxiliary circular track reads
each fixed displacement at time zero in the core limit, while the
uniform tube estimate supplies a radius independent of displacement. -/
theorem reference_tail {V eps : ℝ} (hv : 0 < V) (he : 0 < eps) :
    ∃ M > (0:ℝ), ∀ a z, M ≤ ‖z‖ → |scalar V a z| ≤ eps := by
  let c (t : ℝ) := V • circle t
  let R (t : ℝ) := frame (tangent t)
  have hc : ContDiff ℝ ∞ c := smooth_circle.const_smul V
  have hp : Periodic c period := by intro t; simp [c,circle,period,KGFourierBand.period]
  have ht : ContDiff ℝ ∞ tangent := (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have htvert (t : ℝ) : |tangent t 2| < 1/2 := by rw [tangent_vertical]; norm_num
  have hR : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2) := by
    simpa [R,frame,Submodule.reflection_symm] using smooth_frame ht htvert
  have hRp : Periodic R period := by intro t; simp [R,tangent,period,KGFourierBand.period]
  have hn (t : ℝ) : R t (axis 2) = tangent t := frame_north (tangent_unit t) (htvert t)
  have hz (t : ℝ) : |R t (axis 2) 2| < 1/2 := by rw [hn]; exact htvert t
  have hs (t : ℝ) : deriv c t = V • R t (axis 2) := by
    rw [hn]; exact ((circle_jet t).const_smul V).deriv
  obtain ⟨F,hT,hg,hD,ha,_⟩ := jacobian_packet hc hp hR hRp hv hs 0 3 (by norm_num)
  have hbg : KGModes.background 0 (0,c 0)/3 = 1 := by simp [KGModes.background]
  let S := Icc (0:ℝ) 1 ×ˢ closedBall (c 0) 1
  obtain ⟨N,hN⟩ := angular_away F hc lab_smooth (fun y => (stereo_unit _).le) hg hD
    (packetInput_smooth 0 3 hc hR) ha chartBump_smooth chartBump_compact (lab_patch _) 0
    (show IsCompact S from isCompact_Icc.prod (isCompact_closedBall _ _)) he
  refine ⟨(N:ℝ)+1,by positivity,fun a z hnorm => ?_⟩
  let w := R 0 (spin a z)
  have hw : ‖w‖ = ‖z‖ := by simp [w,spin_norm]
  let k (i : ℕ) := (i:ℝ)+1
  have hkp (i : ℕ) : 0 < k i := by dsimp [k]; positivity
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ k i by dsimp [k]; linarith)) tendsto_natCast_atTop_atTop
  let x (i : ℕ) := c 0+(k i)⁻¹ • w
  have heq (i : ℕ) : dist (x i) (c 0) = (k i)⁻¹*‖w‖ := by
    simp [x,dist_eq_norm,norm_smul,abs_of_pos (hkp i)]
  have hdist (i : ℕ) : (N:ℝ)+1 ≤ k i*dist (x i) (c 0) := by
    rw [heq,←mul_assoc,mul_inv_cancel₀ (hkp i).ne',one_mul,hw]; exact hnorm
  have hlim := core_value F hc hR hz hv hs hg hD 0 3 ha (p := fun _ => ((0:ℝ),w)) tendsto_const_nhds hk hkp
  let W (i : ℕ) := KGSignalDerivative.wave chartBump lab (F.signal (modulate (packetInput 0 3 c R) (k i))) (0,x i)
  have heq' : scalar V 1 ((R 0).symm w) = scalar V a z := by simp [w,scalar,equivariant]
  have hl : Tendsto W atTop (𝓝 (scalar V a z)) := by
    have hd : Tendsto (fun i => W i-scalar V a z) atTop (𝓝 0) := by
      simpa only [mul_zero,Circle.exp_zero,hbg,one_mul,heq'] using hlim
    simpa using hd.add_const (scalar V a z)
  have ht₀ : Tendsto (fun i => dist (x i) (c 0)) atTop (𝓝 0) := by
    simp_rw [heq]
    simpa using (tendsto_inv_atTop_zero.comp hk).mul_const ‖w‖
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hl)
  filter_upwards [hk.eventually_ge_atTop ((N:ℝ)+1),ht₀.eventually_lt_const one_pos] with i hi hxi
  exact ((hN _ hi (0,x i) ⟨by norm_num,by exact hxi.le⟩ (hdist i)).1).le

set_option maxHeartbeats 800000 in
/-- A single strictly positive sign and derivative margin works at
all points of space, independently of any later choice of tube radius. -/
theorem global_band {V : ℝ} (hv : 0 < V) : ∃ ell > (0:ℝ), ∃ eta > (0:ℝ),
    ∀ (R : Rot) (a : Circle) (B : ℝ), 1 ≤ B →
      let P (z : E3) := (B/ell)*(ell+scalar V a (R z))
      (∀ z, |P z| ≤ 2*eta → 2*eta < ‖fderiv ℝ P z‖) ∧
      ∃ z : E3, ‖z‖ = 1 ∧ P z ≤ -(2*eta) ∧ 2*eta ≤ P 0 := by
  obtain ⟨ell,he,h⟩ := framed_band hv
  obtain ⟨M,_,ht⟩ := reference_tail hv (show 0 < ell/2 by linarith)
  let L := max 1 M
  obtain ⟨d,hd,hh⟩ := h L (le_max_left _ _)
  let eta := min d (1/8)
  have hη : 0 < eta := lt_min hd (by norm_num)
  have hηd : eta ≤ d := min_le_left _ _
  have hη8 : eta ≤ 1/8 := min_le_right _ _
  refine ⟨ell,he,eta,hη,fun R a B hB => ?_⟩
  obtain ⟨hr,z,hz,hn,hp⟩ := hh R a B hB
  constructor
  · intro w hw
    by_cases hy : ‖w‖ ≤ L
    · exact (show 2*eta ≤ 2*d by linarith).trans_lt (hr w hy (hw.trans (by linarith)))
    · have htail := (abs_le.mp (ht a (R w) (by simpa using (le_max_right 1 M).trans (le_of_not_ge hy)))).1
      change |(B/ell)*(ell+scalar V a (R w))| ≤ 2*eta at hw
      have hlow : 1/2 ≤ (B/ell)*(ell+scalar V a (R w)) := by
        have h₁ : ell/2 ≤ ell+scalar V a (R w) := by linarith
        have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg (by linarith : 0 ≤ B) he.le)
        have heq : (B/ell)*(ell/2) = B/2 := by field_simp
        linarith
      linarith [(abs_le.mp hw).2]
  · exact ⟨z,hz,hn.trans (by linarith),(show 2*eta ≤ 2*d by linarith).trans hp⟩

set_option maxHeartbeats 800000 in
/-- Differentiate the angular limit in the direction v. The buffered
denominator is positive everywhere and agrees with the physical one
where the amplitude is nonzero. -/
theorem profile_derivative (F : PeriodicPhase Chart) {n : Chart → E3} (hn : ContDiff ℝ ∞ n)
    {b : Test} (hb : Continuous b) (hcompact : HasCompactSupport b) {A : ℝ × Chart → ℂ}
    (ha : ContDiff ℝ ∞ A) (hA : F.Active A) (t : ℝ) (z v : E3) (θ : ℝ) :
    deriv (fun h : ℝ => KGSignalDerivative.profile F b n A t (z+h • v) 1 θ) 0 =
      KGSignalDerivative.profile F (KGSignalDerivative.density b n v) n (KGSignalDerivative.principal F A) t z 1 θ := by
  let d (y : Chart) := KGOscillation.buffer F.d (F.D (t,y))
  have hd₁ : ContDiff ℝ ∞ (fun y : Chart => F.D (t,y)) := F.smooth_D.comp (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ d := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((hd₁.sub contDiff_const).div_const F.d)).mul (hd₁.sub contDiff_const))
  have hpos (y : Chart) : 0 < d y := by
    by_cases h : F.D (t,y) ≤ F.d
    · simpa [d,KGOscillation.buffer,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) F.dpos.le)] using F.dpos
    · exact add_pos_of_pos_of_nonneg F.dpos (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  have heq (y : Chart) (h : A (t,y) ≠ 0) : d y = F.D (t,y) := by
    have h₁ := hA t y h
    unfold d KGOscillation.buffer
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ F.dpos).mpr (by linarith [F.dpos]))]
    ring
  let P (p : ℝ × Chart) := -⟪n p.2,z+p.1 • v⟫/d p.2+θ
  let G (p : ℝ × Chart) := (A (t,p.2)*cis (P p)).re
  have hP : ContDiff ℝ ∞ P := (((hn.comp contDiff_snd).inner ℝ (contDiff_const.add (contDiff_fst.smul contDiff_const))).neg.div
    (hd.comp contDiff_snd) (fun p => (hpos p.2).ne')).add contDiff_const
  have hcis : ContDiff ℝ ∞ cis := Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hG : ContDiff ℝ ∞ G := Complex.reCLM.contDiff.comp ((ha.comp (contDiff_const.prodMk contDiff_snd)).mul (hcis.comp hP))
  have hfun : (fun h : ℝ => KGSignalDerivative.profile F b n A t (z+h • v) 1 θ) =
      fun h => ∫ y, b y*G (h,y) := by
    funext h
    apply integral_congr_ae
    filter_upwards with y
    by_cases hzero : A (t,y) = 0
    · simp [G,hzero]
    · simp only [G,P,cis,heq y hzero,KGSignalTransition.profilePhase,one_mul]
  rw [hfun,deriv_chart_integral hb hcompact hG]
  apply integral_congr_ae
  filter_upwards with y
  let v₀ := -⟪n y,v⟫/d y
  have line : HasDerivAt (fun s : ℝ => P (s,y)) v₀ 0 := by
    have hh := (((hasDerivAt_id (0:ℝ)).mul_const ⟪n y,v⟫).const_add ⟪n y,z⟫).neg.div_const (d y)
    simpa [P,v₀,inner_add_right,real_inner_smul_right,mul_comm] using hh.add_const θ
  have hφ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 line).mul_const Complex.I
  have hval := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hφ.cexp.const_mul (A (t,y)))
  have hjet := (hG.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y))
  have hdj : fderiv ℝ G (0,y) (1,0) = (A (t,y)*(cis (P (0,y))*((v₀:ℂ)*Complex.I))).re :=
    hjet.unique hval
  change b y * fderiv ℝ G (0,y) (1,0) = _
  rw [hdj]
  change b y*Complex.re (_*(_*_)) = (b y*(-⟪n y,v⟫))*(((Complex.I*A (t,y))*(d y)⁻¹)*cis (1*KGSignalTransition.profilePhase F n t z y+θ)).re
  by_cases hzero : A (t,y) = 0
  · simp [hzero]
  · simp only [P,zero_smul,add_zero,one_mul,KGSignalTransition.profilePhase,heq y hzero,v₀]
    rw [mul_assoc (b y)]
    apply congrArg (fun s : ℝ => b y*s)
    rw [←real_mul_re]
    apply congrArg Complex.re
    push_cast
    simp only [div_eq_mul_inv]
    ring

set_option maxHeartbeats 800000 in
/-- The limiting scaled directional derivative is exactly the derivative
of the common rotating profile at every time and spatial point. -/
theorem core_scaled (F : PeriodicPhase Chart) {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) {R : ℝ → Rot}
    (hr : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R p.1).symm p.2)) (hz : ∀ t, |R t (axis 2) 2| < 1/2)
    {V : ℝ} (hv : 0 < V) (hs : ∀ t, deriv c t = V • R t (axis 2))
    (hg : ∀ t y, F.g (t,y) = t-⟪lab y,c t⟫) (hD : ∀ t y, F.D (t,y) = 1-⟪lab y,deriv c t⟫)
    (m ell : ℝ) (ha : F.Active (packetInput m ell c R))
    {p : ℕ → ℝ × E3} {p₀ : ℝ × E3} (hp : Tendsto p atTop (𝓝 p₀))
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hkp : ∀ i, 0 < k i) (v : E3) :
    let P (a : Circle) (z : E3) := (KGModes.background m (p₀.1,c p₀.1)/ell)*scalar V a ((R p₀.1).symm z)
    Tendsto (fun i => KGSignalDerivative.directional chartBump lab (F.signal (modulate (packetInput m ell c R) (k i)))
      ((p i).1,c (p i).1+(k i)⁻¹ • (p i).2) v/k i -
        fderiv ℝ (P (Circle.exp (k i*(p i).1))) p₀.2 v) atTop (𝓝 0) := by
  let S := KGModes.background m (p₀.1,c p₀.1)/ell
  let P (a : Circle) (z : E3) := S*scalar V a ((R p₀.1).symm z)
  have hP (a : Circle) : ContDiff ℝ ∞ (P a) := contDiff_const.mul ((scalar_smooth hv a).comp (R p₀.1).symm.toContinuousLinearEquiv.contDiff)
  have hlin : HasDerivAt (fun s : ℝ => p₀.2+s • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p₀.2
  let PF (θ s : ℝ) := KGSignalDerivative.profile F chartBump lab (packetInput m ell c R) p₀.1 (p₀.2+s • v) 1 θ
  have hden (y : Chart) := (hD p₀.1 y).trans (show 1-⟪lab y,deriv c p₀.1⟫ = 1-⟪lab y,V • R p₀.1 (axis 2)⟫ by rw [hs])
  have dh (θ : ℝ) : HasDerivAt (PF θ) (fderiv ℝ (P (Circle.exp θ)) p₀.2 v) 0 := by
    have he : PF θ = fun s => P (Circle.exp θ) (p₀.2+s • v) :=
      funext (fun s => shifted_profile F _ (hz _) hv hden m ell _ θ)
    rw [he]
    exact (show HasFDerivAt _ (fderiv ℝ (P (Circle.exp θ)) p₀.2) (p₀.2+(0:ℝ) • v) by simpa using (hP _).differentiable (by simp) p₀.2 |>.hasFDerivAt).comp_hasDerivAt 0 hlin
  have ider (θ : ℝ) : KGSignalDerivative.rotating F (KGSignalDerivative.density chartBump lab v) lab
      (KGSignalDerivative.principal F (packetInput m ell c R)) p₀.1 p₀.2 1 θ =
        fderiv ℝ (P (Circle.exp θ)) p₀.2 v := by
    have comb := ((dh 0).const_mul (Real.cos θ)).add ((dh (Real.pi/2)).const_mul (Real.sin θ))
    have he : (fun s => Real.cos θ*PF 0 s+Real.sin θ*PF (Real.pi/2) s) = fun s => P (Circle.exp θ) (p₀.2+s • v) :=
      funext (fun s => rotating_eq F _ (hz _) hv hden m ell _ θ)
    have hline := (hP (Circle.exp θ)).differentiable (by simp) p₀.2 |>.hasFDerivAt
    have hline' := (show HasFDerivAt (P (Circle.exp θ)) _ (p₀.2+(0:ℝ) • v) by simpa using hline).comp_hasDerivAt 0 hlin
    unfold KGSignalDerivative.rotating
    rw [←profile_derivative F lab_smooth chartBump_smooth.continuous chartBump_compact (packetInput_smooth m ell hc hr) ha,
      ←profile_derivative F lab_smooth chartBump_smooth.continuous chartBump_compact (packetInput_smooth m ell hc hr) ha]
    change Real.cos θ*deriv (PF 0) 0+Real.sin θ*deriv (PF (Real.pi/2)) 0 = _
    rw [(dh 0).deriv,(dh (Real.pi/2)).deriv]
    exact (comb.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)).unique hline'
  have hh := KGSignalDerivative.core_scaled F hc lab_smooth (fun y => (stereo_unit _).le) hg hD
    (packetInput_smooth m ell hc hr) ha chartBump_smooth chartBump_compact (lab_patch _) hp
    (tendsto_inv_atTop_zero.comp hk) (fun i => inv_pos.mpr (hkp i)) hkp hk
    (show Tendsto (fun i => k i*(k i)⁻¹) atTop (𝓝 1) by simp [mul_inv_cancel₀ (hkp _).ne']) v
  simpa only [Function.comp_apply,ider] using hh

end KGFramedCore
end



/-! Global estimates for the same finite massive packets as the moving
frame core profile. -/
noncomputable section
namespace KGMaterialFocus
open KGFramedCore KGAperture KGLevel KGCommonSpeed KGUniformTube KGChartChange KGMovingChart
open KGAssembly KGSignal KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGOscillation
open KGSignalDerivative OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
set_option maxHeartbeats 1000000 in
abbrev Rot := E3 ≃ₗᵢ[ℝ] E3

set_option maxHeartbeats 1000000 in
def W (F : PeriodicPhase Chart) (A : ℝ × Chart → ℂ) (k : ℝ) :=
  wave chartBump lab (F.signal (modulate A k))

set_option maxHeartbeats 1000000 in
/-- Uniform on the entire unbounded spacetime, independently of frequency. -/
theorem wave_bound (F : PeriodicPhase Chart) {A : ℝ × Chart → ℂ} (ha : ContDiff ℝ ∞ A)
    (hA : F.Active A) (hp : ∀ t y, A (t+F.T,y)=A (t,y)) (hT : F.T=period) :
    ∃ D ≥ (0:ℝ), ∀ (k : ℤ) t x, |W F A k (t,x)| ≤ D := by
  obtain ⟨C,hC,h⟩ := F.signal_jet_bound chartBump_compact ha hA hp hT 0
  let b (y : Chart) := ‖chartBump y‖*C
  have hb : Integrable b := (chartBump_smooth.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport chartBump_compact.norm.mul_right
  refine ⟨∫ y, b y,integral_nonneg (fun y => mul_nonneg (norm_nonneg _) hC),fun k t x => ?_⟩
  change ‖∫ y, chartBump y*(F.signal (modulate A k) (args lab ((t,x),y))).re‖ ≤ _
  apply norm_integral_le_of_norm_le hb
  filter_upwards with y
  by_cases hy : y ∈ tsupport chartBump
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (Complex.abs_re_le_norm _).trans
    simpa only [args,iteratedDeriv_zero,pow_zero,mul_one] using h k (args lab ((t,x),y)).1 y hy
  · simp [b,image_eq_zero_of_notMem_tsupport hy]

set_option maxHeartbeats 1000000 in
/-- A fixed-radius near region, linear transfer radius, and a polynomial
coefficient bound already suffice for a global exterior sign estimate. -/
theorem far_linear {m : ℝ} (hm : 0 < m) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ t x, (j:ℝ) < ‖x‖ → D*(j:ℝ)^5 < KGModes.background m (t,x) := by
  let a := m / Real.sqrt 3
  have ha : 0 < a := div_pos hm (by positivity)
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hp : Tendsto (fun j : ℕ => (a*(j:ℝ))^5*Real.exp (-(a*(j:ℝ)))) atTop (𝓝 0) := hlim
  have hh := (hp.const_mul (2*D/a^5)).eventually_lt_const (show (2*D/a^5)*0 < 1 by simp)
  filter_upwards [hh] with j hj t x hx
  change 2*D/a^5*((a*(j:ℝ))^5*Real.exp (-(a*(j:ℝ)))) < 1 at hj
  rw [mul_pow,Real.exp_neg,←div_eq_mul_inv] at hj
  have hpos := Real.exp_pos (a*(j:ℝ))
  have eq : 2*D/a^5*(a^5*(j:ℝ)^5/Real.exp (a*(j:ℝ))) = 2*D*(j:ℝ)^5/Real.exp (a*(j:ℝ)) := by field_simp
  rw [eq,div_lt_iff₀ hpos,one_mul] at hj
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ha.le)
  have hhbg := background_growth hm.le t x
  have he : a*‖x‖ = m*‖x‖/Real.sqrt 3 := by dsimp [a]; ring
  rw [he] at hExp
  linarith

set_option maxHeartbeats 1000000 in
/-- One actual framed signal, its finite massive approximants, and
uniform constants. These data are constructed for every material sample. -/
structure Ray (m V ell : ℝ) where
  c : ℝ → E3
  R : ℝ → Rot
  F : PeriodicPhase Chart
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c period
  inverseSmooth : ContDiff ℝ ∞ (fun z : ℝ × E3 => (R z.1).symm z.2)
  framePeriodic : Periodic R period
  slope : ∀ t, deriv c t = V • R t (axis 2)
  horizontal : ∀ t, |R t (axis 2) 2| < 1/2
  period_eq : F.T=period
  phase : ∀ t y, F.g (t,y)=t-⟪lab y,c t⟫
  denom : ∀ t y, F.D (t,y)=1-⟪lab y,deriv c t⟫
  active : F.Active (packetInput m ell c R)
  massBound : ℝ
  errorBound : ℝ
  mass_nonneg : 0 ≤ massBound
  error_nonneg : 0 ≤ errorBound
  packet : ∀ j : ℕ, 1 ≤ j → m ≤ ((j:ℝ)^2)^3 → ∀ rad : ℝ, ∃ Q : Packet m,
    amplitude Q ≤ massBound*(j:ℝ)^5 ∧ TimePeriodic Q.field ∧
    ∀ t x, ‖x‖ ≤ rad →
      let k := (j:ℝ)^8
      let U := W F (packetInput m ell c R) k
      ‖(U (t,x),k⁻¹ • spatial U t x)-(Q.field (t,x),k⁻¹ • spatial Q.field t x)‖ ≤ errorBound*(1+‖x‖)/j

set_option maxHeartbeats 1000000 in
/-- Construction from the material points and motion alone. The margin is
independent of track, all later radii, all times, and the positive background. -/
theorem material_rays {ι : Type*} [Fintype ι] (x : ι → E3) (hx : Injective x)
    {H : ℝ × E3 → E3} (hH : ContDiff ℝ ∞ H) (hi : ∀ t, Injective (fun y => H (t,y)))
    {ε m : ℝ} (he : 0 < ε) (hm : 0 ≤ m) :
    ∃ V > (0:ℝ), ∃ ell > (0:ℝ), ∃ η > (0:ℝ), ∃ f : ι → Ray m V ell,
      (∀ i t, t ∈ Icc (0:ℝ) 1 → dist ((f i).c t) (H (t,x i)) < ε) ∧
      (∃ d > (0:ℝ), ∀ t i j, i ≠ j → d ≤ dist ((f i).c t) ((f j).c t)) ∧
      ∀ (R : Rot) a B, 1 ≤ B →
        let P (z : E3) := (B/ell)*(ell+scalar V a (R z))
        (∀ z, |P z| ≤ 2*η → 2*η < ‖fderiv ℝ P z‖) ∧ ∃ z : E3, ‖z‖=1 ∧ P z ≤ -(2*η) ∧ 2*η ≤ P 0 := by
  classical
  obtain ⟨V,hV,c,R,hc,hclose,hsep,hr,hs⟩ := material_frames x hx hH hi he
  obtain ⟨ell,hell,η,hη,hband⟩ := global_band hV
  have hR (i : ι) : ContDiff ℝ ∞ (fun p : ℝ × E3 => (R i p.1).symm p.2) := by
    simpa only [(hs i _).2.2.1] using (hr i).2
  choose F hT hg hD ha B hB C hC hQ using fun i => jacobian_packet (hc i).1 (hc i).2
    (hR i) (hr i).1 hV (fun t => (hs i t).1) m ell hm
  let f (i : ι) : Ray m V ell := {
    c := c i, R := R i, F := F i, smooth := (hc i).1, periodic := (hc i).2,
    inverseSmooth := hR i, framePeriodic := (hr i).1, slope := fun t => (hs i t).1,
    horizontal := fun t => (hs i t).2.1, period_eq := hT i, phase := hg i, denom := hD i, active := ha i,
    massBound := B i, errorBound := C i, mass_nonneg := hB i, error_nonneg := hC i,
    packet := fun j hj hmj rad => by
      obtain ⟨Q,hq,ht,_,_,hd⟩ := hQ i j hj hmj rad
      exact ⟨Q,hq,ht,hd⟩ }
  exact ⟨V,hV,ell,hell,η,hη,f,hclose,hsep,hband⟩

variable {m V ell : ℝ}

set_option maxHeartbeats 1000000 in
lemma Ray.input_period (f : Ray m V ell) (t : ℝ) (y : Chart) :
    packetInput m ell f.c f.R (t+f.F.T,y) = packetInput m ell f.c f.R (t,y) := by
  simp [packetInput,f.period_eq,f.periodic t,f.framePeriodic t,KGModes.background]

set_option maxHeartbeats 1000000 in
/-- One uniform whole-spacetime bound on the actual massless chart wave. -/
theorem Ray.bounded (f : Ray m V ell) :
    ∃ D ≥ (0:ℝ), ∀ (k : ℤ) t x, |W f.F (packetInput m ell f.c f.R) k (t,x)| ≤ D :=
  wave_bound f.F (packetInput_smooth m ell f.smooth f.inverseSmooth) f.active f.input_period f.period_eq

set_option maxHeartbeats 1000000 in
/-- All real times and all spatial points of the fixed core outside a single
scaled tube, for the same signals as the finite massive approximation. -/
theorem Ray.away (f : Ray m V ell) (R : ℝ) {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℤ, N+1 ≤ (k:ℝ) → ∀ t x, ‖x‖ ≤ R → N+1 ≤ (k:ℝ)*dist x (f.c t) →
      let U := W f.F (packetInput m ell f.c f.R) k
      |U (t,x)| ≤ eps ∧ ‖(k:ℝ)⁻¹ • spatial U t x‖ ≤ eps :=
  period_away f.F f.smooth (by rw [f.period_eq]; exact f.periodic) lab_smooth (fun y => (stereo_unit _).le)
    f.phase f.denom (packetInput_smooth m ell f.smooth f.inverseSmooth) f.active f.input_period f.period_eq
    chartBump_smooth chartBump_compact (lab_patch _) R he

set_option maxHeartbeats 1000000 in
/-- The threshold for the middle region consumes only the global bound on
the massless chart, independently of the tube width and the carrier. -/
theorem middle_growth {m : ℝ} (hm : 0 < m) (G : ℝ) :
    ∃ R > (0:ℝ), ∀ t x, R ≤ ‖x‖ → G < KGModes.background m (t,x) := by
  let s := Real.sqrt 3
  have hs : 0 < s := by dsimp [s]; positivity
  let L := (2*|G|+1)*s/m
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,fun t x hx => ?_⟩
  have ha : 2*|G|+1 ≤ m*‖x‖/s := by
    rw [le_div_iff₀ hs]
    simpa [L,div_le_iff₀ hm,mul_comm m] using hx
  have hb := Real.add_one_le_exp (m*‖x‖/s)
  have hg := background_growth hm.le t x
  change Real.exp (m*‖x‖/s)/2 ≤ _ at hg
  linarith [le_abs_self G]

set_option maxHeartbeats 1000000 in
/-- For every sufficiently large common frequency, these *same* massive
packets have scaled C¹ off-tube control in the core and a strictly positive
assembled field on both exterior regions for every real time. The displayed
comparison on the core can still be used to analyze the inside of each tube. -/
theorem exterior {ι : Type*} [Fintype ι] (f : ι → Ray m V ell) (hm : 0 < m)
    {eps : ℝ} (he : 0 < eps) (minRadius : ℝ) :
    ∃ R ≥ minRadius, ∃ M ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop, ∃ Q : ι → Packet m,
      (∀ i, TimePeriodic (Q i).field) ∧
      (∃ mid : ι → ℝ, (∀ t x i, R < ‖x‖ → ‖x‖ ≤ (j:ℝ) → |(Q i).field (t,x)| ≤ mid i) ∧
        (∀ t x, R < ‖x‖ → ‖x‖ ≤ (j:ℝ) → ∑ i, mid i < KGModes.background m (t,x)) ∧
        ∀ t x, (j:ℝ) < ‖x‖ → ∑ i, amplitude (Q i) < KGModes.background m (t,x)) ∧
      (∀ t x i, ‖x‖ ≤ R → M < (j:ℝ)^8*dist x ((f i).c t) →
        |(Q i).field (t,x)| ≤ eps ∧ ‖((j:ℝ)^8)⁻¹ • spatial (Q i).field t x‖ ≤ eps) ∧
      ∀ t x i, ‖x‖ ≤ R →
        let k := (j:ℝ)^8
        let U := W (f i).F (packetInput m ell (f i).c (f i).R) k
        ‖(U (t,x),k⁻¹ • spatial U t x)-((Q i).field (t,x),k⁻¹ • spatial (Q i).field t x)‖ ≤
          (f i).errorBound*(1+‖x‖)/j := by
  classical
  choose D hD hbound using fun i => (f i).bounded
  let mid (i : ι) := D i+2*(f i).errorBound
  obtain ⟨L,hL,hbg⟩ := middle_growth hm (∑ i, mid i)
  let R := max L minRadius
  have hR : 0 < R := hL.trans_le (le_max_left _ _)
  choose N hN using fun i => (f i).away R (show 0 < eps/2 by linarith)
  let M := (∑ i, N i : ℕ)+1
  have hM (i : ι) : N i+1 ≤ M := Nat.succ_le_succ (Finset.single_le_sum (fun l _ => Nat.zero_le (N l)) (Finset.mem_univ i))
  let B := ∑ i, (f i).massBound
  let C := ∑ i, (f i).errorBound
  have hC (i : ι) : (f i).errorBound ≤ C := Finset.single_le_sum (fun l _ => (f l).error_nonneg) (Finset.mem_univ i)
  have hl₁ : Tendsto (fun j : ℕ => ((j:ℝ)^2)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hl₂ : Tendsto (fun j : ℕ => (j:ℝ)^8) atTop atTop :=
    (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hl₃ : Tendsto (fun j : ℕ => C*(1+R)/(j:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C*(1+R))
  refine ⟨R,le_max_right _ _,(M:ℝ),by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega),?_⟩
  filter_upwards [eventually_ge_atTop 1,hl₁.eventually_ge_atTop m,hl₂.eventually_ge_atTop (M:ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop R,hl₃.eventually_le_const (show 0 < eps/2 by linarith),
    far_linear hm B] with j hj hmj hjM hjR herr hfar
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjp : 0 < (j:ℝ) := by linarith
  choose Q hamp hper hd using fun i => (f i).packet j hj hmj j
  let k : ℝ := (j:ℝ)^8
  let K : ℤ := (j:ℤ)^8
  have hK : (K:ℝ)=k := by simp [K,k]
  let U (i : ι) := W (f i).F (packetInput m ell (f i).c (f i).R) k
  have cmp (i : ι) (t : ℝ) (x : E3) (hx : ‖x‖ ≤ (j:ℝ)) :
      |U i (t,x)-(Q i).field (t,x)| ≤ (f i).errorBound*(1+‖x‖)/j ∧
      ‖k⁻¹ • spatial (U i) t x-k⁻¹ • spatial (Q i).field t x‖ ≤ (f i).errorBound*(1+‖x‖)/j := by
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] using hd i t x hx
  refine ⟨Q,hper,?_,?_,fun t x i hx => hd i t x (hx.trans hjR)⟩
  · refine ⟨mid,?_,fun t x hx _ => hbg t x ((le_max_left L minRadius).trans hx.le),?_⟩
    · intro t x i _ hxy
      have hb := hbound i K t x
      rw [hK] at hb
      have hdiff := (cmp i t x hxy).1
      have hsmall : (f i).errorBound*(1+‖x‖)/j ≤ 2*(f i).errorBound := by
        rw [div_le_iff₀ hjp]
        nlinarith [mul_nonneg (f i).error_nonneg (show 0 ≤ 2*(j:ℝ)-(1+‖x‖) by linarith)]
      change |U i (t,x)| ≤ D i at hb
      dsimp [mid]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).2,(abs_le.mp hb).1],by linarith [(abs_le.mp hdiff).1,(abs_le.mp hb).2]⟩
    · intro t x hx
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hamp i)
      rw [←Finset.sum_mul] at hsum
      exact hsum.trans_lt (hfar t x hx)
  · intro t x i hx hdist
    have hNi : (N i:ℝ)+1 ≤ (M:ℝ) := by exact_mod_cast hM i
    have ha := hN i K (hK ▸ hNi.trans hjM) t x hx (hK ▸ hNi.trans hdist.le)
    dsimp only at ha
    rw [hK] at ha
    have hcmp := cmp i t x (hx.trans hjR)
    have hsmall : (f i).errorBound*(1+‖x‖)/j ≤ eps/2 :=
      (div_le_div_of_nonneg_right (mul_le_mul (hC i) (by linarith : 1+‖x‖ ≤ 1+R) (by positivity) (by exact (f i).error_nonneg.trans (hC i))) hjp.le).trans herr
    change |U i (t,x)| ≤ eps/2 ∧ ‖k⁻¹ • spatial (U i) t x‖ ≤ eps/2 at ha
    constructor
    · exact abs_le.mpr ⟨by linarith [(abs_le.mp hcmp.1).2,(abs_le.mp ha.1).1],by linarith [(abs_le.mp hcmp.1).1,(abs_le.mp ha.1).2]⟩
    · have hn := norm_sub_norm_le (k⁻¹ • spatial (Q i).field t x) (k⁻¹ • spatial (U i) t x)
      rw [norm_sub_rev] at hn
      linarith [ha.2,hcmp.2]

end KGMaterialFocus
end



/-! Uniform core estimates for all real times and bounded scaled displacements. -/
noncomputable section
namespace KGUniformCore
open KGFramedCore KGAperture KGLevel KGCommonSpeed KGChartChange KGMovingChart KGMaterialFocus
open KGAssembly KGSignal KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGOscillation
open KGSignalDerivative OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- The spatial derivative of the true angular integral exists; testing it
on a direction recovers the line derivative in the stationary phase limit. -/
theorem line_jet {U : ℝ × Chart → ℂ} (hU : ContDiff ℝ ∞ U) (t : ℝ) (x v : E3) :
    directional chartBump lab U (t,x) v = spatial (wave chartBump lab U) t x v := by
  let G (p : E3 × Chart) := (U (t-⟪lab p.2,p.1⟫,p.2)).re
  have hs : ContDiff ℝ ∞ G := Complex.reCLM.contDiff.comp (hU.comp
    ((contDiff_const.sub ((lab_smooth.comp contDiff_snd).inner ℝ contDiff_fst)).prodMk contDiff_snd))
  let dd (p : E3 × Chart) := (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E3 Chart)
  have hd : ContDiff ℝ ∞ dd := (hs.fderiv_right (by simp)).clm_comp contDiff_const
  let S := tsupport chartBump
  let B := closedBall x 1
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod chartBump_compact).bddAbove_image hd.continuous.norm.continuousOn
  have hg (z : E3) : Continuous (fun y => chartBump y • G (z,y)) :=
    chartBump_smooth.continuous.smul (hs.continuous.comp (continuous_const.prodMk continuous_id))
  have hg' (z : E3) : Continuous (fun y => chartBump y • dd (z,y)) :=
    chartBump_smooth.continuous.smul (hd.continuous.comp (continuous_const.prodMk continuous_id))
  have H := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z y => chartBump y • G (z,y)) (F' := fun z y => chartBump y • dd (z,y))
    (bound := fun y => ‖chartBump y‖*C) (s := B) (closedBall_mem_nhds x one_pos)
    (Eventually.of_forall (fun z => (hg z).aestronglyMeasurable))
    ((hg x).integrable_of_hasCompactSupport chartBump_compact.smul_right) (hg' x).aestronglyMeasurable
    (ae_of_all _ (fun y z hz => by
      rw [norm_smul]
      by_cases hy : y ∈ S
      · exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ (show (z,y) ∈ B ×ˢ S from ⟨hz,hy⟩))) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hy]))
    ((chartBump_smooth.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport chartBump_compact.norm.mul_right)
    (ae_of_all _ (fun y z _ => by
      have hpair : HasFDerivAt (fun w : E3 => (w,y)) (ContinuousLinearMap.inl ℝ E3 Chart) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
      exact ((hs.differentiable (by simp) (z,y)).hasFDerivAt.comp z hpair).const_smul (chartBump y)))
  have hw : DifferentiableAt ℝ (fun z => wave chartBump lab U (t,z)) x := H.differentiableAt
  have hline : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  exact ((show HasFDerivAt (fun z => wave chartBump lab U (t,z)) (spatial (wave chartBump lab U) t x) (x+(0:ℝ) • v) by simpa [spatial] using hw.hasFDerivAt).comp_hasDerivAt 0 hline).deriv

variable {m V ell : ℝ}
set_option maxHeartbeats 1000000 in
def shape (f : Ray m V ell) (a : ℂ) (t : ℝ) (z : E3) :=
  (KGModes.background m (t,f.c t)/ell)*(a*KGAperture.profile V ((f.R t).symm z)).re

set_option maxHeartbeats 1000000 in
lemma bg_smooth (m : ℝ) : ContDiff ℝ ∞ (KGModes.background m) := by
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ∞ (fun x : E3 => x i) := (PiLp.proj _ _ i : E3 →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (h.comp contDiff_snd)).cosh

set_option maxHeartbeats 1000000 in
private lemma shape_smooth (f : Ray m V ell) (hv : 0 < V) :
    ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × E3 => shape f p.1.1 p.1.2 p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × E3 => p.1.2) := contDiff_snd.comp contDiff_fst
  have ha : ContDiff ℝ ∞ (fun p : (ℂ × ℝ) × E3 => p.1.1) := contDiff_fst.comp contDiff_fst
  exact (((bg_smooth m).comp (ht.prodMk (f.smooth.comp ht))).div_const ell).mul
    (Complex.reCLM.contDiff.comp (ha.mul ((KGProfile.smooth hv).comp (f.inverseSmooth.comp (ht.prodMk contDiff_snd)))))

set_option maxHeartbeats 1000000 in
private lemma grad_continuous (f : Ray m V ell) (hv : 0 < V) :
    Continuous (fun p : (ℂ × ℝ) × E3 => fderiv ℝ (shape f p.1.1 p.1.2) p.2) := by
  let J (p : (ℂ × ℝ) × E3) := shape f p.1.1 p.1.2 p.2
  have hs := shape_smooth f hv
  have he (p : (ℂ × ℝ) × E3) : fderiv ℝ (shape f p.1.1 p.1.2) p.2 =
      (fderiv ℝ J p).comp (ContinuousLinearMap.inr ℝ (ℂ × ℝ) E3) := by
    have hpair : HasFDerivAt (fun z : E3 => (p.1,z)) (ContinuousLinearMap.inr ℝ (ℂ × ℝ) E3) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact ((hs.differentiable (by simp) p).hasFDerivAt.comp p.2 hpair).fderiv
  simp_rw [he]
  have hf : ContDiff ℝ ∞ (fderiv ℝ J) := hs.fderiv_right (by simp)
  exact (hf.clm_comp (contDiff_const (n := ∞))).continuous

set_option maxHeartbeats 1000000 in
/-- Compactness for a rapidly varying carrier on the circle. Only the
slow parameters are frozen in the sequential core estimates. -/
private lemma uniform {Y : Type*} [NormedAddCommGroup Y] (G : ℝ → ℝ × E3 → Y)
    (ref : (ℂ × ℝ) × E3 → Y) (hreg : Continuous ref) (K : Set (ℝ × E3)) (hK : IsCompact K)
    (hl : ∀ {p : ℕ → ℝ × E3} {p₀ : ℝ × E3} {k : ℕ → ℝ}, Tendsto p atTop (𝓝 p₀) →
      Tendsto k atTop atTop → (∀ i, 0 < k i) → Tendsto
      (fun i => G (k i) (p i)-ref (((Circle.exp (k i*(p i).1):ℂ),p₀.1),p₀.2)) atTop (𝓝 0))
    {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℝ, N+1 ≤ k → ∀ p ∈ K,
      ‖G k p-ref (((Circle.exp (k*p.1):ℂ),p.1),p.2)‖ ≤ eps := by
  by_contra! hh
  choose k hk p hp hbad using hh
  have hkp (i : ℕ) : 0 < k i := by linarith [hk i,Nat.cast_nonneg (α := ℝ) i]
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ k i by linarith [hk i])) tendsto_natCast_atTop_atTop
  let a (i : ℕ) := Circle.exp (k i*(p i).1)
  obtain ⟨p₀,_,s,hs,hp₀⟩ := hK.tendsto_subseq hp
  obtain ⟨a₀,_,l,hl',ha₀⟩ := (isCompact_univ (X := Circle)).tendsto_subseq (fun i => mem_univ (a (s i)))
  let u := s ∘ l
  have hpu : Tendsto (p ∘ u) atTop (𝓝 p₀) := hp₀.comp hl'.tendsto_atTop
  have hku : Tendsto (k ∘ u) atTop atTop := hk'.comp (hs.comp hl').tendsto_atTop
  have ha : Tendsto (fun i => (a (u i):ℂ)) atTop (𝓝 (a₀:ℂ)) := continuous_subtype_val.continuousAt.tendsto.comp ha₀
  have h₁ := hreg.continuousAt.tendsto.comp ((ha.prodMk_nhds (tendsto_const_nhds (x := p₀.1))).prodMk_nhds (tendsto_const_nhds (x := p₀.2)))
  have h₂ := hreg.continuousAt.tendsto.comp ((ha.prodMk_nhds ((continuous_fst.tendsto _).comp hpu)).prodMk_nhds ((continuous_snd.tendsto _).comp hpu))
  have h₃ := (hl hpu hku (fun i => hkp _)).add (h₁.sub h₂)
  have hz : Tendsto (fun i => G (k (u i)) (p (u i))-ref (((a (u i):ℂ),(p (u i)).1),(p (u i)).2)) atTop (𝓝 0) := by
    simpa [Function.comp_def,a,sub_add_sub_cancel] using h₃
  obtain ⟨i,hi⟩ := (hz.norm.eventually_le_const (show ‖(0:Y)‖ < eps by simpa using he)).exists
  exact (not_le_of_gt (hbad (u i))) hi

set_option maxHeartbeats 1000000 in
private lemma coeff_norm (L : E3 →L[ℝ] ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |L (axis i)| ≤ s) : ‖L‖ ≤ 3*s := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hsum : x = ∑ i : Fin 3, x i • axis i := by ext j; fin_cases j <;> simp [axis,Fin.sum_univ_three]
  calc
    ‖L x‖ = |∑ i : Fin 3, x i*L (axis i)| := by
      conv_lhs => rw [hsum,map_sum]
      simp [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 3, ‖x‖*s := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (abs_nonneg _) (norm_nonneg _)))
    _ = _ := by simp; ring

set_option maxHeartbeats 1000000 in
/-- Uniform convergence in scaled spatial C¹ on every core ball. The
time variable ranges over the complete real line. -/
theorem core (f : Ray m V ell) (hv : 0 < V) (M : ℝ) {eps : ℝ} (he : 0 < eps) :
    ∃ N : ℕ, ∀ k : ℤ, N+1 ≤ (k:ℝ) → ∀ t z, ‖z‖ ≤ M →
      let r := (k:ℝ)⁻¹
      let U := W f.F (packetInput m ell f.c f.R) k
      let P := shape f (Circle.exp ((k:ℝ)*t)) t
      |U (t,f.c t+r • z)-P z| ≤ eps ∧
      ‖r • spatial U t (f.c t+r • z)-fderiv ℝ P z‖ ≤ eps := by
  let A := packetInput m ell f.c f.R
  let U (k : ℝ) := W f.F A k
  let K := Icc (0:ℝ) period ×ˢ closedBall (0:E3) M
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let X (k : ℝ) (p : ℝ × E3) := (p.1,f.c p.1+k⁻¹ • p.2)
  let E (p : (ℂ × ℝ) × E3) := shape f p.1.1 p.1.2 p.2
  let G (p : (ℂ × ℝ) × E3) := fderiv ℝ (shape f p.1.1 p.1.2) p.2
  obtain ⟨N₀,h₀⟩ := uniform (fun k p => U k (X k p)) E (shape_smooth f hv).continuous K hK
    (fun hp hk hkp => core_value f.F f.smooth f.inverseSmooth f.horizontal hv f.slope f.phase f.denom m ell f.active hp hk hkp) he
  have jets (i : Fin 3) := uniform (fun k p => directional chartBump lab (f.F.signal (modulate A k)) (X k p) (axis i)/k)
    (fun p => G p (axis i)) ((grad_continuous f hv).clm_apply continuous_const) K hK
    (fun hp hk hkp => core_scaled f.F f.smooth f.inverseSmooth f.horizontal hv f.slope f.phase f.denom m ell f.active hp hk hkp (axis i))
    (show 0 < eps/3 by linarith)
  choose N hN using jets
  let L := N₀+∑ i, N i
  have hNi (i : Fin 3) : N i ≤ L := (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  refine ⟨L,fun k hk t z hz => ?_⟩
  have hu (u : ℝ) (y : E3) : U k (u+period,y) = U k (u,y) := by
    apply integral_congr_ae
    filter_upwards with q
    change chartBump q*(f.F.signal (modulate A k) (u+period-⟪lab q,y⟫,q)).re = _
    rw [show u+period-⟪lab q,y⟫=(u-⟪lab q,y⟫)+f.F.T by rw [f.period_eq]; ring]
    rw [show f.F.signal (modulate A (k:ℝ)) ((u-⟪lab q,y⟫)+f.F.T,q)=f.F.signal (modulate A (k:ℝ)) (u-⟪lab q,y⟫,q) from f.F.periodic_signal (f.F.modulate_period f.input_period f.period_eq k) q _]
    rfl
  let data (s : ℝ) := (f.c s,f.R s,Circle.exp ((k:ℝ)*s),fun y : E3 => U k (s,y))
  have hdata : Periodic data period := by
    intro t
    dsimp only [data]
    rw [f.periodic t,f.framePeriodic t,mul_add,Circle.exp_add,(show Circle.exp ((k:ℝ)*period)=1 from Circle.exp_int_mul_two_pi k),mul_one]
    rw [funext (hu t)]
  obtain ⟨u,ht,heq⟩ := hdata.exists_mem_Ico₀ (show 0 < period by dsimp [period,KGFourierBand.period]; positivity) t
  have hc : f.c t = f.c u := congrArg Prod.fst heq
  have hR : f.R t = f.R u := congrArg (fun d => d.2.1) heq
  have ha : Circle.exp ((k:ℝ)*t)=Circle.exp ((k:ℝ)*u) := congrArg (fun d => d.2.2.1) heq
  have hw : (fun y => U k (t,y)) = fun y => U k (u,y) := congrArg (fun d => d.2.2.2) heq
  have he : shape f (Circle.exp ((k:ℝ)*t)) t = shape f (Circle.exp ((k:ℝ)*u)) u := by
    funext v; simp only [shape,KGModes.background,ha,hR,hc]
  have hproj : (u,z) ∈ K := ⟨⟨ht.1,ht.2.le⟩,by simpa using hz⟩
  have hjval := h₀ (k:ℝ) (le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right N₀ (∑ i, N i))) hk) (u,z) hproj
  change |U k (t,f.c t+_ • z)-shape f _ t z| ≤ _ ∧ ‖(k:ℝ)⁻¹ • fderiv ℝ (fun y => U k (t,y)) _-fderiv ℝ (shape f _ t) z‖ ≤ _
  rw [he,hc,hw,show U k (t,f.c u+(k:ℝ)⁻¹ • z)=U k (u,f.c u+(k:ℝ)⁻¹ • z) from congrFun hw _]
  refine ⟨hjval,(coeff_norm _ (by linarith : 0 ≤ eps/3) ?_).trans (by linarith)⟩
  intro i
  have hj := hN i (k:ℝ) (le_trans (by exact_mod_cast Nat.succ_le_succ (hNi i)) hk) (u,z) hproj
  have hs := f.F.smooth_signal (modulate_smooth (packetInput_smooth m ell f.smooth f.inverseSmooth) (k:ℝ)) (f.F.modulate_active f.active _)
  dsimp only [X,G] at hj
  rw [line_jet hs] at hj
  simpa only [U,W,A,spatial,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul,Real.norm_eq_abs] using hj

set_option maxHeartbeats 1000000 in
/-- On a fixed bounded set, adding back the background changes the
wavelength-scaled spatial jet by a uniformly vanishing amount. -/
theorem background_freeze (m R M : ℝ) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ j : ℕ in atTop, ∀ t q z, ‖q‖ ≤ R → ‖z‖ ≤ M →
      let r := ((j:ℝ)^8)⁻¹
      |KGModes.background m (t,q+r • z)-KGModes.background m (t,q)| ≤ eps ∧
      ‖r • spatial (KGModes.background m) t (q+r • z)‖ ≤ eps := by
  let b (y : E3) := KGModes.background m (0,y)
  have hb : ContDiff ℝ ∞ b := (bg_smooth m).comp (contDiff_const.prodMk contDiff_id)
  let K := closedBall (0:E3) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨u,hu,hd⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hb.continuous.continuousOn) eps he
  have hgrad : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  obtain ⟨C,hC⟩ := hK.bddAbove_image hgrad.continuous.norm.continuousOn
  let r (j : ℕ) := ((j:ℝ)^8)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hM : Tendsto (fun j => r j*M) atTop (𝓝 0) := by simpa using hr.mul_const M
  have hh : Tendsto (fun j => r j*C) atTop (𝓝 0) := by simpa using hr.mul_const C
  filter_upwards [hM.eventually_lt_const (lt_min one_pos hu),hh.eventually_le_const he] with j hj hJ t q z hq hz
  have hrp : 0 ≤ r j := by dsimp [r]; positivity
  have hs : ‖r j • z‖ ≤ r j*M := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hrp]; exact mul_le_mul_of_nonneg_left hz hrp
  have hqK : q ∈ K := by change dist q 0 ≤ R+1; rw [dist_zero_right]; linarith
  have hqx : q+r j • z ∈ K := by
    change dist _ 0 ≤ R+1
    rw [dist_zero_right]
    linarith [norm_add_le q (r j • z),hj.trans_le (min_le_left _ _)]
  have hdist : dist (q+r j • z) q < u := by simpa [dist_eq_norm] using hs.trans_lt (hj.trans_le (min_le_right _ _))
  have hx := (hd _ hqx _ hqK hdist).le
  change |b (q+r j • z)-b q| ≤ eps ∧ ‖r j • fderiv ℝ b (q+r j • z)‖ ≤ eps
  refine ⟨hx,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hrp]
  exact (mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hqx)) hrp).trans hJ

set_option maxHeartbeats 1000000 in
theorem centers_bounded {ι : Type*} [Fintype ι] (f : ι → Ray m V ell) :
    ∃ D ≥ (0:ℝ), ∀ t i, ‖(f i).c t‖ ≤ D := by
  classical
  choose D hD using fun i => (isCompact_Icc (a := (0:ℝ)) (b := period)).bddAbove_image (f i).smooth.continuous.norm.continuousOn
  refine ⟨∑ i, |D i|,Finset.sum_nonneg (fun i _ => abs_nonneg _),fun t i => ?_⟩
  obtain ⟨u,hu,heq⟩ := (f i).periodic.exists_mem_Ico₀ (show 0 < period by dsimp [period,KGFourierBand.period]; positivity) t
  rw [heq]
  exact ((hD i (mem_image_of_mem _ ⟨hu.1,hu.2.le⟩)).trans (le_abs_self _)).trans (Finset.single_le_sum (fun l _ => abs_nonneg (D l)) (Finset.mem_univ i))

end KGUniformCore
end



/-! Assembly of the finite samples and proof of the catalog target. -/
noncomputable section
namespace KGSolution
open KGFramedCore KGAperture KGLevel KGCommonSpeed KGChartChange KGMovingChart KGMaterialFocus KGUniformCore
open KGAssembly KGSignal KGSignal.PeriodicPhase KGSignalPackets KGSignalLocalization KGOscillation
open KGSignalDerivative OMA.S_mo_495160 Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace

set_option maxHeartbeats 1500000 in
private lemma bg_one (m t : ℝ) (x : E3) : 1 ≤ KGModes.background m (t,x) := by
  unfold KGModes.background
  rw [Fin.sum_univ_three]
  linarith [Real.one_le_cosh (m*x 0),Real.one_le_cosh (m*x 1),Real.one_le_cosh (m*x 2)]

set_option maxHeartbeats 1500000 in
/-- The estimates are produced by the massive finite angular packets for
every finite material sample and every positive tracking tolerance. -/
theorem packetEstimates : PacketEstimates := by
  classical
  intro m hm T hT _ H hH hd δ hδ
  let := hT.fintype
  let n := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin T).symm
  let x (i : Fin n) := (e i).val
  have hx : Injective x := Subtype.val_injective.comp e.injective
  have hinj (t : ℝ) : Injective (fun y => H (t,y)) := (hd t).choose_spec.2.2.1.injective
  obtain ⟨V,hV,ell,hell,η₀,hη₀,f,hclose,⟨d,hd,hsep⟩,hband⟩ := material_rays x hx (hH.of_le le_top) hinj
    (show 0 < δ/2 by linarith) hm.le
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ one_pos
  have hη' : η ≤ η₀ := min_le_left _ _
  let eps := η/((n:ℝ)+1)
  have hp : 0 < eps := div_pos hη (by positivity)
  have hsum : (∑ _ : Fin n, eps) < η := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,eps]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    nlinarith
  obtain ⟨D,hD,hcenter⟩ := centers_bounded f
  obtain ⟨R,hR,M,hM,hExt⟩ := exterior f hm hp (D+1)
  have hMp : 0 < M := by linarith
  choose N hN using fun i => core (f i) hV M (show 0 < η/3 by linarith)
  let L := ∑ i, N i
  have hL (i : Fin n) : N i ≤ L := Finset.single_le_sum (fun l _ => Nat.zero_le (N l)) (Finset.mem_univ i)
  let C := ∑ i, (f i).errorBound
  have hC (i : Fin n) : (f i).errorBound ≤ C := Finset.single_le_sum (fun l _ => (f l).error_nonneg) (Finset.mem_univ i)
  let r (j : ℕ) := ((j:ℝ)^8)⁻¹
  have hfreq : Tendsto (fun j : ℕ => (j:ℝ)^8) atTop atTop := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hfreq
  have hrM : Tendsto (fun j => r j*M) atTop (𝓝 0) := by simpa using hr.mul_const M
  have herr : Tendsto (fun j : ℕ => C*(1+R)/(j:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C*(1+R))
  have hfreeze := background_freeze m D M (show 0 < η/3 by linarith)
  have good := hExt.and (hfreeze.and ((hfreq.eventually_ge_atTop ((L:ℝ)+1)).and
    ((hrM.eventually_lt_const (lt_min one_pos (lt_min (by linarith : 0 < δ/2) (by linarith : 0 < d/2)))).and
      ((herr.eventually_le_const (show 0 < η/3 by linarith)).and (eventually_ge_atTop 1)))))
  obtain ⟨j,⟨Q,hper,⟨mid,hmid,hmg,hfg⟩,haway,hcmp⟩,hbg,hjL,hw,herr,hj⟩ := good.exists
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  let k := (j:ℝ)^8
  let K := (j:ℤ)^8
  have hK : (K:ℝ)=k := by simp [K,k]
  have hk : 0 < k := by dsimp [k]; positivity
  have hrp : 0 < r j := inv_pos.mpr hk
  have hw1 := hw.trans_le (min_le_left _ _)
  have hwδ := (hw.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hwd := (hw.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  let a (t : ℝ) := Circle.exp (k*t)
  let P (i : Fin n) (t : ℝ) (z : E3) := KGModes.background m (t,(f i).c t)+shape (f i) (a t) t z
  have heq (i : Fin n) (t : ℝ) : P i t = fun z : E3 =>
      (KGModes.background m (t,(f i).c t)/ell)*(ell+scalar V (a t) (((f i).R t).symm z)) := by
    funext z
    dsimp only [P,shape,scalar]
    rw [mul_add,div_mul_cancel₀ _ hell.ne']
  have hgrad (i : Fin n) (t : ℝ) (z : E3) : fderiv ℝ (P i t) z = fderiv ℝ (shape (f i) (a t) t) z := by
    have hh : ContDiff ℝ ∞ (shape (f i) (a t) t) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul ((KGProfile.smooth hV).comp
        (((f i).R t).symm.toContinuousLinearEquiv.contDiff))))
    exact ((hh.differentiable (by simp) z).hasFDerivAt.const_add (KGModes.background m (t,(f i).c t))).fderiv
  have loc (i : Fin n) (t : ℝ) (z : E3) (hz : ‖z‖ ≤ M) :
      let y := (f i).c t+r j • z
      |KGModes.background m (t,y)+(Q i).field (t,y)-P i t z| ≤ η ∧
      ‖r j • (spatial (KGModes.background m) t y+spatial (Q i).field t y)-fderiv ℝ (P i t) z‖ ≤ η := by
    let y := (f i).c t+r j • z
    let U := W (f i).F (packetInput m ell (f i).c (f i).R) k
    have hy : ‖y‖ ≤ R := by
      have hs : ‖r j • z‖ ≤ r j*M := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp]; exact mul_le_mul_of_nonneg_left hz hrp.le
      linarith [norm_add_le ((f i).c t) (r j • z),hcenter t i]
    have hcomp := hcmp t y i hy
    have he₁ : (f i).errorBound*(1+‖y‖)/j ≤ η/3 :=
      (div_le_div_of_nonneg_right (mul_le_mul (hC i) (by linarith : 1+‖y‖ ≤ 1+R) (by positivity) ((f i).error_nonneg.trans (hC i))) hjp.le).trans herr
    have hc : |U (t,y)-(Q i).field (t,y)| ≤ η/3 ∧ ‖r j • spatial U t y-r j • spatial (Q i).field t y‖ ≤ η/3 := by
      simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,Real.norm_eq_abs] using hcomp.trans he₁
    have hn := hN i K (hK ▸ (show (N i:ℝ)+1 ≤ k from (by exact_mod_cast Nat.succ_le_succ (hL i) : (N i:ℝ)+1 ≤ (L:ℝ)+1).trans hjL)) t z hz
    dsimp only at hn
    rw [hK] at hn
    change |U (t,y)-shape (f i) (a t) t z| ≤ η/3 ∧ ‖r j • spatial U t y-fderiv ℝ (shape (f i) (a t) t) z‖ ≤ η/3 at hn
    have hb := hbg t ((f i).c t) z (hcenter t i) hz
    change |KGModes.background m (t,y)-KGModes.background m (t,(f i).c t)| ≤ η/3 ∧ ‖r j • spatial (KGModes.background m) t y‖ ≤ η/3 at hb
    constructor
    · change |_+_-(_+shape (f i) (a t) t z)| ≤ η
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp hc.1).1,(abs_le.mp hc.1).2,(abs_le.mp hn.1).1,(abs_le.mp hn.1).2,(abs_le.mp hb.1).1,(abs_le.mp hb.1).2]
    · rw [hgrad,smul_add]
      have ht := norm_sub_le_norm_sub_add_norm_sub (r j • spatial (Q i).field t y) (r j • spatial U t y) (fderiv ℝ (shape (f i) (a t) t) z)
      rw [norm_sub_rev (r j • spatial (Q i).field t y) (r j • spatial U t y)] at ht
      have hsum := norm_add_le (r j • spatial (KGModes.background m) t y) (r j • spatial (Q i).field t y-fderiv ℝ (shape (f i) (a t) t) z)
      rw [←add_sub_assoc] at hsum
      exact hsum.trans (by linarith only [hc.2,hn.2,hb.2,ht])
  let est : Estimates Q (fun i => (f i).c) := {
    r := r j, M := M, η := η, r_pos := hrp, M_pos := hMp, η_pos := hη,
    coreRadius := R, transferRadius := j, profile := P, small := fun _ => eps,
    small_nonneg := fun _ => hp.le, small_sum := hsum, middle := mid,
    separated := fun t i l hne => by linarith [hsep t i l hne],
    contained := fun t i => by linarith [hcenter t i],
    background_core := fun t y _ => (min_le_right _ _).trans (bg_one m t y),
    away := fun t y i hy hyc => by
      apply haway t y i hy
      change k⁻¹*M < _ at hyc
      simpa only [←mul_assoc,mul_inv_cancel₀ hk.ne',one_mul] using mul_lt_mul_of_pos_left hyc hk,
    middle_bound := hmid, middle_growth := hmg, far_growth := hfg,
    local_value := fun t i z hz => (loc i t z hz).1, local_deriv := fun t i z hz => (loc i t z hz).2,
    profile_regular := fun t i z _ hz => by
      rw [heq] at hz ⊢
      exact (show 2*η ≤ 2*η₀ by linarith).trans_lt ((hband ((f i).R t).symm (a t) _ (bg_one m t _)).1 z (hz.trans (mul_le_mul_of_nonneg_left hη' (by norm_num)))),
    signs := fun t i => by
      obtain ⟨z,hz,hn,hp⟩ := (hband ((f i).R t).symm (a t) _ (bg_one m t _)).2
      exact ⟨z,0,hz.le.trans hM,by simpa using hMp.le,by rw [heq]; exact hn.trans (neg_le_neg (mul_le_mul_of_nonneg_left hη' (by norm_num))),by rw [heq]; exact (mul_le_mul_of_nonneg_left hη' (by norm_num)).trans hp⟩ }
  refine ⟨n,Q,fun i => (f i).c,est,hwδ.le,fun t ht => ?_⟩
  constructor
  · exact fun i => ⟨x i,(e i).property,(hclose i t ht).le⟩
  · intro y hy
    let i := e.symm ⟨y,hy⟩
    refine ⟨i,?_⟩
    have he : x i = y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
    rw [dist_comm,←he]
    exact (hclose i t ht).le

set_option maxHeartbeats 1500000 in
theorem solution : type_of% @OMA.S_mo_495160.main := catalog_of_packetEstimates packetEstimates

end KGSolution
end

theorem OMA.solution : type_of% @OMA.S_mo_495160.main := KGSolution.solution
