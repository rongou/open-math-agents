import OMAStatements.S_mo_383561

/-!
# A measure losing Fourier decay on a curved graph

Formalization prepared by FelixGraeber with Codex, for Jacob Denson's question
https://mathoverflow.net/questions/383561. The proof uses the law of `(x,y,xy)`
for two independent uniforms. The elementary bilinear oscillatory integral
bound proves decay in the parameter domain. The graph has constant height
on the support and nonvanishing Hessian determinant on the cube.
-/

section

namespace FelixPush
abbrev Space := OMA.S_mo_383561.Space 3
noncomputable def height (x : Space) : ℝ := (2+x 2-x 0*x 1)^2
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def base : Measure ℝ := volume.restrict (Icc (-1) 1)
def osc (r : ℝ) : ℂ := Complex.exp ((r:ℂ)*Complex.I)
def doublePhase (q a b c : ℝ) : ℂ :=
  ∫ p : ℝ×ℝ, osc (q+a*p.1+b*p.2+c*p.1*p.2) ∂base.prod base

theorem base_univ : base univ=2 := by
  simp [base, Real.volume_Icc];norm_num
instance base_finite : IsFiniteMeasure base := ⟨by rw [base_univ];norm_num⟩
theorem base_real : base.real univ=2 := by rw [Measure.real,base_univ];norm_num

theorem osc_cont : Continuous osc := by unfold osc;fun_prop
theorem osc_norm (r:ℝ) : ‖osc r‖=1 := by simp [osc,Complex.norm_exp]
theorem osc_add (a b:ℝ) : osc (a+b)=osc a*osc b := by simp [osc,add_mul,Complex.exp_add]
theorem osc_int {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
    (g:X→ℝ) (hg:Measurable g) : Integrable (fun x=>osc (g x)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (osc_cont.measurable.comp hg).aestronglyMeasurable
  · filter_upwards with x;simp only [osc_norm,le_refl]

def innerPhase (a b:ℝ) := ∫ v, osc (a+b*v) ∂base

theorem inner_le_two (u v:ℝ) : ‖innerPhase u v‖ ≤ 2 := by
  calc
    _ ≤ ∫ _x:ℝ, (1:ℝ) ∂base := by simpa [innerPhase,osc_norm] using
       norm_integral_le_integral_norm (μ:=base) (fun x:ℝ => osc (u+v*x))
    _ = _ := by simp [base_real]

theorem inner_denom (u v:ℝ) (hv:v≠0) : ‖innerPhase u v‖ ≤ 2/|v| := by
  have eq : innerPhase u v = osc u * (v⁻¹ • (2*(Real.sin v):ℂ)) := by
    unfold innerPhase
    simp_rw [osc_add]
    rw [integral_const_mul]
    congr 1
    change (∫ x in Icc (-1:ℝ) 1, osc (v*x))=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    rw [intervalIntegral.integral_comp_mul_left osc hv]
    simp only [mul_one,mul_neg,osc]
    congr 1
    exact integral_exp_mul_I_eq_sin v
  rw [eq,norm_mul,osc_norm,one_mul,norm_smul,Real.norm_eq_abs,abs_inv,norm_mul]
  simp only [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (show 0 ≤ |v|⁻¹*2 by positivity)
  linarith [show (2:ℝ)/|v| = |v|⁻¹*2 by ring]

theorem double_rows (q a b c:ℝ) : doublePhase q a b c = ∫ u, innerPhase (q+a*u) (b+c*u) ∂base := by
  unfold doublePhase
  rw [integral_prod _ (osc_int _ (by fun_prop))]
  apply integral_congr_ae;filter_upwards with u
  unfold innerPhase
  apply integral_congr_ae;filter_upwards with v
  congr 1;ring

theorem double_swap (q a b c:ℝ) : doublePhase q a b c=doublePhase q b a c := by
  unfold doublePhase
  rw [←integral_prod_swap (μ:=base) (ν:=base) (fun p:ℝ×ℝ=>osc (q+a*p.1+b*p.2+c*p.1*p.2))]
  apply integral_congr_ae;filter_upwards with p
  rcases p with ⟨u,v⟩; change osc (q+a*v+b*u+c*v*u)=osc (q+b*u+a*v+c*u*v);congr 1;ring

theorem inner_meas (q a b c:ℝ) : AEStronglyMeasurable (fun u=> innerPhase (q+a*u) (b+c*u)) base := by
  let g (p:ℝ×ℝ) := osc ((q+a*p.1)+(b+c*p.1)*p.2)
  have h:Integrable g (base.prod base) := osc_int _ (by fun_prop)
  exact h.integral_prod_left.aestronglyMeasurable

end
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

private theorem rows_int (q a b c:ℝ) : Integrable (fun u=>‖innerPhase (q+a*u) (b+c*u)‖) base := by
  apply (integrable_const (2:ℝ)).mono' (inner_meas q a b c).norm
  filter_upwards with u;simp only [Real.norm_of_nonneg (norm_nonneg _)];exact inner_le_two _ _

private theorem linear_decay (q a b c R:ℝ) (hr:1≤R) (h:R/32 ≤ |b|-|c|) :
    ‖doublePhase q a b c‖ ≤ 200/Real.sqrt R := by
  have hR:0<R := by linarith
  have hcomp : ∀ᵐ u ∂base, ‖innerPhase (q+a*u) (b+c*u)‖ ≤ 64/R := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(-1:ℝ)) (b:=1))] with u hu
    have hu' : |u|≤1 := abs_le.mpr hu
    have ha := abs_sub_abs_le_abs_sub b (-(c*u))
    have hc':|b|-|c|≤|b+c*u| := by
      have htri := abs_add_le (b+c*u) (-(c*u))
      rw [add_neg_cancel_right,abs_neg,abs_mul] at htri
      nlinarith [mul_le_mul_of_nonneg_left hu' (abs_nonneg c)]
    have hp : 0 < |b+c*u| := by linarith
    exact (inner_denom _ _ (abs_pos.mp hp)).trans ((div_le_div_iff₀ hp hR).mpr (by linarith))
  rw [double_rows]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u:ℝ,64/R ∂base := integral_mono_ae (rows_int _ _ _ _) (integrable_const _) hcomp
    _ = 2*(64/R) := by simp [base_real]
    _ ≤ _ := by
      have hs := Real.one_le_sqrt.mpr hr
      have hs' := Real.sq_sqrt hR.le
      have pp : 0<Real.sqrt R := by positivity
      rw [mul_div_assoc',div_le_div_iff₀ hR pp]
      nlinarith [mul_nonneg pp.le (sub_nonneg.mpr hs)]

private theorem band_decay (q a b c R:ℝ) (hr:1≤R) (h:R/32 ≤ |c|) :
    ‖doublePhase q a b c‖ ≤ 200/Real.sqrt R := by
  let s := Real.sqrt R
  have hR : 0<R := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr hR
  have hs2:s^2=R := Real.sq_sqrt hR.le
  have hc : 0 < |c| := by linarith
  let v := -b/c
  let m := s/|c|
  have hm : 0 < m := div_pos hs hc
  let W := Icc (v-m) (v+m)
  have hW : MeasurableSet W := measurableSet_Icc
  have mass : base.real W ≤ 2*m := by
    rw [base,measureReal_restrict_apply hW]
    calc
      _ ≤ volume.real W := measureReal_mono inter_subset_left (by dsimp [W];rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
      _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith: v-m≤v+m)];ring
  have member {u:ℝ} (hu : |b+c*u| ≤ s) : u ∈ W := by
    have heq : b+c*u=c*(u-v) := by dsimp [v];field_simp [abs_pos.mp hc];ring
    rw [heq,abs_mul] at hu
    have dist : |u-v|≤ m := (le_div_iff₀ hc).mpr (by linarith)
    rw [abs_le] at dist
    exact ⟨by linarith [dist.1],by linarith [dist.2]⟩
  have hpt (u:ℝ) : ‖innerPhase (q+a*u) (b+c*u)‖ ≤ 2/s+W.indicator (fun _ => (2:ℝ)) u := by
    by_cases hu:u∈W
    · rw [indicator_of_mem hu];linarith [inner_le_two (q+a*u) (b+c*u),div_pos (by norm_num:0<(2:ℝ)) hs]
    · rw [indicator_of_notMem hu,add_zero]
      have hu' : s < |b+c*u| := lt_of_not_ge (fun H => hu (member H))
      exact (inner_denom _ _ (abs_pos.mp (lt_trans hs hu'))).trans ((div_le_div_iff₀ (lt_trans hs hu') hs).mpr (by linarith))
  rw [double_rows]
  have hI := (integrable_const (μ:=base) (2:ℝ)).indicator hW
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, 2/s+W.indicator (fun _ => (2:ℝ)) u ∂base := integral_mono (rows_int _ _ _ _) ((integrable_const _).add hI) hpt
    _ = 2*(2/s)+ base.real W *2 := by rw [integral_add (integrable_const _) hI,integral_indicator_const _ hW,integral_const,base_real];rfl
    _ ≤ 2*(2/s)+4*m := by linarith
    _ ≤ _ := by
      change _ ≤ 200/s
      have H : m≤32/s := by
        change s/|c| ≤ _
        apply (div_le_div_iff₀ hc hs).mpr
        nlinarith
      linarith [show 2*(2/s)+4*(32/s)≤200/s by field_simp;norm_num]

theorem phase_decay (q a b c R:ℝ) (hr:1≤R)
    (hc:R/32≤|c| ∨ (R/32≤|a|-|c| ∨ R/32≤|b|-|c|)) :
    ‖doublePhase q a b c‖ ≤ 200/Real.sqrt R := by
  rcases hc with h|h|h
  · exact band_decay q a b c R hr h
  · rw [double_swap];exact linear_decay q b a c R hr h
  · exact linear_decay q a b c R hr h

end
end FelixPush
end

section
namespace FelixPush
noncomputable section
private def level (x : Space) := 2 + x 2 - x 0*x 1
private def direction (x v : Space) := v 2 - v 0*x 1 - x 0*v 1

theorem height_smooth : ContDiff ℝ ⊤ height := by
  unfold height
  fun_prop

private theorem coordinate_line (x v : Space) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • v) k) (v k) 0 := by
  simpa [Pi.smul_apply,smul_eq_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add (x k))

private theorem level_line (x v : Space) :
    HasDerivAt (fun t : ℝ => level (x+t • v)) (direction x v) 0 := by
  have h := ((coordinate_line x v 2).const_add 2).sub ((coordinate_line x v 0).mul (coordinate_line x v 1))
  convert! h using 1; simp [direction]; ring

private theorem first_height (x v : Space) :
    fderiv ℝ height x v = 2 * level x * direction x v := by
  rw [← (height_smooth.differentiable (by simp) x).lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => level (x+t • v)^2) 0 = _
  simpa [Pi.pow_def] using ((level_line x v).pow 2).deriv

private theorem second_height (x u v : Space) :
    fderiv ℝ (fun y => fderiv ℝ height y u) x v =
      2 * direction x v * direction x u + 2 * level x * (-(u 0 * v 1) - v 0 * u 1) := by
  simp_rw [first_height]
  have hd : DifferentiableAt ℝ (fun y => 2 * level y * direction y u) x := by
    unfold direction level
    fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  have hlin := (((hasDerivAt_const (0:ℝ) (u 2)).sub ((coordinate_line x v 1).const_mul (u 0))).sub
    ((coordinate_line x v 0).mul_const (u 1)))
  have h := ((level_line x v).const_mul 2).mul hlin
  change deriv (fun t : ℝ => 2 * level (x+t • v) * direction (x+t • v) u) 0 = _
  simpa [Pi.mul_def,Pi.sub_def,direction] using h.deriv

theorem height_curved (x : Space) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (OMA.S_mo_383561.hess height x).det ≠ 0 := by
  have he : (OMA.S_mo_383561.hess height x).det = -8 * level x ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [OMA.S_mo_383561.hess, second_height, direction]
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    have h01 : (0:Fin 3) ≠ 1 := by decide
    simp [h02,h02.symm,h12,h12.symm,h01,h01.symm,level]
    ring
  rw [he]
  have h01 : x 0 * x 1 ≤ 1 := mul_le_one₀ (hx 0).2 (hx 1).1 (hx 1).2
  have hp : 0 < level x := by unfold level; linarith [(hx 2).1]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hp.ne')
end
end FelixPush
end

section

open MeasureTheory Set
open scoped ENNReal

namespace FelixPush
noncomputable section

def rawBase : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
def coord (u : ℝ) := (2+u)/4
def cubeParam (p : ℝ×ℝ) : Space := ![coord p.1, coord p.2, coord p.1 * coord p.2]
def μ : Measure Space := (4:ℝ≥0∞)⁻¹ • (rawBase.prod rawBase).map cubeParam

theorem cubeParam_cont : Continuous cubeParam := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cubeParam,coord] <;> fun_prop

theorem base_mass : rawBase univ = 2 := by
  simp only [rawBase,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

instance rawBase_finite : IsFiniteMeasure rawBase := ⟨by rw [base_mass]; norm_num⟩

theorem prod_mass : (rawBase.prod rawBase) univ = 4 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod,base_mass]
  norm_num

theorem μ_probability : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.smul_apply, Measure.map_apply cubeParam_cont.measurable .univ,preimage_univ,
    prod_mass, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def window : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def carrier : Set Space := cubeParam '' window

theorem carrier_compact : IsCompact carrier :=
  (isCompact_Icc.prod isCompact_Icc).image cubeParam_cont

theorem carrier_cube (x : Space) (hx : x ∈ carrier) : ∀ i, 0 < x i ∧ x i < 1 := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp
  have ha : 0 < coord p.1 ∧ coord p.1 < 1 := by unfold coord; constructor <;> linarith
  have hb : 0 < coord p.2 ∧ coord p.2 < 1 := by unfold coord; constructor <;> linarith
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact ⟨mul_pos ha.1 hb.1, mul_lt_one_of_nonneg_of_lt_one_right ha.2.le hb.1.le hb.2⟩

theorem carrier_full : μ carrierᶜ = 0 := by
  have hμ : (rawBase.prod rawBase) windowᶜ = 0 := by
    have hw : MeasurableSet window := measurableSet_Icc.prod measurableSet_Icc
    rw [measure_compl hw (measure_ne_top _ _)]
    change (rawBase.prod rawBase) univ - (rawBase.prod rawBase) (_ ×ˢ _) = 0
    rw [prod_mass,Measure.prod_prod]
    simp [rawBase,Real.volume_Icc]
    norm_num
  rw [μ,Measure.smul_apply,Measure.map_apply cubeParam_cont.measurable carrier_compact.measurableSet.compl]
  have hs : cubeParam ⁻¹' carrierᶜ ⊆ windowᶜ := fun x hh hx => hh ⟨x,hx,rfl⟩
  rw [measure_mono_null hs hμ]
  simp

theorem height_param (p : ℝ × ℝ) : height (cubeParam p) = 4 := by
  simp [cubeParam,height]
  ring

theorem graph_measurable : Measurable (OMA.S_mo_383561.graph height) := by
  apply measurable_pi_lambda
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [OMA.S_mo_383561.graph, Fin.snoc_last]
    unfold height
    fun_prop
  · simp only [OMA.S_mo_383561.graph, Fin.snoc_castSucc]
    exact measurable_pi_apply i

theorem transform_kernel_meas {d : ℕ} (ξ : OMA.S_mo_383561.Space d) :
    Measurable (fun x : OMA.S_mo_383561.Space d =>
      Complex.exp ((-2*Real.pi*(∑ i, ξ i*x i):ℝ)*Complex.I)) := by fun_prop

theorem vertical (t : ℝ) :
    ‖OMA.S_mo_383561.transform (μ.map (OMA.S_mo_383561.graph height)) (Pi.single (3 : Fin 4) t)‖ = 1 := by
  let φ (x : OMA.S_mo_383561.Space 4) :=
    Complex.exp ((-2*Real.pi*(∑ i, ((Pi.single (3:Fin 4) t : OMA.S_mo_383561.Space 4) i)*x i):ℝ)*Complex.I)
  have hm : Measurable φ := transform_kernel_meas _
  have he (p : ℝ × ℝ) : φ (OMA.S_mo_383561.graph height (cubeParam p)) =
      Complex.exp ((-2*Real.pi*(t*4):ℝ)*Complex.I) := by
    unfold φ
    rw [Finset.sum_eq_single (3:Fin 4)]
    · simp only [Pi.single_eq_same]
      have hlast : OMA.S_mo_383561.graph height (cubeParam p) (3:Fin 4) = 4 :=
        (Fin.snoc_last (n:=3) ..).trans (height_param p)
      rw [hlast]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  change ‖∫ x, φ x ∂μ.map (OMA.S_mo_383561.graph height)‖ = 1
  rw [integral_map graph_measurable.aemeasurable hm.aestronglyMeasurable,μ,integral_smul_measure]
  have hm2 : Measurable (fun x => φ (OMA.S_mo_383561.graph height x)) := hm.comp graph_measurable
  rw [integral_map cubeParam_cont.measurable.aemeasurable hm2.aestronglyMeasurable]
  simp only [he,integral_const, Measure.real,prod_mass,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_smul]
  rw [show (4:ℝ)⁻¹ *4 = 1 by norm_num,one_smul]
  exact Complex.norm_exp_ofReal_mul_I _

end
end FelixPush
end

section

namespace FelixPush
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def constantPart (ξ : Space) : ℝ := -2*Real.pi*(ξ 0/2+ξ 1/2+ξ 2/4)
def linearPart (ξ : Space) (j : Fin 3) : ℝ := -2*Real.pi*(ξ j/4 + ξ 2/8)
def mixedPart (ξ : Space) : ℝ := -2*Real.pi*ξ 2/16

theorem input_phase (ξ : Space) :
    ‖OMA.S_mo_383561.transform μ ξ‖ =
      (4:ℝ)⁻¹ * ‖doublePhase (constantPart ξ) (linearPart ξ 0) (linearPart ξ 1) (mixedPart ξ)‖ := by
  have hm := transform_kernel_meas ξ
  unfold OMA.S_mo_383561.transform μ
  rw [integral_smul_measure, integral_map cubeParam_cont.measurable.aemeasurable hm.aestronglyMeasurable,
    norm_smul,ENNReal.toReal_inv,ENNReal.toReal_ofNat, Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)⁻¹)]
  congr 2
  unfold doublePhase osc
  apply integral_congr_ae
  filter_upwards with p
  congr 3
  simp [Fin.sum_univ_succ, cubeParam,coord,constantPart,linearPart,mixedPart]
  ring

theorem phase_alternative (ξ : Space) (hr : 1 ≤ ‖ξ‖) :
    ‖ξ‖ /32 ≤ |mixedPart ξ| ∨
    ‖ξ‖ /32 ≤ |linearPart ξ 0|-|mixedPart ξ| ∨
    ‖ξ‖ /32 ≤ |linearPart ξ 1|-|mixedPart ξ| := by
  by_contra! h
  obtain ⟨hc,ha,hb⟩ := h
  apply (lt_irrefl ‖ξ‖)
  apply (pi_norm_lt_iff (by linarith : 0 < ‖ξ‖)).mpr
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have scale (x : ℝ) : |x| ≤ |(2*Real.pi)*x| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hpi
  have lin (j : Fin 3) (hj : |linearPart ξ j| - |mixedPart ξ| < ‖ξ‖/32) : |ξ j| < ‖ξ‖ := by
    have he : (2*Real.pi)*ξ j = (-4)*linearPart ξ j + 8*mixedPart ξ := by
      unfold linearPart mixedPart; ring
    apply (scale _).trans_lt
    rw [he]
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_mul]
    norm_num
    linarith
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact lin 0 ha
  · exact lin 1 hb
  · change |ξ 2| < ‖ξ‖
    apply (scale _).trans_lt
    rw [show 2*Real.pi*ξ 2 = -16*mixedPart ξ by unfold mixedPart; ring, abs_mul]
    norm_num
    linarith

theorem input_decay
    (H : ∀ q a b c R : ℝ, 1 ≤ R →
      (R/32 ≤ |c| ∨ R/32 ≤ |a|-|c| ∨ R/32 ≤ |b|-|c|) →
      ‖doublePhase q a b c‖ ≤ 200/Real.sqrt R)
    (ξ : Space) (hr : 1 ≤ ‖ξ‖) : ‖OMA.S_mo_383561.transform μ ξ‖ ≤ 50/Real.sqrt ‖ξ‖ := by
  rw [input_phase]
  have h := H (constantPart ξ) (linearPart ξ 0) (linearPart ξ 1) (mixedPart ξ) ‖ξ‖ hr (phase_alternative ξ hr)
  calc
    _ ≤ (4:ℝ)⁻¹*(200 / Real.sqrt ‖ξ‖) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end
end FelixPush
end

section

open FelixPush in
theorem OMA.solution : type_of% @OMA.S_mo_383561.main := by
  exact ⟨μ, height, μ_probability, ⟨carrier, carrier_compact, carrier_cube, carrier_full⟩,
    height_smooth, height_curved, ⟨50, by norm_num, input_decay phase_decay⟩, vertical⟩
end
