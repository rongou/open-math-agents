import OMAStatements.S_mo_464387

/-!
Project the upper half-plane to the complex plane by cubing. Separate the resulting overlapping
sheets by the height Re(z) |z|⁴/(1+|z|⁴). The cube fixes the radius, after which the height
recovers the real part and the upper-half-plane condition recovers the imaginary part.

The gradient relative to the horizontal projection has magnitude at most
5 |z|² / (3 (1+|z|⁴)). Thus the upward normal extends continuously across the origin
and tends to the vertical at infinity; this yields uniform continuity on the embedded closure.
All four signed horizontal coordinate directions belong to the positive tangent cone at zero.
If a differentiable boundary chart existed, its transverse coordinates would have local
minima there, forcing its derivative to carry two independent directions into one line.
-/
section
noncomputable section
open Set Complex Topology Polynomial
open scoped ContDiff

namespace OMA.S_mo_464387

def height (z : ℂ) : ℝ := z.re * (normSq z)^2 / (1 + (normSq z)^2)
def param (z : ℂ) : Space := (z^3, height z)

lemma smooth_height : ContDiff ℝ ∞ height := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ (normSq z)^2) :=
    ((hr.mul hr).add (hi.mul hi)).pow 2
  exact (hr.mul hs).div (contDiff_const.add hs) (fun z ↦ by positivity)

lemma smooth_param : ContDiff ℝ ∞ param := by
  exact (contDiff_id.pow 3).prodMk smooth_height

lemma injective_upper : InjOn param upper := by
  intro z hz w hw heq
  have hc : z ^ 3 = w ^ 3 := congrArg Prod.fst heq
  have hh : height z = height w := congrArg Prod.snd heq
  have hn := congrArg norm hc
  simp only [norm_pow] at hn
  have hn' : ‖z‖ = ‖w‖ := (Odd.strictMono_pow (by decide : Odd 3)).injective hn
  have hs : normSq z = normSq w := by simpa only [← Complex.sq_norm] using congrArg (·^2) hn'
  by_cases hz0 : z = 0
  · subst z
    exact (norm_eq_zero.mp (by simpa using hn'.symm)).symm
  have hpos := normSq_pos.mpr hz0
  have hspos : 0 < normSq w := hs ▸ hpos
  have hr : z.re = w.re := by
    unfold height at hh
    rw [hs] at hh
    have hden : 0 < 1 + (normSq w)^2 := by positivity
    field_simp [ne_of_gt hden, hspos.ne'] at hh
    exact hh
  apply Complex.ext hr
  have hz' : 0 ≤ z.im := hz
  have hw' : 0 ≤ w.im := hw
  rw [normSq_apply, normSq_apply, hr] at hs
  nlinarith [sq_nonneg (z.im-w.im)]

lemma isClosed_upper : IsClosed upper :=
  isClosed_le continuous_const Complex.continuous_im

lemma proper_param : IsProperMap param := by
  apply isProperMap_of_comp_of_t2 smooth_param.continuous continuous_fst
  have hp : 0 < (X^3 : ℂ[X]).degree := by simp
  simpa [Function.comp_def, param] using (X^3 : ℂ[X]).isProperMap_eval hp

lemma closedEmbedding : Topology.IsClosedEmbedding (fun z : upper ↦ param z.val) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact smooth_param.continuous.comp continuous_subtype_val
  · intro z w heq
    exact Subtype.ext (injective_upper z.property w.property heq)
  · exact proper_param.isClosedMap.comp isClosed_upper.isClosedEmbedding_subtypeVal.isClosedMap

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
open scoped NNReal
namespace OMA.S_mo_464387

def carrier := param '' upper

lemma param_zero : param 0 = 0 := by ext <;> simp [param, height]

lemma ray_cone (z : ℂ) (hz : 0 ≤ z.im) :
    (z^3, (0:ℝ)) ∈ posTangentConeAt carrier 0 := by
  let d : ℝ → Space := fun t ↦ param (t • z)
  let c : ℝ → ℝ≥0 := fun t ↦ (t.toNNReal ^ 3)⁻¹
  apply mem_tangentConeAt_of_seq (𝓝[>] (0:ℝ)) c d
  · have h : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
    simpa [d, Function.comp_def, param_zero] using
      ((smooth_param.continuous.comp h).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    simp only [zero_add]
    exact ⟨t • z, (show 0 ≤ (t • z).im from by simpa using mul_nonneg ht.le hz), rfl⟩
  · let v : ℝ → ℝ := fun t ↦ z.re * t^2 * (normSq z)^2 / (1+t^4*(normSq z)^2)
    have hv : Continuous v := by unfold v; fun_prop (disch := intro t; positivity)
    have hlim : Tendsto (fun t : ℝ ↦ (z^3, v t)) (𝓝[>] 0) (𝓝 (z^3, 0)) := by
      simpa [v] using ((continuous_const.prodMk hv).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply Filter.Tendsto.congr' _ hlim
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    have ht' : 0 < t := ht
    have hc : (c t : ℝ) = (t^3)⁻¹ := by simp [c, Real.toNNReal_of_nonneg ht'.le]
    rw [NNReal.smul_def, hc]
    apply Prod.ext
    · change z^3 = (t^3)⁻¹ • (t • z)^3
      simp [Complex.real_smul, mul_pow, ht'.ne']
    · change v t = (t^3)⁻¹ * height (t • z)
      simp only [height, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        map_mul, Complex.normSq_ofReal, v]
      field_simp <;> ring

lemma cube_i_root : (⟨Real.sqrt 3 / 2, 1/2⟩ : ℂ)^3 = I := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_succ, mul_re, mul_im] <;>
    first | linear_combination Real.sqrt 3 / 8 * h | linear_combination 3/8 * h

lemma cone_axes :
    ((1:ℂ), (0:ℝ)) ∈ posTangentConeAt carrier 0 ∧
    -((1:ℂ), (0:ℝ)) ∈ posTangentConeAt carrier 0 ∧
    (I, (0:ℝ)) ∈ posTangentConeAt carrier 0 ∧
    -(I, (0:ℝ)) ∈ posTangentConeAt carrier 0 := by
  refine ⟨by simpa using ray_cone 1 (by simp), ?_, ?_, ?_⟩
  · simpa [pow_succ] using ray_cone (-1) (by simp)
  · rw [← cube_i_root]
    exact ray_cone _ (by norm_num)
  · simpa [pow_succ] using ray_cone I (by simp)

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
namespace OMA.S_mo_464387

lemma no_boundary_chart : ¬ BoundaryFlattening carrier 0 := by
  rintro ⟨f,L,hf,h0,hs⟩
  let A : Space →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℂ ℝ
  let B : Space →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have ma : IsLocalMinOn (A ∘ f) carrier 0 := by
    filter_upwards [hs] with x hx
    change (f 0).2 ≤ (f x).2
    simp [h0, hx.1]
  have mb : IsLocalMinOn (B ∘ f) carrier 0 := by
    filter_upwards [hs] with x hx
    change (f 0).1.im ≤ (f x).1.im
    simpa [h0] using hx.2
  obtain ⟨he,hne,hi,hni⟩ := cone_axes
  have az := ma.hasFDerivWithinAt_eq_zero (A.hasFDerivAt.comp 0 hf).hasFDerivWithinAt he hne
  have aw := ma.hasFDerivWithinAt_eq_zero (A.hasFDerivAt.comp 0 hf).hasFDerivWithinAt hi hni
  have bz := mb.hasFDerivWithinAt_eq_zero (B.hasFDerivAt.comp 0 hf).hasFDerivWithinAt he hne
  have bw := mb.hasFDerivWithinAt_eq_zero (B.hasFDerivAt.comp 0 hf).hasFDerivWithinAt hi hni
  let e : Space := (1,0)
  let j : Space := (I,0)
  change (L e).2 = 0 at az
  change (L j).2 = 0 at aw
  change (L e).1.im = 0 at bz
  change (L j).1.im = 0 at bw
  let a := (L e).1.re
  let b := (L j).1.re
  have leq : L e = ((a:ℂ),0) := Prod.ext (Complex.ext rfl (by simpa using bz)) az
  have ljq : L j = ((b:ℂ),0) := Prod.ext (Complex.ext rfl (by simpa using bw)) aw
  have h : L (b • e) = L (a • j) := by
    rw [map_smul,map_smul,leq,ljq]
    apply Prod.ext <;> simp [Complex.real_smul, mul_comm]
  have h' := L.injective h
  have ha := congrArg (fun x : Space ↦ x.1.im) h'
  have haz : a = 0 := by simpa [e,j,eq_comm] using ha
  have lez : L e = 0 := by
    calc
      L e = ((a:ℂ), (0:ℝ)) := leq
      _ = 0 := by rw [haz]; rfl
  have ez : e = 0 := L.injective (lez.trans L.map_zero.symm)
  simpa [e] using ez

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff
namespace OMA.S_mo_464387

def cubeOrder : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ ↦ x^3) (Odd.strictMono_pow (by decide : Odd 3))
    ((continuous_id.pow 3).surjective (tendsto_pow_atTop (by decide)) (by
      change Tendsto (fun x : ℝ ↦ x^3) atBot atBot
      simpa [Function.comp_def, pow_succ] using
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)).comp tendsto_neg_atBot_atTop))))

def root (x : ℝ) := cubeOrder.symm x
lemma root_cube (x : ℝ) : root (x^3) = x := cubeOrder.symm_apply_apply x
lemma cube_root (x : ℝ) : (root x)^3 = x := cubeOrder.apply_symm_apply x
lemma root_zero : root 0 = 0 := by simpa using root_cube 0
lemma continuous_root : Continuous root := cubeOrder.symm.continuous

def boundaryHeight (x : ℝ) := x * (root x)^2 / (1+(root x)^4)
def boundarySlope (x : ℝ) := (root x)^2 * (5+(root x)^4) / (3*(1+(root x)^4)^2)

lemma height_deriv (x : ℝ) : HasDerivAt boundaryHeight (boundarySlope x) x := by
  by_cases hzero : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let g : ℝ → ℝ := fun t ↦ (root t)^2/(1+(root t)^4)
    have hg : Continuous g := (continuous_root.pow 2).div (continuous_const.add (continuous_root.pow 4)) (fun t ↦ by positivity)
    have g0 : g 0 = boundarySlope 0 := by simp [g, boundarySlope, root_zero]
    rw [← g0]
    apply Filter.Tendsto.congr' _ ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := {(0:ℝ)}ᶜ)] with t ht
    have ht' : t ≠ 0 := ht
    simp [g,boundaryHeight,root_zero, div_eq_mul_inv, ht', mul_assoc, ← mul_assoc]
  · have hr : root x ≠ 0 := fun h ↦ hzero (by simpa [h] using (cube_root x).symm)
    have hp : HasDerivAt (fun t : ℝ ↦ t^3) (3*(root x)^2) (root x) := by
      simpa using hasDerivAt_pow 3 (root x)
    have hi : HasDerivAt root (3*(root x)^2)⁻¹ x :=
      HasDerivAt.of_local_left_inverse continuous_root.continuousAt hp (by positivity) (Eventually.of_forall cube_root)
    have hc := (((hasDerivAt_id x).mul (hi.pow 2)).div ((hasDerivAt_const x (1:ℝ)).add (hi.pow 4))
      (by change 1 + (root x)^4 ≠ 0; positivity))
    convert! hc using 1
    unfold boundarySlope
    obtain ⟨t, ht⟩ : ∃ t : ℝ, x = t^3 := ⟨root x, (cube_root x).symm⟩
    subst x
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, id_eq, root_cube] at *
    field_simp
    ring

lemma boundary_C1 : ContDiff ℝ 1 boundaryHeight := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x ↦ (height_deriv x).differentiableAt, ?_⟩
  rw [show deriv boundaryHeight = boundarySlope from funext fun x ↦ (height_deriv x).deriv]
  exact ((continuous_root.pow 2).mul (continuous_const.add (continuous_root.pow 4))).div
    (continuous_const.mul ((continuous_const.add (continuous_root.pow 4)).pow 2))
    (fun x ↦ by change 3*(1+(root x)^4)^2 ≠ 0; positivity)

lemma boundary_graph :
    param '' {z : ℂ | z.im = 0} = range (fun t : ℝ ↦ ((t:ℂ), boundaryHeight t)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    refine ⟨z.re^3, ?_⟩
    conv_rhs => rw [he]
    apply Prod.ext
    · simp [param]
    · simp [param,height,boundaryHeight,root_cube,Complex.normSq_ofReal]
      ring
  · rintro ⟨t,rfl⟩
    refine ⟨(root t:ℂ), by simp, ?_⟩
    apply Prod.ext
    · simp [param,← Complex.ofReal_pow,cube_root]
    · simp [param,height,boundaryHeight,Complex.normSq_ofReal]
      rw [← cube_root t]
      rw [root_cube]
      ring

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
namespace OMA.S_mo_464387

def gradHeight (z : ℂ) : ℂ :=
  (((normSq z)^2 / (1+(normSq z)^2) : ℝ) : ℂ) +
    ((4*z.re*normSq z/(1+(normSq z)^2)^2 : ℝ) : ℂ) * z

def gradBase (z : ℂ) : ℂ := gradHeight z / (3*(conj z)^2)

lemma continuous_gradHeight : Continuous gradHeight := by
  unfold gradHeight
  fun_prop (disch := intro z; positivity)

lemma gradHeight_bound (z : ℂ) :
    ‖gradHeight z‖ ≤ 5*(normSq z)^2/(1+(normSq z)^2) := by
  let s := normSq z
  have hs : 0 ≤ s := normSq_nonneg _
  have hd : 0 < 1+s^2 := by positivity
  have hnr : ‖z‖^2 = s := Complex.sq_norm z
  calc
    ‖gradHeight z‖ ≤ s^2/(1+s^2) + (4*abs z.re*s/(1+s^2)^2)*‖z‖ := by
      unfold gradHeight
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      change |s^2/(1+s^2)| + |4*z.re*s/(1+s^2)^2| * ‖z‖ = _
      simp [abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hd]
    _ ≤ s^2/(1+s^2) + (4*‖z‖*s/(1+s^2)^2)*‖z‖ := by
      gcongr
      exact abs_re_le_norm _
    _ ≤ 5*s^2/(1+s^2) := by
      field_simp
      nlinarith [sq_nonneg s, mul_self_nonneg (s^2), congrArg (fun t : ℝ ↦ t*s) hnr]

lemma gradBase_bound (z : ℂ) :
    ‖gradBase z‖ ≤ 5*(normSq z) / (3*(1+(normSq z)^2)) := by
  by_cases hz : z=0
  · subst z; simp [gradBase]
  let s := normSq z
  have hs : 0 < s := normSq_pos.mpr hz
  have hd : 0 < 1+s^2 := by positivity
  have hd' : ‖3*(conj z)^2‖ = 3*s := by simp [norm_mul,norm_pow, Complex.sq_norm,s]
  rw [gradBase,norm_div,hd']
  calc
    _ ≤ (5*s^2/(1+s^2))/(3*s) := by gcongr; exact gradHeight_bound z
    _ = _ := by change _ = 5*s/(3*(1+s^2)); field_simp

lemma gradBase_zero : gradBase 0 = 0 := by simp [gradBase]

lemma continuous_gradBase : Continuous gradBase := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z=0
  · subst z; rw [ContinuousAt, gradBase_zero]
    apply squeeze_zero_norm gradBase_bound
    have h : Continuous (fun z : ℂ ↦ 5*normSq z/(3*(1+(normSq z)^2))) := by
      fun_prop (disch := intro z; positivity)
    simpa using h.tendsto 0
  · unfold gradBase
    exact continuous_gradHeight.continuousAt.div (by fun_prop) (by simp [hz])

lemma gradBase_infty : Tendsto gradBase (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ ↦ normSq z) (cocompact ℂ) atTop := by
    simpa only [← Complex.sq_norm, Function.comp_def] using (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
      (tendsto_norm_cocompact_atTop (E := ℂ))
  have hinv : Tendsto (fun z : ℂ ↦ (normSq z)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  apply squeeze_zero_norm' _ (show Tendsto (fun z : ℂ ↦ 5*(normSq z)⁻¹) (cocompact ℂ) (𝓝 0) by
    simpa using hinv.const_mul 5)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
  apply (gradBase_bound z).trans
  have hd : 0 < 3*(1+(normSq z)^2) := by positivity
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith [sq_nonneg (normSq z)]

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate ContDiff
namespace OMA.S_mo_464387

def unitUp (w : ℂ) : Space := (Real.sqrt (1+normSq w))⁻¹ • (-w, (1:ℝ))

lemma continuous_unitUp : Continuous unitUp := by
  unfold unitUp
  fun_prop (disch := intro w; exact (Real.sqrt_pos.2 (by linarith [normSq_nonneg w])).ne')

lemma unitUp_length (w : ℂ) : dot (unitUp w) (unitUp w) = 1 := by
  have hs : 0 < 1+normSq w := by linarith [normSq_nonneg w]
  let a := (Real.sqrt (1+normSq w))⁻¹
  have prod : conj (-w) * (-w) = (normSq w : ℂ) := by simp [normSq_eq_conj_mul_self]
  change (conj ((a:ℂ) * (-w)) * ((a:ℂ)*(-w))).re + (a*1)*(a*1)=1
  have alg : conj ((a:ℂ) * (-w)) * ((a:ℂ)*(-w)) = (a:ℂ)^2 * (normSq w:ℂ) := by
    rw [←prod,map_mul,Complex.conj_ofReal]; ring
  rw [alg, ←Complex.ofReal_pow, ←Complex.ofReal_mul, Complex.ofReal_re]
  dsimp [a]
  field_simp
  nlinarith [Real.sq_sqrt hs.le]

lemma scalarDerivative (z v : ℂ) :
    fderiv ℝ height z v = (conj (gradHeight z) * v).re := by
  let line : ℝ → ℂ := fun t ↦ t • v + z
  have h0 : line 0 = z := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa [line] using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).add_const z)
  have hr : HasDerivAt (fun t ↦ (line t).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hl
  have hs : HasFDerivAt (fun w : ℂ ↦ normSq w) (2 • innerSL ℝ (line 0)) (line 0) := by
    simpa only [← Complex.sq_norm] using (hasStrictFDerivAt_norm_sq (line 0)).hasFDerivAt
  have hq := hs.comp_hasDerivAt 0 hl
  have hc := ((hr.mul (hq.pow 2)).div
    ((hasDerivAt_const (𝕜 := ℝ) 0 (1:ℝ)).add (hq.pow 2))
    (by change 1+(normSq (line 0))^2 ≠ 0; positivity))
  have hx := (((smooth_height.differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 hl).unique hc
  rw [h0] at hx
  rw [hx]
  have coord (a b : ℝ) : (conj ((a:ℂ)+(b:ℂ)*z) * v).re = a*v.re+b*(z.re*v.re+z.im*v.im) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  unfold gradHeight
  rw [coord]
  simp [Function.comp_def, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, h0, innerSL_apply_apply,
    real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply', Complex.mul_re, Complex.mul_im]
  field_simp
  ring

lemma baseDerivative (z v : ℂ) : (fderiv ℝ param z v).1 = (3*z^2)*v := by
  have hc : HasDerivAt (fun w : ℂ ↦ w^3) (3*z^2) z := by simpa using hasDerivAt_pow 3 z
  have hh := hc.complexToReal_fderiv.prodMk ((smooth_height.differentiable (by simp)) z).hasFDerivAt
  rw [show fderiv ℝ param z = _ from hh.fderiv]
  rfl

lemma heightDerivative (z v : ℂ) : (fderiv ℝ param z v).2 = fderiv ℝ height z v := by
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp z
      ((smooth_param.differentiable (by simp)) z).hasFDerivAt).fderiv.symm

lemma orthogonal_base {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    (conj (gradBase z) * (3*z^2*v)).re = (conj (gradHeight z)*v).re := by
  congr 1
  have h3 : conj (3:ℂ) = 3 := by apply Complex.ext <;> norm_num
  simp [gradBase,h3]
  field_simp

lemma orthogonal {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    dot (unitUp (gradBase z)) (fderiv ℝ param z v) = 0 := by
  unfold dot unitUp
  simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, mul_one, map_mul,
    Complex.conj_ofReal, map_neg, heightDerivative, scalarDerivative, baseDerivative]
  rw [mul_assoc, neg_mul, Complex.re_ofReal_mul, neg_re, orthogonal_base hz]
  ring

lemma injective_derivative {z : ℂ} (hz : z ≠ 0) : Function.Injective (fderiv ℝ param z) := by
  intro a b h
  have he := congrArg Prod.fst h
  rw [baseDerivative,baseDerivative] at he
  exact mul_left_cancel₀ (by simp [hz]) he

end OMA.S_mo_464387
end

section
noncomputable section
open Set Complex Filter Topology
namespace OMA.S_mo_464387

lemma closure_interior : closure (param '' interiorSet) = carrier := by
  rw [proper_param.isClosedMap.closure_image_eq_of_continuous smooth_param.continuous]
  exact congrArg (param '' ·) (Complex.closure_setOfPred_lt_im 0)

def homeoCarrier : upper ≃ₜ carrier :=
  closedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by ext; simp [carrier]))

lemma homeo_val (z : upper) : (homeoCarrier z).val = param z.val := rfl

lemma uniform_on_carrier :
    ∃ G : carrier → Space, UniformContinuous G ∧ ∀ z : upper, G (homeoCarrier z) = unitUp (gradBase z) := by
  let G : carrier → Space := fun p ↦ unitUp (gradBase (homeoCarrier.symm p).val)
  have hcont : Continuous G := (continuous_unitUp.comp continuous_gradBase).comp (continuous_subtype_val.comp homeoCarrier.symm.continuous)
  have ht : Tendsto (fun p : carrier ↦ (homeoCarrier.symm p).val) (cocompact carrier) (cocompact ℂ) :=
    isClosed_upper.isClosedEmbedding_subtypeVal.tendsto_cocompact.comp homeoCarrier.symm.isClosedEmbedding.tendsto_cocompact
  refine ⟨G, hcont.uniformContinuous_of_tendsto_cocompact ((continuous_unitUp.tendsto 0).comp (gradBase_infty.comp ht)), ?_⟩
  intro z
  simp [G]

end OMA.S_mo_464387
end

open Set Complex Filter Topology
open scoped ContDiff
open OMA.S_mo_464387 in
theorem OMA.solution : type_of% @OMA.S_mo_464387.main := by
  obtain ⟨N,hu,he⟩ := uniform_on_carrier
  refine ⟨param,boundaryHeight,N,param_zero,smooth_param,closedEmbedding,closure_interior,?_,
    boundary_C1,boundary_graph,hu,?_,?_,no_boundary_chart⟩
  · intro z hz
    exact injective_derivative (fun h ↦ by simpa [h,interiorSet] using hz)
  · intro x
    obtain ⟨z,rfl⟩ := homeoCarrier.surjective x
    rw [he]
    refine ⟨unitUp_length _, ?_⟩
    change 0 < (Real.sqrt (1+normSq (gradBase z.val)))⁻¹ * 1
    have hs := normSq_nonneg (gradBase z.val)
    positivity
  · intro z hz v
    let u : upper := ⟨z,(show 0 < z.im from hz).le⟩
    change dot (N (homeoCarrier u)) (fderiv ℝ param z v) = 0
    rw [he]
    exact orthogonal (z := z) (fun h ↦ by simpa [h,interiorSet] using hz) v
